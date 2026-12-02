(
set -Eeuo pipefail
root=$(git rev-parse --show-toplevel)
work=$(mktemp -d /tmp/stage57_direct.XXXXXX)
export ROOT="$root" WORK="$work"
python3 - <<'PY'
import os, pathlib as P, zipfile, hashlib, json
root,work=P.Path(os.environ['ROOT']),P.Path(os.environ['WORK'])
p=root/'STAGE57_G5_REPAIR_1202.zip'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='442999945ff8714d7b994bdf8a13cab22394cbcbaaa1b3f8d7ca24a509552e46'
with zipfile.ZipFile(p) as z:
    assert z.testzip() is None
    for line in z.read('SHA256SUMS').decode().splitlines():
        h,n=line.split(None,1)
        assert hashlib.sha256(z.read(n)).hexdigest()==h,n
    s=z.read('repair_resume.py').decode()
a=s.index("        zpath=root/'ALGEBRA_1201.zip'")
b=s.index('    except Exception as e:results[\'fatal\']',a)
s=s[:a]+r'''        with zipfile.ZipFile(root/'STAGE57_G5_REPAIR_1202.zip') as z:
            check_archive(z)
            mapping.update({k:tuple(v) for k,v in json.loads(z.read('G5/certified_mapping.json')).items()})
            cache.update({k:v for k,v in json.loads(z.read('G5/assumptions_cache.json')).items() if v!='UNKNOWN'})
            for n in z.namelist():
                if n.startswith('G5/') and n.count('/')==1 and n.endswith(('.v','.vo')):
                    (p/pl.Path(n).name).write_bytes(z.read(n))
        assert len(set(mapping.values()))==86
        for m,_ in set(mapping.values()):
            assert (p/(m+'.vo')).is_file(),m
        rc,version=run(['coqc','--version'],'version')
        assert rc==0 and '8.18.0' in version
        m='DirectL1221'
        (p/(m+'.v')).write_text(DIRECT)
        if compile_module(m):
            mapping['l12_21_a']=(m,m+'.repair_l12_21_a')
            cache['l12_21_a']='EQDEP'
            deadline=time.monotonic()+1200
            repair('plg_pseudo_trans')
        else:
            results['direct_route']='NOT_PASSED'
        targets=['plg_comm2','plg_par','pars_par_plg','plg_permut','plg_pseudo_trans']
        if all(n in mapping for n in targets):
            src=(p/'Scoped2D_Repair_opp_exists.v').read_text()
            imports=[]
            for n,arity in zip(targets,[5,7,6,5,8]):
                mod,q=mapping[n]
                src,num=re.subn(r'(?<![\w.])'+re.escape(n)+r'(?![\w])',q,src)
                assert num>0,n
                imports.append('Require Import '+mod+'.\nArguments '+q+' {_ _ _} '+' '.join(['_']*arity)+'.\n')
            (p/'OppFiveRepair.v').write_text(''.join(imports)+src)
            compile_module('OppFiveRepair')
        else:
            results['OppFiveRepair']='BLOCKED_BY_TARGETS'
'''+s[b:]
direct='''Require Import GeoCoq.Main.Tarski_dev.Ch14_prod.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.SPP_ID.
Require Import GeoCoq.Main.Utils.all_equiv.
Theorem repair_l12_21_a : forall (Tn : Tarski_neutral_dimensionless)
 (TnEQD : Tarski_neutral_dimensionless_with_decidable_point_equality Tn)
 (_ : @Tarski_euclidean Tn TnEQD) (A B C D : @Tpoint Tn)
 (_ : @TS Tn A C B D) (_ : @Par Tn A B C D), @CongA Tn B A C D C A.
Proof.
 intros Tn TnEQD TE A B C D Hts Hpar.
 assert (HP : @playfair_s_postulate Tn).
 { eapply tarski_s_euclid_implies_playfair; eauto using euclid. }
 pose proof (playfair__alternate_interior HP) as HA.
 exact (HA A B C D Hts Hpar).
Qed.
Print Assumptions repair_l12_21_a.
'''
s='DIRECT='+repr(direct)+'\n'+s
compile(s,'resume.py','exec')
(work/'resume.py').write_text(s)
print('INPUT CRC/SHA256 and Python syntax: PASS')
PY
mkdir "$work/G5"
cd "$work/G5"
rc=0
timeout 1800 opam exec -- python3 "$work/resume.py" "$root" > "$work/execution.log" 2>&1 || rc=$?
echo "$rc" > "$work/exit_code.txt"
git -C "$root" rev-parse HEAD > "$work/git_head.txt"
python3 - <<'PY'
import os,pathlib as P,zipfile,hashlib
root,work=P.Path(os.environ['ROOT']),P.Path(os.environ['WORK'])
out=root/'STAGE57_G5_DIRECT_1202.zip'
files=sorted(p for p in work.rglob('*') if p.is_file() and p.name!='SHA256SUMS')
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(work).as_posix()+'\n' for p in files)
(work/'SHA256SUMS').write_text(manifest)
with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED) as z:
    for p in files+[work/'SHA256SUMS']: z.write(p,p.relative_to(work))
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None
    for line in manifest.splitlines():
        h,n=line.split(None,1)
        assert hashlib.sha256(z.read(n)).hexdigest()==h,n
r=work/'G5/results.json'
print(r.read_text() if r.exists() else 'INCOMPLETE: see execution.log')
print('ZIP_INTEGRITY=PASS')
print('SHA256:',hashlib.sha256(out.read_bytes()).hexdigest())
print('RESULT:',out)
PY
)
