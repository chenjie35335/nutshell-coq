from pathlib import Path
import re,json
model=Path('verification/proof/NutCoreModel.v').read_text();data=json.loads(Path('verification/reports/reference-add-decode-dependencies.json').read_text());nodes={}
for line in model.splitlines():
 m=re.match(r'Definition lo_module_0_stmt_(\d+).*?\(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.',line)
 if m:nodes[int(m[2])]=(int(m[1]),m[3])
needed=set()
def visit(i):
 if i==14936 or i in needed:return
 needed.add(i)
 for x in map(int,re.findall(r'@Eref VarOrder.T \((\d+)%num\)',nodes[i][1])):visit(x)
conditions=json.loads(Path('verification/reports/reference-add-x1-conditions.json').read_text())['conditions']
targets={}
for condition in conditions:
    if len(condition['condition_refs']) == 1:
        ident=condition['condition_refs'][0]['id']
        if ident not in [9772,15936]:
            assert ident not in targets or targets[ident] == condition['required_nonzero']
            targets[ident]=condition['required_nonzero']
            visit(ident)
order=[(i,p) for i,p in data['nodes'] if i in needed]
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone.
Ltac ref_add_normalize_rhs H :=
 lazymatch type of H with ?left = ?right =>
 let reduced := eval vm_compute in right in change (left = reduced) in H end.
Theorem reference_add_x1_x2_x3_path_decodes choices phase path te store :
 TE.vtyp (14936%num) te = Fuint 32 ->
 Store.acc (14936%num) store = from_nat 32 3211443 ->
'''
for i,p in order:s+=f' dut_add64_node_equation choices phase path te store lo_module_0_stmt_{p} ->\n'
s+=' /\\\n'.join(f' Store.acc ({i}%num) store = [::{str(b).lower()}]' for i,b in targets.items())+'.\nProof.\n move=> T14936 V14936 '+ ' '.join(f'E{i}' for i,p in order)+'.\n'
for i,p in order:
 refs=list(dict.fromkeys(map(int,re.findall(r'@Eref VarOrder.T \((\d+)%num\)',nodes[i][1]))))
 s+=f' have [T{i} V{i}] := dut_add64_node_legacy_value choices phase path te store _ _ E{i} (Logic.eq_refl true).\n'
 s+=f' cbn [DAL.type_of_fexpr] in T{i}. rewrite '+ ' '.join(f'?T{x}' for x in refs)+f' in T{i}. ref_add_normalize_rhs T{i}.\n'
 s+=f' cbn [DAL.type_of_fexpr] in V{i}. unfold DAC.value in V{i}.\n cbn [DAL.eval_fexpr DAL.mylListIn DAL.type_of_fexpr] in V{i}.\n rewrite '+' '.join(f'?T{x} ?V{x}' for x in refs)+f' in V{i}. ref_add_normalize_rhs V{i}.\n'
s+=''.join(f' split; first exact V{i}.\n' for i in list(targets)[:-1])+f' exact V{list(targets)[-1]}.\nQed.\nPrint Assumptions reference_add_x1_x2_x3_path_decodes.\n'
Path('verification/proof/ReferenceADDPathDecodes.v').write_text(s)
print('nodes',len(order),'selector conclusions',len(targets))
