#!/usr/bin/env python3
"""Source/AST bindings for EXU-to-WBU registered control and valid fields."""
import re,json,hashlib,argparse
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-bindings',action='store_true');parser.add_argument('--check',action='store_true');args=parser.parse_args()
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text()
stmts={int(m[1]):m[2] for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',model,re.M)}
lanes=[dict(name='fu',id=7484,width=3,decl=56154,drive=56821,node=7483,nodepos=56216,source=8276,original=7967),dict(name='dest',id=7474,width=5,decl=56159,drive=56826,node=7473,nodepos=56221,source=8271,original=7962),dict(name='wen',id=7476,width=1,decl=56158,drive=56825,node=7475,nodepos=56220,source=8272,original=41698),dict(name='valid',id=7568,width=1,decl=56107,drive=56779,node=7567,nodepos=56111)]
pos=[21801,21806,21805,56597,56602,55865,56464,56601,55864,56463,56555,56216,56221,56220,56108,56109,56110,56111,56112,55733]
front={7484:3,7474:5,7476:1,7568:1,8276:3,8271:5,8272:1,7879:3,7874:5,8026:5,8027:5,7875:1,8028:1,8029:1,7921:1}
text='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module WBUControlBindings.
Module C := LoCircuit.LoCircuit.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module S := LoFormalExecutionFacts.LoFormalExecutionFacts.
Strategy -100 [nut_pending nut_initial_known].
'''
for lane in lanes:
 n=lane['name'];rid=lane['id'];width=lane['width'];d=lane['decl'];p=lane['drive'];body=stmts[p].removeprefix(f'(@Sfcnct VarOrder.T ({rid}%num) ')[:-1]
 text+=f'Definition {n}_driver_body : fexpr VarOrder.T := {body}.\n'
 for which,index,ast in [('decl',d,f'@Sreg VarOrder.T (E.inactive_self_register ({rid}%num) {width} (1298%num))'),('drive',p,f'@Sfcnct VarOrder.T ({rid}%num) {n}_driver_body')]:
  text+=f'''Definition {n}_{which}_prefix := take {index} lo_module_0_stmts.
Definition {n}_{which}_suffix := drop {index+1} lo_module_0_stmts.
Lemma {n}_{which}_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts {index} = {ast}.
Proof. vm_compute. reflexivity. Qed.
Lemma {n}_{which}_bound : {index} < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma {n}_{which}_split : lo_module_0_stmts = {n}_{which}_prefix ++ ({ast}) :: {n}_{which}_suffix.
Proof. rewrite (E.nth_split _ (@Sskip VarOrder.T) _ _ {n}_{which}_bound) {n}_{which}_nth. reflexivity. Qed.
'''
 text+=f'''Lemma {n}_reg_member : ({rid}%num) \\in C.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma {n}_decl_before : all (E.reg_outside ({rid}%num)) {n}_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma {n}_decl_after : all (E.reg_outside ({rid}%num)) {n}_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma {n}_drive_after : all (register_outside ({rid}%num)) {n}_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma {n}_initial_known : ({rid}%num) \\in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
'''
text+='Definition control_equation_positions := [::'+';'.join(map(str,pos))+'].\nDefinition control_equation_statements : seq C.stmt := [::'+';'.join('lo_module_0_stmt_'+str(p) for p in pos)+'].\n'
text+='''Lemma control_equation_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) control_equation_positions = control_equation_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_bounds : all (fun n => n < size lo_module_0_stmts) control_equation_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \\in C.reg_ids lo_module_0_stmts)
 | _ => true end) control_equation_statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_equation_member st : List.In st control_equation_statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -control_equation_slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (N.all_list_member _ _ _ _ control_equation_bounds Member).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma control_equation_pending st : List.In st control_equation_statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold C.pending. apply List.filter_In. split; first exact (control_equation_member _ Member).
 exact (N.all_list_member _ _ _ _ control_equation_filter Member).
Qed.
Definition control_frontier : seq (VarOrder.T*fgtyp) := [::'''+ ';'.join(f'({n}%num,Fuint {w})' for n,w in front.items())+'''].
Lemma control_initial_types : all (fun kv => TE.vtyp kv.1 (C.type_env lo_module_0_ports lo_module_0_stmts) == kv.2) control_frontier = true.
Proof. vm_compute. reflexivity. Qed.
'''
# Node-frame predicate intentionally imported directly later, not evaluated via pending.
text+='''Definition node_outside identifier (st:C.stmt) := match st with Snode sink _ => identifier != sink | _ => true end.
Lemma control_node_frame : all (fun kv => all (node_outside kv.1) lo_module_0_stmts) control_frontier = true.
Proof. vm_compute. reflexivity. Qed.
'''
for lane in lanes:
 n=lane['name'];rid=lane['id'];text+=f'''Lemma {n}_pending_frame : all (S.outside_targets ({rid}%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known ({rid}%num) Member (N.mem_to_list_in _ _ {n}_initial_known)).
Qed.
'''
text+='End WBUControlBindings.\n'
if args.write_bindings:(v/'proof/WBUControlBindings.v').write_text(text)
if args.check:assert(v/'proof/WBUControlBindings.v').read_text()==text
report=dict(model_sha256=hashlib.sha256(model.encode()).hexdigest(),lanes=lanes,equations=[dict(position=p,ast=stmts[p]) for p in pos],frontier=front,conditions=dict(capture='enable8256 nonzero (8318 & 7952)',next_valid='before reset1297 zero AND flush8320 zero AND fire8322 nonzero',valid_observation='7921 receives register7568 in following evaluation',rfwen='8029 receives captured7476 AND actual current WBU valid7921; capture alone is insufficient'))
(v/'reports/wbu-control-bindings.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
