#!/usr/bin/env python3
"""Source/AST bindings for EXU-to-WBU registered control and valid fields."""
import re,json,hashlib,argparse
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--write-bindings',action='store_true');parser.add_argument('--check',action='store_true');args=parser.parse_args()
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text()
stmts={int(m[1]):m[2] for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$',model,re.M)}
lanes=[dict(name='func',id=7594,width=7,decl=56038,drive=56766,node=7593,nodepos=56093,source=8336,original=8336),dict(name='fu',id=7596,width=3,decl=56037,drive=56765,node=7595,nodepos=56092,source=8337,original=8337),dict(name='dest',id=7586,width=5,decl=56042,drive=56770,node=7585,nodepos=56097,source=8332,original=8332),dict(name='wen',id=7588,width=1,decl=56041,drive=56769,node=7587,nodepos=56096,source=8333,original=8333)]
pos=[56093,56092,56097,56096,56517,21899,56516,56521,56520]
front={7594:7,7596:3,7586:5,7588:1,8336:7,8337:3,8332:5,8333:1,7966:7,41617:7,7967:3,7962:5,7963:1}
text='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
Module DUTIssueControlBindings.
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
'''
# Node-frame predicate intentionally imported directly later, not evaluated via pending.
for lane in lanes:
 n=lane['name'];rid=lane['id'];text+=f'''Lemma {n}_pending_frame : all (S.outside_targets ({rid}%num)) nut_pending.
Proof.
 apply N.outside_targets_from_absent. move=> Member.
 exact (nut_pending_targets_disjoint_initial_known ({rid}%num) Member (N.mem_to_list_in _ _ {n}_initial_known)).
Qed.
'''
text+='End DUTIssueControlBindings.\n'
if args.write_bindings:(v/'proof/DUTIssueControlBindings.v').write_text(text)
if args.check:assert(v/'proof/DUTIssueControlBindings.v').read_text()==text
report=dict(model_sha256=hashlib.sha256(model.encode()).hexdigest(),lanes=lanes,equations=[dict(position=p,ast=stmts[p]) for p in pos],frontier=front,conditions=dict(capture='8324 nonzero; source is ISU output, not contemporaneous decoder'))
(v/'reports/dut-issue-control-bindings.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
