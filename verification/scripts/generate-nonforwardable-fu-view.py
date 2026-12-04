#!/usr/bin/env python3
"""Emit the small actual-edge selector contract. Emitted AST membership is Coq-checked."""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[2]
model=(root/'verification/proof/NutCoreModel.v').read_text().splitlines()
nodes={}
for line in model:
 m=re.match(r'Definition lo_module_0_stmt_(\d+).*\(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.',line)
 if m:nodes[int(m[1])]=(int(m[2]),m[3])
header='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone LoExpressionFacts NonForwardableFUBindings NonForwardableFUSemantics.
Module NonForwardableFUView.
Module C := LoCircuit.LoCircuit.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module B := NonForwardableFUBindings.NonForwardableFUBindings.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z := NonForwardableFUSemantics.NonForwardableFUSemantics.
(* Import names; do not create a large alias of ActualFlatEdgeView. *)
Import ActualFlatEdgeView.ActualFlatEdgeView.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member := apply B.member_pending; cbn [B.statements List.In]; tauto.
Lemma wire_type {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) B.wires -> TE.vtyp id (view_types view) = typ.
Proof.
 move=> Member. apply ActualRegisterLane.ActualRegisterLane.lane_type_from_frame.
 - apply/eqP. exact (N.all_list_member _ _ _ _ B.initial_types Member).
 - exact (N.all_list_member _ _ _ _ B.outside_full Member).
Qed.
Lemma ex_fu_alias {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 Store.acc (8015%num) (C.current_values (view_state view)) =
 C.fit (Fuint 3) (Store.acc (7967%num) (C.current_values (view_state view))).
Proof.
 have T8014 : TE.vtyp (8014%num) (view_types view) = Fuint 3.
 { apply (wire_type view). cbn [B.wires List.In]; tauto. }
 have T8015 : TE.vtyp (8015%num) (view_types view) = Fuint 3.
 { apply (wire_type view). cbn [B.wires List.In]; tauto. }
 have Alias8014 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view
 (8014%num) (7967%num) 3 ltac:(member) T8014.
 have Alias8015 := ActualRegisterLane.ActualRegisterLane.lane_reference_connection view
 (8015%num) (8014%num) 3 ltac:(member) T8015.
 rewrite Alias8014 P.fit_idempotent in Alias8015. exact Alias8015.
Qed.
Theorem nonforwardable_fu_code_selectors_false {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) fu :
 Z.nonforwardable_code fu ->
 Store.acc (7967%num) (C.current_values (view_state view)) = from_nat 3 fu ->
 Store.acc (46007%num) (C.current_values (view_state view)) = [::false] /\\
 Store.acc (46006%num) (C.current_values (view_state view)) = [::false].
Proof.
 move=> Code FU.
 have FU8015 := ex_fu_alias view. rewrite FU Z.fit_fu_code in FU8015.
'''
out=[header]
for i,w in [(8015,3),(8021,1),(8023,1)]:
 out.append(f' have T{i} : TE.vtyp ({i}%num) (view_types view) = Fuint {w}.\n {{ apply (wire_type view). cbn [B.wires List.In]; tauto. }}\n')
# These additional equations establish TYPES only. No actual operand value is constrained.
types=[(16223,[8021,8023]),(16227,[]),(16228,[]),(16229,[46221,46220]),(16230,[46219,46046]),(16231,[]),(16232,[]),(16233,[46218,46217]),(16234,[46216,46046])]
for stmt,deps in types:
 i,body=nodes[stmt]
 out.append(f' have T{i} := proj1 (view_nodes view ({i}%num) {body} ltac:(member)).\n')
 if deps:
  out.append(f' cbn [LoFirrtl.type_of_fexpr] in T{i}. rewrite '+ ' '.join('T'+str(d) for d in deps)+f' in T{i}.\n')
 out.append(f' change (TE.vtyp ({i}%num) (view_types view) = Fuint 1) in T{i}.\n')
for stmt,deps in [(16224,[8015]),(16225,[8015]),(16226,[46223,46222]),(16243,[46202]),(16245,[46202]),(16244,[46207,46209]),(16246,[46203,46208])]:
 i,body=nodes[stmt]
 out.append(f''' have Equation{i} := view_nodes view ({i}%num) {body} ltac:(member).
 have [T{i} E{i}] := P.node_legacy choices phase [::] (view_types view)
 (C.current_values (view_state view)) ({i}%num) _ Equation{i} Logic.eq_refl.
''')
 if stmt in [16226,16244,16246]:
  out.append(f' cbn [LoFirrtl.type_of_fexpr] in T{i}. rewrite '+ ' '.join('T'+str(d) for d in deps)+f' in T{i}.\n')
 out.append(f' change (TE.vtyp ({i}%num) (view_types view) = Fuint 1) in T{i}.\n')
 out.append(f' rewrite value_binary in E{i}. cbn [LoFirrtl.type_of_fexpr] in E{i}.\n rewrite '+' '.join('T'+str(d) for d in deps)+f' !P.value_ref in E{i}.\n')
 if stmt in [16224,16225]:
  bit='false' if stmt==16224 else 'true'
  out.append(f''' rewrite FU8015 in E{i}.
 change (Store.acc ({i}%num) (C.current_values (view_state view)) =
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Bneq) (Fuint 3) (Fuint 1)
 (from_nat 3 fu) [::{bit}])) in E{i}.
 rewrite (Z.nonforwardable_neq_forwardable fu {bit} Code) in E{i}.
''')
 elif stmt==16226:
  out.append(f' rewrite E46223 E46222 in E{i}.\n change (Store.acc ({i}%num) (C.current_values (view_state view)) = [::true]) in E{i}.\n')
 elif stmt in [16243,16245]:
  out.append(f' rewrite E46202 in E{i}.\n change (Store.acc ({i}%num) (C.current_values (view_state view)) = [::false]) in E{i}.\n')
 else:
  dep,neg=deps
  out.append(f''' rewrite E{neg} in E{i}.
 change (Store.acc ({i}%num) (C.current_values (view_state view)) =
 C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1)
 (Store.acc ({dep}%num) (C.current_values (view_state view))) [::false])) in E{i}.
 rewrite Z.fit_and_false_any_word in E{i}.
''')
out.append(''' split; assumption.
Qed.
(* Exact requested interface: an actual edge view and FU7967 in {2,3,4}.
   No dependency, write-enable, busy, valid, flush or reset value premise. *)
Theorem nonforwardable_fu_ex_selectors_false {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) :
 (Store.acc (7967%num) (C.current_values (view_state view)) = from_nat 3 2 \/
  Store.acc (7967%num) (C.current_values (view_state view)) = from_nat 3 3 \/
  Store.acc (7967%num) (C.current_values (view_state view)) = from_nat 3 4) ->
 Store.acc (46007%num) (C.current_values (view_state view)) = [::false] /\\
 Store.acc (46006%num) (C.current_values (view_state view)) = [::false].
Proof.
 move=> [FU|[FU|FU]].
 - exact (nonforwardable_fu_code_selectors_false view 2 (or_introl Logic.eq_refl) FU).
 - exact (nonforwardable_fu_code_selectors_false view 3 (or_intror (or_introl Logic.eq_refl)) FU).
 - exact (nonforwardable_fu_code_selectors_false view 4 (or_intror (or_intror Logic.eq_refl)) FU).
Qed.
Print Assumptions ex_fu_alias.
Print Assumptions nonforwardable_fu_ex_selectors_false.
End NonForwardableFUView.
''')
(root/'verification/proof/NonForwardableFUView.v').write_text(''.join(out))
