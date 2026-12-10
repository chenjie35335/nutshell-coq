From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes MDUInputPortsBindings EXRecordedALUOperands.
Module MDUInputPorts.
Definition fields:seq(VarOrder.T*fgtyp):=[::(41549%num,Fuint 64);(41548%num,Fuint 64);(41547%num,Fuint 7);(41619%num,Fuint 64);(41618%num,Fuint 64)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Ltac member:=apply MDUInputPortsBindings.MDUInputPortsBindings.pending;cbn[MDUInputPortsBindings.MDUInputPortsBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem actual_shared_operands {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41619%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 41618%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have M1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41549%num 41415%num 64 ltac:(member)ltac:(typ).
 have A1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41619%num 41415%num 64 ltac:(member)ltac:(typ).
 have M2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41548%num 41413%num 64 ltac:(member)ltac:(typ).
 have A2:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41618%num 41413%num 64 ltac:(member)ltac:(typ).
 by rewrite M1 A1 M2 A2.
Qed.
Theorem actual_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41547%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41547%num 7966%num 7 ltac:(member)ltac:(typ)). Qed.
Theorem same_owner_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 exists issue ex1 wb1 ex2 wb2,
 stores owner=Some issue /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 /\
 Store.acc 41549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue) /\
 Store.acc 41548%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue).
Proof.
 move=>Slot.
 have[issue[ex1[wb1[ex2[wb2[At[Flags[Left Right]]]]]]]]:=EXRecordedALUOperands.EXRecordedALUOperands.same_owner_operands choices k states tokens stores History previous inputs view owner Slot.
 have[M1 M2]:=actual_shared_operands view.
 exists issue,ex1,wb1,ex2,wb2. by rewrite M1 M2 Left Right.
Qed.
Print Assumptions actual_shared_operands.
Print Assumptions actual_function.
Print Assumptions same_owner_operands.
End MDUInputPorts.
