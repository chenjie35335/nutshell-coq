From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUInputPortFacts EXRecordedALUOperands.
Module MDUInputPorts.
Include MDUInputPortFacts.MDUInputPortFacts.
Ltac member:=apply MDUInputPortsBindings.MDUInputPortsBindings.pending;cbn[MDUInputPortsBindings.MDUInputPortsBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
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
Check fields.
Check checked_types.
Print Assumptions types_certificate.
Print Assumptions field_type.
Print Assumptions actual_shared_operands.
Print Assumptions actual_function.
Print Assumptions same_owner_operands.
End MDUInputPorts.
