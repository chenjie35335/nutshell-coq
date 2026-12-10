From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXIssueOperandSelection DUTZeroIndexForwarding ReferenceX0DirectHistory.
Module RFIssueZeroOperands.
Definition kind right:VarOrder.T:=if right then 8102%num else 8103%num.
Definition operand right:VarOrder.T:=if right then 8325%num else 8326%num.
Lemma actual_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)right:
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right(ActualRegisterLane.ActualRegisterLane.lane_store view)=0 ->
 Store.acc(kind right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc(operand right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>Index Kind.
 have[_ Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.source_member right).
 change(from_nat 5(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(ActualRegisterLane.ActualRegisterLane.lane_store view))in Encoding.
 rewrite Index in Encoding.
 have Zero:Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 by symmetry;exact Encoding.
 have[ex1[wb1[ex2[wb2[Flags[Left Right]]]]]]:=DUTRFForwardedOperands.DUTRFForwardedOperands.actual_register_source_operands _ _ _ _ _ view.
 have[E1[W1[E2 W2]]]:=Flags.
 destruct right.
 - have EX:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46006 view Zero.
   have WB:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 view Zero.
   rewrite E2 in EX. injection EX as ExFalse. subst ex2.
   rewrite W2 in WB. injection WB as WbFalse. subst wb2.
   change(Store.acc 8102%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Kind.
   change(Store.acc 8325%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64).
   rewrite(Right Kind). unfold DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded,DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value.
   change(to_nat(Store.acc 8098%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=0)in Index.
   cbn[DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index]. rewrite Index. reflexivity.
 - have EX:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46007 view Zero.
   have WB:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46181 view Zero.
   rewrite E1 in EX. injection EX as ExFalse. subst ex1.
   rewrite W1 in WB. injection WB as WbFalse. subst wb1.
   change(Store.acc 8103%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Kind.
   change(Store.acc 8326%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64).
   rewrite(Left Kind). unfold DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded,DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value.
   change(to_nat(Store.acc 8099%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=0)in Index.
   cbn[DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index]. rewrite Index. reflexivity.
Qed.
Theorem recorded_zero choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue right:
 stores owner=Some issue ->EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue=0 ->
 Store.acc(kind right)issue=[::false] ->Store.acc(operand right)issue=zeros 64.
Proof.
 move=>At Index Kind.
 have[older[inputs[past_states[past_tokens[past_stores[view[Past[Same Capture]]]]]]]]:=EXIssueRFReplay.EXIssueRFReplay.recorded_issue_prefix choices k states tokens stores History owner issue At.
 rewrite Same in Index Kind |- *. exact(actual_zero view right Index Kind).
Qed.
Theorem same_history_reference_zero choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)owner issue right:
 stores owner=Some issue ->EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue=0 ->
 Store.acc(kind right)issue=[::false] ->
 Store.acc(operand right)issue=Store.acc 9763%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>At Index Kind. rewrite(recorded_zero choices k states tokens stores History owner issue right At Index Kind)(ReferenceX0DirectHistory.ReferenceX0DirectHistory.actual_view_zero choices k states tokens stores older inputs view History). reflexivity.
Qed.
Print Assumptions recorded_zero.
Print Assumptions same_history_reference_zero.
End RFIssueZeroOperands.
