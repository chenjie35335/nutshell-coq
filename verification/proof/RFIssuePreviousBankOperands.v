From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPendingOperandBankValue.
Module RFIssuePreviousBankOperands.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition kind right:VarOrder.T:=if right then 8102%num else 8103%num.
Definition operand right:VarOrder.T:=if right then 8325%num else 8326%num.
Lemma lane_info p:List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 0<ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p /\
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p=DUTRFIndexedReadCore.DUTRFIndexedReadCore.bank_register(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p).
Proof.
 intro Member. unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in Member.
 apply List.in_map_iff in Member as[iw[Same Bound]]. subst p. destruct iw as[index width]. split;last reflexivity.
 have Positive:List.Forall(fun iw:nat*nat=>0<iw.1)DUTRFSharedMetadata.DUTRFSharedMetadata.lane_indices_and_widths by vm_compute;repeat constructor.
 exact(proj1(List.Forall_forall _ _)Positive(index,width)Bound).
Qed.
Lemma actual_selected_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)issue_event first p right ex wb:
 event_store issue_event=ActualRegisterLane.ActualRegisterLane.lane_store view ->
 List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 RFLedgerPhysicalCollapse.RFLedgerPhysicalCollapse.selected_effects(event_store issue_event)first ->
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer(event_store issue_event)right ex wb ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(event_store issue_event)=[::ex] ->
 Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)(event_store issue_event)=[::wb] ->
 (ex=true ->Store.acc 7967%num(event_store issue_event)=from_nat 3 0) ->
 RFIssuePendingOperandValues.RFIssuePendingOperandValues.pending_value ex wb right(event_store issue_event)first=
 RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p first(RFLedgerPhysicalValues.RFLedgerPhysicalValues.apply_effect p issue_event(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event))).
Proof.
 move=>Same Member Selected Writer Index EX WB Mode.
 have[Positive Register]:=lane_info p Member.
 have[_ Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(DUTForwardingSelectedWriter.DUTForwardingSelectedWriter.source_member right).
 rewrite -Same in Encoding.
 change(from_nat 5(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event))=Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(event_store issue_event))in Encoding.
 rewrite Index in Encoding.
 have Bank:DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value right(event_store issue_event)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event)).
 { unfold DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value.
   have Read:DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index right=ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right by destruct right;reflexivity.
   rewrite Read.
   change((if EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)==0 then zeros 64 else LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTRFIndexedReadCore.DUTRFIndexedReadCore.bank_register(EXIssueOperandSelection.EXIssueOperandSelection.source_index right(event_store issue_event)))(event_store issue_event)))=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(event_store issue_event))).
   rewrite Index -Register. have Nonzero:(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==0)=false by apply/eqP;intro Zero;rewrite Zero in Positive;discriminate Positive.
   by rewrite Nonzero. }
 exact(RFPendingOperandBankValue.RFPendingOperandBankValue.selected_value p issue_event first right ex wb Member Positive Selected Writer Index(Logic.eq_sym Encoding)Bank EX WB Mode).
Qed.
Theorem same_issue_previous_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store cycle older inputs0 states0 inputs1 past_tokens past_stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states),
 stores owner=Some issue_store /\k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 forall right p,List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 EXIssueOperandSelection.EXIssueOperandSelection.source_index right issue_store=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p ->
 Store.acc(kind right)issue_store=[::false] ->
 (Store.acc(ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)issue_store=[::true] ->Store.acc 7967%num issue_store=from_nat 3 0) ->
 Store.acc(operand right)issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before).
Proof.
 intro Slot.
 have Result:=RFLedgerPhysicalCollapse.RFLedgerPhysicalCollapse.same_issue_previous_bank choices k states tokens stores History owner Slot.
 destruct Result as[issue_store[issue_older[issue_inputs[issue_states[issue_tokens[issue_stores[earlier[first[second[issue_view[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[IssuePast[Same[C1[C2[S1[S2[Selected Banks]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
 have[Controls[Operands More]]:=Selected.
 destruct Operands as[ex1[wb1[ex2[wb2[Flags[Writer1[Writer2[Left Right]]]]]]]].
 have[E1[W1[E2 W2]]]:=Flags.
 exists issue_store,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after.
 split;first exact At. split;first exact Cycle. split;first exact Past.
 intros right p Member Index Kind Mode. destruct right.
 - have ALU:ex2=true ->Store.acc 7967%num issue_store=from_nat 3 0 by intro On;apply Mode;rewrite E2 On;reflexivity.
   have Value:=actual_selected_value issue_view(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))first p true ex2 wb2 Same Member Selected Writer2 Index E2 W2 ALU.
   change(Store.acc 8102%num issue_store=[::false])in Kind.
   change(Store.acc 8325%num issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)). rewrite(Right Kind)Value. symmetry;exact(Banks p Member).
 - have ALU:ex1=true ->Store.acc 7967%num issue_store=from_nat 3 0 by intro On;apply Mode;rewrite E1 On;reflexivity.
   have Value:=actual_selected_value issue_view(LedgerEvent owner issue_store(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token issue_tokens))first p false ex1 wb1 Same Member Selected Writer1 Index E1 W1 ALU.
   change(Store.acc 8103%num issue_store=[::false])in Kind.
   change(Store.acc 8326%num issue_store=Store.acc(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register p)(ActualRegisterLane.ActualRegisterLane.lane_store before)). rewrite(Left Kind)Value. symmetry;exact(Banks p Member).
Qed.
Print Assumptions same_issue_previous_operands.
End RFIssuePreviousBankOperands.
