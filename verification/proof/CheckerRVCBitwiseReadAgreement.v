From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require RFPhaseIndexedReadBridge CheckerRVCBitwiseRegisterIndices ReferenceRVCBitwiseSources ReferenceRFBitwiseData.
Module CheckerRVCBitwiseReadAgreement.
Lemma prime_word word : size word=3 ->
 from_nat 4(8+to_nat(LoCircuit.LoCircuit.fit(Fuint 3)word))++[::false]=word++[::true;false].
Proof.
 intro Width. rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 word Width).
 destruct word as [|a[|b[|c[|d rest]]]];try discriminate Width.
 destruct a,b,c;reflexivity.
Qed.
Lemma prime_index word hi lo : hi-lo+1=3 ->
 DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index word hi lo=extract hi lo word++[::true;false].
Proof.
 intro Width. unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime.
 apply prime_word. by rewrite size_extract Width.
Qed.
Lemma compressed_reads {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)f :
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.left f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7)))(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))4 2)))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Active.
 have[LeftIndex RightIndex]:=ReferenceRVCBitwiseSources.ReferenceRVCBitwiseSources.actual_read_sources view f Supported Active.
 have Left:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read(ReferenceRFBitwiseData.ReferenceRFBitwiseData.left_port f)view(ReferenceRFBitwiseData.ReferenceRFBitwiseData.left_port_member f).
 cbn zeta in Left. rewrite ReferenceRFBitwiseData.ReferenceRFBitwiseData.left_root LeftIndex in Left.
 have Aliased:ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.aliased_right f=true by destruct f;try discriminate Supported;reflexivity.
 have Right:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read(ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_port f)view(ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_port_member f).
 cbn zeta in Right. rewrite(ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_root f Aliased)RightIndex in Right.
 rewrite(prime_index _ 9 7 (erefl _))(prime_index _ 4 2 (erefl _)). split;first exact Left.
 unfold ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value. rewrite Aliased Right ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem same_owner_register_agreement choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)current_older current_inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)current_older current_inputs states)owner f:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.supported f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store current))=false ->
 exists issue_store cycle older inputs0 states0 inputs1 past_tokens past_stores
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older inputs0 states0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)states0 inputs1 states) enqueue source_store,
 stores owner=Some issue_store /\k=cycle.+1 /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle states0 past_tokens past_stores /\
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true /\
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 (RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before) ->
 is_zero(Store.acc 50659%num source_store)=true ->
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue_store)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.left f)(ActualRegisterLane.ActualRegisterLane.lane_store current)) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue_store)=ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f(ActualRegisterLane.ActualRegisterLane.lane_store current)).
Proof.
 move=>Slot Ordinary Active.
 have[issue[cycle[older[inputs0[states0[inputs1[past_tokens[past_stores[before[after[At[Cycle[Past[Reset Reads]]]]]]]]]]]]]]:=RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.preceding_relation_indexed_reads choices k states tokens stores History current_older current_inputs current owner Slot.
 have[issue2[enqueue[source[ex1[wb1[ex2[wb2[At2[Earlier[Capture[Word[Flags[Writer1[Writer2 Fields]]]]]]]]]]]]]]:=CheckerRVCBitwiseRegisterIndices.CheckerRVCBitwiseRegisterIndices.same_owner_register_indices choices k states tokens stores History current owner f Slot Ordinary Active.
 rewrite At in At2. injection At2 as Equal. subst issue2.
 exists issue,cycle,older,inputs0,states0,inputs1,past_tokens,past_stores,before,after,enqueue,source.
 split;first exact At. split;first exact Cycle. split;first exact Past. split;first exact Reset. split;first exact Earlier. split;first exact Capture.
 move=>Previous Normal. have[K1[K2[Index1 Index2]]]:=Fields Normal.
 have[LRef RRef]:=compressed_reads current f Ordinary Active.
 have LRead:=Reads Previous false K1.
 change(Store.acc 8326%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8099%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store current))in LRead.
 rewrite Index1 in LRead. split.
 - rewrite LRead LRef ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - change(Store.acc 8102%num issue=[::false])in K2.
   have RRead:=Reads Previous true K2.
   change(Store.acc 8325%num issue=Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 8098%num issue)))(ActualRegisterLane.ActualRegisterLane.lane_store current))in RRead.
   rewrite Index2 in RRead. rewrite RRead RRef. reflexivity.
Qed.
Print Assumptions compressed_reads.
Print Assumptions same_owner_register_agreement.
End CheckerRVCBitwiseReadAgreement.
