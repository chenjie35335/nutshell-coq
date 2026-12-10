From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CheckerBitwiseWriteback ReferenceRFBitwiseData.
Module CheckerBitwiseDataAgreement.
Definition operands_match f issue reference :=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.left f)reference) /\
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)=ReferenceRFBitwiseData.ReferenceRFBitwiseData.right_value f reference.
Lemma operation_compatibility f left right :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate(CheckerBitwisePastEX.CheckerBitwisePastEX.operation f)left right=
 ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.calculate(ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.op f)left right.
Proof. destruct f;cbn;intro H;try discriminate H;reflexivity. Qed.
Lemma expression_agreement f issue reference :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 operands_match f issue reference ->
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate(CheckerBitwisePastEX.CheckerBitwisePastEX.operation f)
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8326%num issue))(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 8325%num issue)))=
 ReferenceRFBitwiseData.ReferenceRFBitwiseData.expression f reference.
Proof. move=>Ordinary[Left Right]. rewrite(operation_compatibility f _ _ Ordinary)Left Right. reflexivity. Qed.
Theorem same_owner_data_agreement choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store cycle older ex_inputs ex_states wb_inputs wb_states ex_tokens ex_stores
 (ex_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older ex_inputs ex_states)
 (wb_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)ex_states wb_inputs wb_states),
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 k=cycle.+2 /\ EXFunctionHistory.EXFunctionHistory.origin_history choices cycle ex_states ex_tokens ex_stores /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token ex_tokens=Some owner /\ ex_stores owner=Some issue_store /\
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle.+1 wb_states
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_stores) /\
 RFPendingEffect.RFPendingEffect.physical_contract (RFPendingEffect.RFPendingEffect.actual_effect wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens)) /\
 RFPendingEffect.RFPendingEffect.effect_wb_token (RFPendingEffect.RFPendingEffect.actual_effect wb_view cycle.+1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens cycle(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)ex_tokens))=Some owner /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc(41619%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8326%num)issue_store) /\
 Store.acc(41618%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8325%num)issue_store) /\
 Store.acc(41617%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=
 (if is_zero(Store.acc(50659%num)source_store) then from_nat 7(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.code f) else from_nat 7 0) /\
 Store.acc(7967%num)(ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=
 (if is_zero(Store.acc(50659%num)source_store) then from_nat 3 0 else from_nat 3 3) /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTALUBitwise64LocalFacts.DUTALUBitwise64LocalFacts.calculate(CheckerBitwisePastEX.CheckerBitwisePastEX.operation f)
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8326%num)issue_store))
 (LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(8325%num)issue_store)))) /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 operands_match f issue_store(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc(8025%num)(ActualRegisterLane.ActualRegisterLane.lane_store wb_view)=
 ReferenceRFBitwiseData.ReferenceRFBitwiseData.expression f(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Slot Ordinary Active.
 have [issue_store [enqueue [source_store [cycle [older [ex_inputs [ex_states [wb_inputs [wb_states [ex_tokens [ex_stores [ex_view [wb_view [At [Earlier [Capture [Cycle [Past [EXSlot [PastAt [WBHistory [Contract [WBSlot [Instruction [Left [Right [Function [FU Output]]]]]]]]]]]]]]]]]]]]]]]]]]]]:=CheckerBitwiseWriteback.CheckerBitwiseWriteback.same_owner_writeback choices k states tokens stores History view owner f Slot Ordinary Active.
 exists issue_store,enqueue,source_store,cycle,older,ex_inputs,ex_states,wb_inputs,wb_states,ex_tokens,ex_stores,ex_view,wb_view.
 apply(conj At). apply(conj Earlier). apply(conj Capture). apply(conj Cycle). apply(conj Past). apply(conj EXSlot). apply(conj PastAt). apply(conj WBHistory). apply(conj Contract). apply(conj WBSlot). apply(conj Instruction). apply(conj Left). apply(conj Right). apply(conj Function). apply(conj FU).
 split;first exact Output.
 move=>Normal Match. rewrite(Output Normal). exact(expression_agreement f _ _ Ordinary Match).
Qed.
Print Assumptions expression_agreement.
Print Assumptions same_owner_data_agreement.
End CheckerBitwiseDataAgreement.
