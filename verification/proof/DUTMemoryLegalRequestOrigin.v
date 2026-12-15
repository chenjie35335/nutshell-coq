From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTLSULegalInputRun EXWBLegalInstructionRun DUTLSURequestOwner DUTLSUInputFUClass EXFunctionFUInputOrigin DUTQueueNoSecondCapture.
Module DUTMemoryLegalRequestOrigin.




Local Opaque lo_module_0_stmts OX_R.eval_module.
Lemma idle_request_fu_one {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 intros Idle Active.
 case Match:(Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 3 1).
 - exact(eqP Match).
 - have Wrong:Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 1.
   { intros Equal. by rewrite Equal eqxx in Match. }
   have Disabled:=DUTLSUInputFUClass.DUTLSUInputFUClass.non_lsu_disables_input choices phase previous inputs states view Wrong.
   have NoRequest:=DUTLSURequestOwner.DUTLSURequestOwner.idle_no_input_disables_request view Idle Disabled.
   rewrite NoRequest in Active. discriminate Active.
Qed.
Theorem prefix_request_origin choices inputs initial sample samples future final phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final) :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num (sample::samples) initial=Some final ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists last tokens stores id enqueue source_store,
 EXFunctionHistory.EXFunctionHistory.origin_history choices last final tokens stores /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
 enqueue < id /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 EXWBLegalInstructionRun.EXWBLegalInstructionRun.legal_instruction choices (Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source_store) /\
 Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num source_store) /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source_store) /\
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 intros Whole Initialize Along Run Active.
 have [idle_state [IdleRoot Idle]]:=DUTLSULegalInputRun.DUTLSULegalInputRun.execute_idle choices inputs initial sample samples future final Whole Initialize Along Run.
 have IdleSame:idle_state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite IdleRoot in Other. exact(Some_inj Other). }
 subst idle_state.
 have [last [tokens [stores [state [Root [History [Valid [EXLegal WBLegal]]]]]]]]:=EXWBLegalInstructionRun.EXWBLegalInstructionRun.execute_legal_instructions choices inputs initial sample samples future final Whole Initialize Along Run.
 have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact(Some_inj Other). }
 subst state.
 have [id Slot]:=DUTLSURequestOwner.DUTLSURequestOwner.idle_request_has_ex_owner view tokens Valid Idle Active.
 have FUOne:=idle_request_fu_one view Idle Active.
 have [enqueue [second [source_store [Earlier [Event [Word [Raw [Function FU]]]]]]]]:=EXFunctionFUInputOrigin.EXFunctionFUInputOrigin.actual_ex_input_origin choices last final tokens stores History _ Root id Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source_store Event.
 subst second.
 exists last,tokens,stores,id,enqueue,source_store.
 split; first exact History.
 split; first exact Slot.
 split; first exact Earlier.
 split; first exact Event.
 split; first exact (EXLegal id Slot).
 split; first exact Word.
 split; first exact Function.
 split; first exact FU.
 exact FUOne.
Qed.
Print Assumptions idle_request_fu_one.
Print Assumptions prefix_request_origin.
End DUTMemoryLegalRequestOrigin.
