From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import EXFunctionFUInputOrigin DUTQueueNoSecondCapture DUTRawRegisterIndex DUTDecoderLSUNonAtomic.
Module EXLSUNonAtomicFunction.



Lemma low7_fit64 word : low 7(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)=low 7 word.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(@low_low word 7 64 Logic.eq_refl). Qed.
Theorem same_owner_lsu_bit5 choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state ->
 forall id,EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 low 7(Store.acc 7678%num (firrtl.LoCircuit.LoCircuit.current_values state))<>from_nat 7 47 ->
 Store.acc 7967%num(firrtl.LoCircuit.LoCircuit.current_values state)=from_nat 3 1 ->
 nth false(Store.acc 7966%num(firrtl.LoCircuit.LoCircuit.current_values state))5=false.
Proof.
 intros History state Root id Slot Different FU.
 have [enqueue [second [source_store [Earlier [Event [Word [Raw [Function InputFU]]]]]]]]:=EXFunctionFUInputOrigin.EXFunctionFUInputOrigin.actual_ex_input_origin choices k states tokens stores History state Root id Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source_store Event.
 subst second.
 have [older [inputs [past [origins [view [Past [Same Capture]]]]]]]:=Event.
 subst source_store.
 have SourceOpcode:low 7(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47.
 { rewrite Word low7_fit64 in Different. exact Different. }
 have RawOpcode:low 7(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47.
 { rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) low7_fit64 in SourceOpcode. exact SourceOpcode. }
 have InputClass:firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1.
 { rewrite -InputFU. exact FU. }
 have Clear:=DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.input_lsu_non_atomic view false RawOpcode InputClass.
 rewrite Function. exact Clear.
Qed.
Print Assumptions same_owner_lsu_bit5.
End EXLSUNonAtomicFunction.
