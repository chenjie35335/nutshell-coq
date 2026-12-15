From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require EXWBLegalInstructionRun DUTFrontendCapturedOpcode EXLSUNonAtomicFunction DUTLSUInputFUClass DUTLSUInputOwner SevenBitProjection DUTLSUConditionalIdleRun.
Module DUTLSULegalInputRun.





Lemma legal_instruction_non_atomic choices word : NutProof.EXWBLegalInstructionRun.EXWBLegalInstructionRun.legal_instruction choices word -> low 7 word<>from_nat 7 47.
Proof.
 intros [id [store [Capture [Accepted Word]]]].
 have Different:=DUTFrontendCapturedOpcode.DUTFrontendCapturedOpcode.captured_predicate_non_atomic choices id store Capture Accepted.
 rewrite Word EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.low7_fit64. exact Different.
Qed.
Local Opaque lo_module_0_stmts OX_R.eval_module.
Theorem prefix_active_non_atomic choices inputs initial sample samples future final phase previous edge_inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final) :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num (sample::samples) initial=Some final ->
 is_zero(Store.acc 41573%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 nth false(firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 7966%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))5=false.
Proof.
 intros Whole Initialize Along Run Active.
 have [last [tokens [stores [state [Root [History [Valid [EXLegal WBLegal]]]]]]]]:=NutProof.EXWBLegalInstructionRun.EXWBLegalInstructionRun.execute_legal_instructions choices inputs initial sample samples future final Whole Initialize Along Run.
 have Same:state=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Other:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other. exact(Some_inj Other). }
 subst state.
 have [id Slot]:=DUTLSUInputOwner.DUTLSUInputOwner.actual_input_has_ex_owner choices phase previous edge_inputs final view tokens Valid Active.
 have InstructionLegal:=EXLegal id Slot.
 have Opcode:=legal_instruction_non_atomic choices _ InstructionLegal.
 have FU:=DUTLSUInputFUClass.DUTLSUInputFUClass.input_active_fu_one choices phase previous edge_inputs final view Active.
 have Clear:=EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.same_owner_lsu_bit5 choices last final tokens stores History _ Root id Slot Opcode FU.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low SevenBitProjection.SevenBitProjection.low7_fields.
 cbn. exact Clear.
Qed.
Theorem execute_idle choices inputs initial first remaining future final :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(first::remaining)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num (first::remaining) initial=Some final ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] final=Some state /\ Store.acc 44938%num(firrtl.LoCircuit.LoCircuit.current_values state)=[::false;false;false].
Proof.
 intros Whole Initialize Along Run.
 have Legal:DUTLSUConditionalIdleRun.DUTLSUConditionalIdleRun.admissible_prefixes choices inputs initial.
 { intros prefix later states phase previous edge_inputs view Positive Samples PrefixRun.
   destruct prefix as [|sample done]; first discriminate Positive.
   exact(prefix_active_non_atomic choices inputs initial sample done later states phase previous edge_inputs view Samples Initialize Along PrefixRun). }
 exact(DUTLSUConditionalIdleRun.DUTLSUConditionalIdleRun.execute_idle choices inputs initial first remaining future final Whole Initialize Legal Run).
Qed.
Print Assumptions execute_idle.
Print Assumptions legal_instruction_non_atomic.
Print Assumptions prefix_active_non_atomic.
End DUTLSULegalInputRun.
