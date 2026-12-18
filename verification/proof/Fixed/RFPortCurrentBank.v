From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage.
From NutFixed Require Import RFPortJoint.
Module RFCurrentBank.
Import ReferenceLayout.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp.
(* The operand reader consumes the current reference bank, whereas the
   joint induction stores its invariant for next registers. *)
Theorem current accept (Valid:RFJoint.proved accept) e choices initial input xs states st :
 List.In e lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFTrace.history choices initial xs states st ->
 exists stores, logged choices initial xs states stores /\
  (RFJoint.controls accept e (behead stores) ->
   low 64(Store.acc(state_reg e)(C.current_values st))=
   RFJoint.before(index e)(behead stores)).
Proof.
 move=>Member Init Trace.
 destruct Trace as [st Root Zero|prefix previous old sample states st Trace Eval Root Update].
 - have [r [H [Cur Next]]]:=RFStorage.initial e choices input initial Member Init.
   rewrite Root in H. have Same:=Some_inj H. subst r.
   exists [::]. split; first constructor.
   move=>_. change(low 64(Store.acc(state_reg e)(C.current_values st))=nseq 64 false).
   rewrite Cur. exact RFJoint.low_zero.
 - have [past [Log [Old [Dut [Current [Stored Match]]]]]]:=
     RFJoint.both_banks accept Valid e choices initial input prefix previous old Member Init Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have H:=view_root v. rewrite Root in H. have Same:=Some_inj H. subst st.
   exists(lane_store v::past). split.
   + exact(append choices initial prefix previous past sample states (view_state v) Log Eval Root).
   + move=>Controls. change(low 64(Store.acc(state_reg e)(lane_store v))=RFJoint.before(index e)past).
     rewrite (RFStorage.carry v e _ Member Old). exact(Stored Controls).
Qed.
Print Assumptions current.
End RFCurrentBank.
