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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortCSRHistory.
Module RFForwardIssue.
Import RFForwardOperands.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Definition held (right:bool) := if right then 8355%num else 8356%num.
Lemma issued_view choices initial past issued :
 RFCSRIssue.issued past=Some issued ->
 forall xs states, logged choices initial xs states past ->
 exists phase st te end_states, S.snapshot choices phase end_states st te /\ C.current_values st=issued.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued]. case E:(is_zero _); move=> Eq xs states Log;
 have [p [pre [i [w [Tail [_ [st [te [Snap Val]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (IH Eq _ _ Tail).
 - have Same:=Some_inj Eq. subst s. exists (F.Cycle (size p)), st, te, states. by split.
Qed.
Lemma fit right s : C.fit (Fuint 64) (forwarded right s)=forwarded right s.
Proof.
 rewrite dut_fit_uint_low /forwarded. case: (ex _ _);first exact (low_low _ (leqnn 64)).
 case: (wb _ _);first exact (low_low _ (leqnn 64)).
 exact (bank_fit _ _).
Qed.
Theorem actual choices initial xs states s past issue right :
 logged choices initial xs states (s::past) ->
 RFCSRIssue.issued past=Some issue ->
 Store.acc (source_kind right) issue=[::false] ->
 Store.acc (held right) s=forwarded right issue.
Proof.
 move=> Log Owner Kind.
 have [p [old [i [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst s.
 have Held:=RFCSRIssue.history choices initial _ _ Owner _ _ _ _ _ v Tail.
 have Source:Store.acc (held right) (lane_store v)=C.fit (Fuint 64) (Store.acc (operand right) issue).
 { destruct right;[exact (Held RFCSRIssue.G.Right)|exact (Held RFCSRIssue.G.Left)]. }
 have [ph [st [te [endstates [Snap View]]]]]:=issued_view choices initial _ _ Owner _ _ Tail.
 subst issue. rewrite Source (RFForwardOperands.actual Snap right Kind).
 exact (fit _ _).
Qed.
Print Assumptions actual.
End RFForwardIssue.
