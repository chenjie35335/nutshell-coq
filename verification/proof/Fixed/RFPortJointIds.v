From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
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
From NutFixed Require CSRIdHistory CSRIdCertificate CSRIdStep.
Module RFJointIds.
Import ActualFlatEdgeView ActualRegisterLane CSRIdHistory.CSRIdHistory.
Definition before states := match C.state_at [::] states with
 | Some st => ids (C.next_registers st)
 | None => True end.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs R.eval_module.
Strategy -100 [nut_pending].
Lemma initialized choices i start :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] i true=Some start -> before start.
Proof.
 move=> Init. have [st [Root [H _]]]:=evaluation choices F.Initial [::] i true start I Init.
 by rewrite /before Root.
Qed.
Lemma history choices start xs states stores :
 logged choices start xs states stores -> before start -> before states.
Proof.
 move=> H. induction H as [|prefix previous prior sample states st Log IH Eval Root]; first exact (fun x=>x).
 move=> Init.
 have [t [Root0 [Z _]]]:=evaluation choices (F.Cycle (size prefix)) previous sample false states (IH Init) Eval.
 by rewrite /before Root0.
Qed.
Theorem current {choices phase previous sample states} (v:edge_view choices phase previous sample states) :
 before previous -> ids (lane_store v).
Proof.
 move=> Prev.
 have [[A0 [A1 [A2 A3]]] _]:=initialize choices phase (C.state_at [::] previous) _ _ _ _ _ Prev (view_initialize v).
 have [_ Regs]:=andP CSRIdCertificate.CSRIdCertificate.frame_checked.
 have Frame i (M:List.In i CSRIdCertificate.CSRIdCertificate.regs) :
   Store.acc i (lane_store v)=Store.acc i (view_initial_store v).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact (view_settle v).
   exact (N.all_list_member _ _ _ _ Regs M). }
 have H0 : CSRIdStep.CSRIdStep.mhartid_zero (lane_store v).
 { unfold CSRIdStep.CSRIdStep.mhartid_zero.
   rewrite (Frame (76601%num) ltac:(by left)).
   rewrite (Frame (76602%num) ltac:(do 1 right; by left)).
   rewrite (Frame (11527%num) ltac:(do 8 right; by left)).
   exact A0. }
 have H1 : CSRIdStep.CSRIdStep.mimpid_zero (lane_store v).
 { unfold CSRIdStep.CSRIdStep.mimpid_zero.
   rewrite (Frame (76603%num) ltac:(do 2 right; by left)).
   rewrite (Frame (76604%num) ltac:(do 3 right; by left)).
   rewrite (Frame (11529%num) ltac:(do 9 right; by left)).
   exact A1. }
 have H2 : CSRIdStep.CSRIdStep.marchid_zero (lane_store v).
 { unfold CSRIdStep.CSRIdStep.marchid_zero.
   rewrite (Frame (76605%num) ltac:(do 4 right; by left)).
   rewrite (Frame (76606%num) ltac:(do 5 right; by left)).
   rewrite (Frame (11531%num) ltac:(do 10 right; by left)).
   exact A2. }
 have H3 : CSRIdStep.CSRIdStep.mvendorid_zero (lane_store v).
 { unfold CSRIdStep.CSRIdStep.mvendorid_zero.
   rewrite (Frame (76607%num) ltac:(do 6 right; by left)).
   rewrite (Frame (76608%num) ltac:(do 7 right; by left)).
   rewrite (Frame (11533%num) ltac:(do 11 right; by left)).
   exact A3. }
 exact (conj H0 (conj H1 (conj H2 H3))).
Qed.
Print Assumptions initialized.
Print Assumptions history.
Print Assumptions current.
End RFJointIds.
