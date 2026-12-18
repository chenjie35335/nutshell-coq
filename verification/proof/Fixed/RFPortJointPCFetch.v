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
From NutFixed Require Import DUTFrontendPipelineHistory DUTFrontendPipelineInitial FrontendPCTransport.
Module RFJointPCFetch.
Import DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* Newest sample first. The timestamp uses the length before capture. *)
Fixpoint walk (past:seq Store.t) : origin := match past with
 | [::]=>None | s::tail=>advance (size tail) s (walk tail) end.
Definition address (s:Store.t) (entry:origin) :=
 forall n packet,entry=Some(n,packet) ->
 Store.acc 81525%num s=C.fit (Fuint 39) (Store.acc 86767%num packet).
Lemma owner past n packet:walk past=Some(n,packet) ->
 exists before after,past=after++packet::before /\ n=size before /\
 is_zero (Store.acc 82683%num packet)=false.
Proof.
 induction past as [|s tail IH];first discriminate.
 cbn [walk]. rewrite /advance. case:(is_zero (Store.acc 1343%num s) && is_zero (Store.acc 82722%num s));last discriminate.
 case Cap:(is_zero (Store.acc 82683%num s)).
 - case:(is_zero _);last discriminate.
   move=> At. have [pre [post [Eq Rest]]]:=IH At.
   exists pre,(s::post). by rewrite Eq.
 - move=> At. injection At as H J. subst n packet.
   exists tail,[::]. by split;[|split].
Qed.
Theorem replay choices init initial past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 correspondence (lane_store v) (walk past) /\ address (lane_store v) (walk past).
Proof.
 move=> Init. induction past as [|s ss IH];move=> xs states phase sample final v Log.
 - have E:initial=states.
   { inversion Log. reflexivity. }
   subst states. split;last by move=> n src.
   split;last by move=> n src.
   exact (DUTFrontendPipelineInitial.DUTFrontendPipelineInitial.first_valid_zero _ _ _ _ _ _ v Init).
 - have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   subst s. have [Live Prior]:=IH _ _ _ _ _ w Tail.
   split;first exact (advance_correspondence _ _ _ _ _ _ _ _ _ _ w v Live).
   move=> n src. cbn [walk]. rewrite /advance.
   case:(is_zero (Store.acc 1343%num (lane_store w)) && is_zero (Store.acc 82722%num (lane_store w)));last discriminate.
   rewrite (FrontendPCTransport.FrontendPCTransport.actual_two_views _ _ _ _ _ _ _ _ w v).
   case:(is_zero (Store.acc 82683%num (lane_store w))).
   + case:(is_zero _);last discriminate.
     move=> At. by rewrite (Prior n src At) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
   + move=> At. injection At as H J. subst n src.
     by rewrite (FrontendPCTransport.FrontendPCTransport.ibf_output_pc w) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions replay.
End RFJointPCFetch.
