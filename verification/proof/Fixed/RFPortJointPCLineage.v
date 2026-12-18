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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortJointPCDual PCPortRegisters CSRPortQueuePush.
From NutFixed Require Import RFPortJointPCFetch CSRPortFrontendRoute FrontendPCTransport.
Module RFJointPCLineage.
Import RFJointPCFetch.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* The packet is the actual most recent enqueue in the chosen slot. *)
Definition observed past packet p :=
 p=true /\ exists pre post n ibf, past=post++packet::pre /\ walk pre=Some (n,ibf) /\
 RFJointPCDual.decoded p packet=C.fit (Fuint 39) (Store.acc 86767%num ibf) /\
 Store.acc 81527%num packet=C.fit (Fuint 64) (Store.acc 82681%num ibf).
Lemma older past packet p s : observed past packet p -> observed (s::past) packet p.
Proof.
 move=> [True [pre [post [n [ibf [Eq Props]]]]]]. split;first exact True.
 exists pre,(s::post),n,ibf. by rewrite Eq.
Qed.
Section Prefix.
Variables (choices:F.invalid_choices)(init:C.sample)(start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Theorem written f past packet p : RFCSRPush.written f past=Some (packet,p) ->
 forall xs states, logged choices start xs states past -> observed past packet p.
Proof.
 induction past as [|s tail IH];first discriminate.
 cbn [RFCSRPush.written]. case Rst:(is_zero _);last discriminate.
 case Port:(RFCSRPush.select f s)=>[q|];move=> Hit xs states Log;
 have [pre [prev [i [w [Tail [Value _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - injection Hit as A B. subst packet p s.
   have [[Live Word] PC]:=replay _ _ _ _ Init _ _ _ _ _ w Tail.
   have Snap:=RFStorage.snapshot w.
   have Sel:CSRPortQueuePush.CSRPortQueuePush.select_source f (lane_store w) (view_types w)=Some q
      :=Logic.eq_trans (RFCSRPush.port Snap f) Port.
   have [Valid Q]:=CSRPortFrontendRoute.CSRPortFrontendRoute.selected Snap f _ _ Live Sel.
   subst q. split;first reflexivity.
   unfold address in PC. case E:(walk tail)=>[[n source]|] in Valid Word PC;last discriminate.
   exists tail,[::],n,source. split;first reflexivity. split;first exact E.
   split;last exact (Word _ _ Logic.eq_refl).
   unfold RFJointPCDual.decoded. by rewrite (FrontendPCTransport.FrontendPCTransport.decoder_input_pc w)
     (PC _ _ Logic.eq_refl) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - exact (older _ _ _ _ (IH Hit _ _ Tail)).
Qed.
Theorem issued f past packet p : RFCSRPush.issued f past=Some (packet,p) ->
 forall xs states, logged choices start xs states past -> observed past packet p.
Proof.
 induction past as [|s tail IH];first discriminate.
 cbn [RFCSRPush.issued]. case:(is_zero _);move=> Hit xs states Log;
 have [pre [prev [i [w [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log; apply older.
 - exact (IH Hit _ _ Tail).
 - exact (written _ _ _ _ Hit _ _ Tail).
Qed.
End Prefix.
Print Assumptions issued.
End RFJointPCLineage.
