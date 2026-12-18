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
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
Module RFJointWBFields.
Import RFPortJointWBQueueRead.RFPortJointWBQueueRead RFPortJointWBQueuePush.RFPortJointWBQueuePush.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* The same physical slot and enqueue port as the instruction and destination fields. *)
Lemma capture choices initial past f packet p :
 RFCSRPush.written f past=Some (packet,p) ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 forall z, retained (z,f) (lane_store v)=decoded z p packet.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRPush.written]. case Rst:(is_zero _); last discriminate.
 case Port:(RFCSRPush.select f s)=>[q|]; move=> Eq xs states phase sample final v Log z;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; have Step:=RFPortJointWBQueueStep.RFPortJointWBQueueStep.step w v f Rst z;
 have Tag:select_source f (lane_store w) (view_types w)=RFCSRPush.select f (lane_store w)
   := (RFCSRPush.port (RFStorage.snapshot w) f);
 rewrite Tag Port in Step.
 - injection Eq as V P. subst packet. subst p. exact Step.
 - exact (Logic.eq_trans Step (IH Eq _ _ _ _ _ w Tail z)).
Qed.
Lemma fields choices initial past issue f pkt p :
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 forall xs states, logged choices initial xs states past ->
 forall z, Store.acc (output z) issue=decoded z p pkt.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued RFCSRPush.issued]. case E:(is_zero _); move=> Eq Src Pos xs states Log z;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (IH Eq Src Pos _ _ Tail z).
 - have V:=Some_inj Eq. subst issue. subst s.
   have H:retained (z,f) (lane_store w)=decoded z p pkt:=
     capture _ _ _ _ _ _ Src _ _ _ _ _ w Tail z.
   exact (Logic.eq_trans (joint (RFStorage.snapshot w) f Pos z) H).
Qed.
Print Assumptions fields.
End RFJointWBFields.
