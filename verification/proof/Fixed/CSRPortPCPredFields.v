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
From NutFixed Require CSRPortPCPredQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import CSRPortPCPredDual CSRPortPCPredRegisters CSRPortQueuePush.
Module PCPredFields.
Import CSRPortPCPredQueue.CSRPortPCPredQueue PCPredDual.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem step {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1) f :
 is_zero (Store.acc 2%num (lane_store v))=true ->
 held f (lane_store u)=match RFCSRPush.select f (lane_store v) with
 | Some p=>decoded p (lane_store v) | None=>held f (lane_store v) end.
Proof.
 move=> Low. have snap:=RFStorage.snapshot v.
 have Carry:Store.acc (reg f) (lane_store u)=Store.acc (reg f) (C.next_registers (view_state v))
   :=CSRPortPCPredRegisters.CSRPortPCPredRegisters.carry u (bank f) _ (view_root v).
 rewrite /held Carry (transition v f) Low.
 have V:=PCPredDual.advance snap f.
 change (Store.acc (CSRPortPCPredRegisters.CSRPortPCPredRegisters.data (bank f)) (lane_store v) = PCPredDual.result f (lane_store v) (view_types v)) in V.
 rewrite V /PCPredDual.result.
 have Port:CSRPortQueuePush.CSRPortQueuePush.select_source f (lane_store v) (view_types v)=RFCSRPush.select f (lane_store v):=RFCSRPush.port snap f.
 rewrite Port. case:(RFCSRPush.select _ _)=>[q|];by rewrite /decoded !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma capture_slot choices initial past f packet p :
 RFCSRPush.written f past=Some (packet,p) ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 held f (lane_store v)=decoded p packet.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRPush.written]. case Rst:(is_zero _); last discriminate.
 case Port:(RFCSRPush.select f s)=>[q|]; move=> Eq xs states phase sample final v Log;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; have Step:=step w v f Rst;
 rewrite Port in Step.

 - injection Eq as V P. subst packet. subst p. exact Step.
 - exact (Logic.eq_trans Step (IH Eq _ _ _ _ _ w Tail)).
Qed.
Lemma fields choices initial past issue f pkt p :
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=CSRPortPCPredQueue.CSRPortPCPredQueue.index f ->
 forall xs states, logged choices initial xs states past ->
 Store.acc 8976%num issue=decoded p pkt.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRIssue.issued RFCSRPush.issued]. case E:(is_zero _); move=> Eq Src Pos xs states Log;
 have [prefix [pre [i [w [Tail [Val _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - exact (IH Eq Src Pos _ _ Tail).
 - have V:=Some_inj Eq. subst issue. subst s.
     have H:=capture_slot _ _ _ _ _ _ Src _ _ _ _ _ w Tail.
   exact (Logic.eq_trans (CSRPortPCPredQueue.CSRPortPCPredQueue.issue (RFStorage.snapshot w) f Pos) H).
Qed.
Print Assumptions fields.
End PCPredFields.
