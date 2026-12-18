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
From NutFixed Require Import PCPortQueue PCPortRegisters PCPortCursor PCPortReference PCPortHistory RFPortLink.
From NutFixed Require Import RFPortJointPC RFPortJointMode RFPortJointBus RFPortJointWindow PCPortCursor.
From NutFixed Require Import RFPortJointPCOrigin RFPortJointPCDual CommitPCContract RFPortJointCursor.
Module RFJointPCStream.
Import RFJointPC.
Definition pc := CommitPCContract.CommitPCContract.pc_sign_extension39.
Definition addr src := C.fit (Fuint 39) (Store.acc 86767%num src).
Definition reset_vector:=C.fit (Fuint 39) PCPortReference.PCPortReference.boot.
Definition successor w src := C.fit (Fuint 39)
 (if is_zero (Store.acc 8559%num w) then Store.acc 82719%num src else Store.acc 8561%num w).
(* These obligations concern the older redirect, branch destination or
   predicted stride. No architectural current PC, checker PC or GPR
   comparison is an input. *)
Definition target u w src :=
 let destination:=pc (successor w src) in
 if is_zero (Store.acc 19315%num u) then
   if is_zero (Store.acc 19530%num u)
   then C.fit (Fuint 64) (Store.acc 19528%num u)=destination
   else PCPortReference.PCPortReference.sequential (pc (addr src)) u=destination
 else C.fit (Fuint 64) (Store.acc 19314%num u)=destination.
Definition captured past issue f pkt n src :=
 RFJointPCOrigin.packet past issue f pkt n src /\
 RFJointPCDual.decoded true pkt=addr src.
(* A local order contract: first IBF origin starts at reset, subsequent
   origins follow the preceding prediction unless redirected by WB.
   Squashed, inactive and held cycles do not advance the stream. *)
Inductive series:seq Store.t -> option bits -> Prop :=
 | empty:series [::] None
 | reset u rest:is_zero (Store.acc 10444%num u)=false ->
   series (u::rest) (Some reset_vector)
 | wait u rest pending:series rest pending ->
   is_zero (Store.acc 10444%num u)=true ->
   is_zero (Store.acc 11610%num u)=true ->
   series (u::rest) pending
 | send u w x past issue f pkt n src:
   series (w::x::past) (Some (addr src)) ->
   is_zero (Store.acc 10444%num u)=true ->
   is_zero (Store.acc 11610%num u)=false ->
   captured past issue f pkt n src -> target u w src ->
   series (u::w::x::past) (Some (successor w src)).
Lemma fit_pc a:C.fit (Fuint 64) (pc a)=pc a.
Proof. unfold pc,CommitPCContract.CommitPCContract.pc_sign_extension39. exact (T.fit_idempotent _ _). Qed.
Theorem advance stores pending:series stores pending ->
 cursor stores=option_map pc pending.
Proof.
 move=> H. induction H as [|u rest Low|u rest next Hist IH Warm Idle|u w x past issue f pkt n src Hist IH Warm Active Payload Next].
 - reflexivity.
 - cbn [cursor]. rewrite Low. reflexivity.
 - change ((if is_zero (Store.acc 10444%num u) then
    option_map (fun a=>PCPortReference.PCPortReference.retire a u) (cursor rest)
    else Some PCPortReference.PCPortReference.boot)=option_map pc next).
   rewrite Warm IH. destruct next as [a|];last reflexivity.
   cbn [option_map]. by rewrite /PCPortReference.PCPortReference.retire Idle fit_pc.
 - change ((if is_zero (Store.acc 10444%num u) then
    option_map (fun a=>PCPortReference.PCPortReference.retire a u) (cursor (w::x::past))
    else Some PCPortReference.PCPortReference.boot)=option_map pc (Some (successor w src))).
   rewrite Warm IH. cbn [option_map]. rewrite /PCPortReference.PCPortReference.retire Active.
   unfold target in Next. cbn zeta in Next.
   case:(is_zero (Store.acc 19315%num u)) in Next *;
    [case:(is_zero (Store.acc 19530%num u)) in Next *|]; by rewrite Next.
Qed.
Print Assumptions advance.
End RFJointPCStream.
