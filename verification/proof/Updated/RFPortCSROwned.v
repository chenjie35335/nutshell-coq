From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutProof Require ValueFlowCertificates.
From NutUpdated Require Import RFPortCSR64 RFPortCSRAddress RFPortCSRHistory RFPortCSRUnit.
Module RFCSROwned.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module I := RFCSRIssue.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition issue_packet s :=
 I.right s = sext 52 (RFCSRAddress.A.address (RFCSRAddress.J.payload (I.inst s))) /\
 I.unit s = from_nat 3 3.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Inductive accepts e s prev : seq Store.t -> Prop :=
 | commit k origin rest issue :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   I.issued rest=Some issue -> issue_packet issue -> CSRXLen.rv64 s ->
   CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) origin) ->
   accepts e s prev (origin::rest).
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final u Log Event.
 destruct Event as [k origin rest issue Sel Hit Issued [Arg FU] Mode Align].
 have [p [pre [i [w [Tail [Prev _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [old [j [v [Prior [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 subst origin. subst prev.
 have [Inst [Right Unit]]:=I.ports _ _ _ _ _ _ _ _ _ v Prior Issued.
 have Packet:RFCSRAddress.packet (lane_store v) by rewrite /RFCSRAddress.packet Inst Right.
 have [Fire Addr]:=RFCSRAddress.aligned v w u _ _ Sel Packet.
 have Code:=RFCSRUnit.captured v w Fire.
 rewrite Unit FU T.fit_at_width in Code; last exact (size_from_nat _ _).
 apply (RFCSRAddress.checked _ _ _ _ _ _ _ _ _ _ u Log).
 exact (RFCSRAddress.commit _ _ _ k _ _ Sel Hit Code Packet Mode Align).
Qed.
Print Assumptions checked.
End RFCSROwned.
