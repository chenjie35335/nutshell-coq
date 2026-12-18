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
From NutUpdated Require Import RFPortCSROwned RFPortCSRRight.
From NutUpdated Require CSRPortQueueRead PCPortQueue.
Module RFCSRQueue.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Import CSRPortQueueRead.CSRPortQueueRead.
(* RFCSRIssue records the last enabled issue event. *)
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition field_at s f z := C.fit (Fuint (bits_of z)) (Store.acc (lane z f) s).
Definition slot_packet s f :=
 field_at s f SrcKind=[::true] /\ field_at s f RfSrc=zeros 5 /\
 field_at s f FunctionalUnit=from_nat 3 3 /\
 field_at s f Immediate=sext 52 (RFCSRAddress.A.address (RFCSRAddress.J.payload (field_at s f Instruction))).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma produce {choices phase states st te} (snap:S.snapshot choices phase states st te) f :
 let s:=C.current_values st in
 Store.acc 312%num s=PCPortQueue.PCPortQueue.index f ->
 slot_packet s f -> RFCSROwned.issue_packet s.
Proof.
 move=> s Pos [Kind [Zero [CSR Imm]]].
 have H z : Store.acc (output z) s=field_at s f z := joint snap f Pos z.
 have A:=H SrcKind. have B:=H RfSrc. have C0:=H FunctionalUnit.
 have D:=H Immediate. have E:=H Instruction.
 cbn [output] in A,B,C0,D,E.
 have Right:=RFCSRRight.immediate snap (Logic.eq_trans A Kind) (Logic.eq_trans B Zero).
 change (Store.acc 8925%num s=low 64 (Store.acc 8488%num s)) in Right.
 unfold RFCSROwned.issue_packet,RFCSRIssue.right,RFCSRIssue.unit,RFCSRIssue.inst.
 have Ins:C.fit (Fuint 64) (field_at s f Instruction)=field_at s f Instruction.
 { unfold field_at. cbn [bits_of]. apply T.fit_idempotent. }
 have S0:size(field_at s f Immediate) = 64 by rewrite /field_at T.fit_uint_low size_low.
 rewrite Right D E Ins C0 CSR -T.fit_uint_low T.fit_idempotent (T.fit_at_width _ _ S0).
 split; first exact Imm. apply T.fit_at_width. apply size_from_nat.
Qed.
Lemma issue_view choices initial past issued :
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
Inductive accepts e s prev : seq Store.t -> Prop :=
 | commit k origin rest issue f :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   RFCSRIssue.issued rest=Some issue ->
   Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
   slot_packet issue f -> CSRXLen.rv64 s ->
   CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) origin) ->
   accepts e s prev (origin::rest).
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final u Log Event.
 destruct Event as [k origin rest issue f Sel Hit Issued Pos Packet Mode Align].
 have [ys [prior Prior]]:=RFProduct.suffix _ _ _ _ _ Log [::prev;origin] rest Logic.eq_refl.
 have [p [st [te [last [Snap Eq]]]]]:=issue_view _ _ _ _ Issued _ _ Prior.
 subst issue.
 apply (RFCSROwned.checked _ _ _ _ _ _ _ _ _ _ u Log).
 exact (RFCSROwned.commit _ _ _ k _ _ _ Sel Hit Issued (produce Snap f Pos Packet) Mode Align).
Qed.
Print Assumptions produce.
Print Assumptions checked.
End RFCSRQueue.
