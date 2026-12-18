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
From NutUpdated Require CSRPortIssueRegisters CSRPortIssueCapture EventPortSignals.
Module RFCSRIssue.
Module G := CSRPortIssueRegisters.CSRPortIssueRegisters.
Module L := CSRPortIssueCapture.CSRPortIssueCapture.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Newest sample first. A stall can retain a packet for an arbitrary number
   of samples. The witness must be an actual issue pulse in this prefix. *)
Fixpoint issued (xs:seq Store.t) :=
 if xs is s::ss then if is_zero (Store.acc 8924%num s) then issued ss else Some s
 else None.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma history choices initial past origin :
 issued past=Some origin ->
 forall xs states phase sample final (v:edge_view choices phase states sample final),
 logged choices initial xs states past ->
 forall b, L.held b (lane_store v)=L.fresh b origin.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [issued]. case E:(is_zero (Store.acc 8924%num s)); move=> Q xs states phase sample final v Log b;
 have [p [pre [i [w [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 subst s; have [Hold Accept]:=L.locked w v.
 - rewrite (Hold E b). exact (IH Q _ _ _ _ _ w Tail b).
 - have Same:=Some_inj Q. subst origin. exact (Accept E b).
Qed.
Definition inst s := C.fit (Fuint 64) (Store.acc 8978%num s).
Definition right s := C.fit (Fuint 64) (Store.acc 8925%num s).
Definition unit s := C.fit (Fuint 3) (Store.acc 8937%num s).
Theorem ports choices initial xs states past origin phase sample final
 (v:edge_view choices phase states sample final) :
 logged choices initial xs states past -> issued past=Some origin ->
 Store.acc 76023%num (lane_store v) = inst origin /\
 Store.acc 8355%num (lane_store v) = right origin /\
 Store.acc 8367%num (lane_store v) = unit origin.
Proof.
 move=> Log Q. have H:=history choices initial _ _ Q _ _ _ _ _ v Log.
 split; last exact (conj (H G.Right) (H G.Unit)).
 have Link:=path_value (RFStorage.snapshot v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have I:Store.acc 8408%num (lane_store v)=inst origin:=H G.Inst.
 unfold lane_store in I |- *. by rewrite Link I /inst T.fit_idempotent.
Qed.
Print Assumptions history.
Print Assumptions ports.
End RFCSRIssue.
