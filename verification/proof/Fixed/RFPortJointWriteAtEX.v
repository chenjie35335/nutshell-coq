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
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import EventPortCommit EventPortCommitRegisters RFPortJointWritePulse
 RFPortJointWenCapture RFPortForwardDestCapture EdgeSnapshot.
Module RFJointWriteAtEX.
Import EventPortCommitRegisters.EventPortCommitRegisters ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma gate {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let s:=C.current_values st in
 Store.acc 8321%num s=[::true] ->
 size (Store.acc 8275%num s) = 1 ->
 Store.acc 8429%num s=Store.acc 8275%num s.
Proof.
 cbn zeta. move=> Valid Size.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ RFJointWritePulse.member) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (wire snap _ _ (proj1 RFJointWritePulse.types)) (wire snap _ _ (proj2 RFJointWritePulse.types)) Valid in V.
 rewrite (path_value snap _ _ _ _ RFJointWritePulse.wb) V.
 case W:(is_zero (Store.acc 8275%num (C.current_values st))).
 - by rewrite (EventPortCommit.EventPortCommit.bit_false _ Size W).
 - by rewrite (EventPortCommit.EventPortCommit.bit_true _ Size W).
Qed.
Definition writes i x:= ~~is_zero (C.fit (Fuint 1) (Store.acc 8872%num x)) &&
 (to_nat (Store.acc 8419%num x)==i).
Theorem actual {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) (u:edge_view choices p2 s1 i2 s2) i :
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 is_zero (Store.acc 8544%num (lane_store w))=true /\
 wrote i (lane_store w)=writes i (lane_store v).
Proof.
 move=> Live. have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v w u Live.
 have A:=EdgeSnapshot.snapshot w. have B:=EdgeSnapshot.snapshot u.
 have Enabled:=EventPortCommit.EventPortCommit.from_reference B Live.
 have Ty:=wire A _ _ (proj2 RFJointWritePulse.types).
 have WB:=live w ValidCommit u Ty Enabled.
 change (is_zero (C.fit (Fuint 1) (Store.acc 8321%num (lane_store w)))=false) in WB.
 have Valid:Store.acc 8321%num (lane_store w)=[::true].
 { apply EventPortCommit.EventPortCommit.bit_true.
   - by rewrite /lane_store (path_value A _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) fit_uint_low size_low.
   - exact (EventPortCommit.EventPortCommit.unfit _ _ WB). }
 have Reg:=carry u ValidCommit _ (view_root w).
 rewrite (next w ValidCommit) /body /ref value_mux !value_ref value_literal in Reg.
 cbn [L.type_of_fexpr reg reset data lane_store] in Reg.
 rewrite Ty in Reg.
 have Running:is_zero (Store.acc 8544%num (lane_store w))=true.
 { unfold lane_store. rewrite (path_value A _ _ _ _ RFJointWritePulse.isu) -(path_value A _ _ _ _ RFJointWritePulse.wbu).
   case X:(is_zero _);first reflexivity.
   rewrite X in Reg. by rewrite Reg in Enabled. }
 split;first exact Running.
 have W:=RFPortJointWenCapture.RFPortJointWenCapture.enable v w Fire.
 have D:=RFPortForwardDestCapture.RFPortForwardDestCapture.destination v w Fire.
 have Size:size (Store.acc 8275%num (lane_store w)) = 1 by rewrite W fit_uint_low size_low.
 have Gate:=gate A Valid Size. unfold lane_store in *.
 by rewrite /wrote Running Gate W D.
Qed.
Print Assumptions actual.
End RFJointWriteAtEX.
