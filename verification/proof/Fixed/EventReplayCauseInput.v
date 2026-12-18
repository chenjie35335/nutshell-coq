From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow RFPortJointBits EventPortSources EventPortVector EventPortSignals MemoryEventActual CSRPortTrapPulse CSRPortPendingInputs CSRPortIFUIntrTypes CSRPortAsyncBits CSRPortEventPacked CSRPortEventPacket CSRPortEventTrace CSRPortEventBanks CSRPortEventIRQSlices CSRPortEventQueuePaths CSRPortEventQueueRead CSRPortDecoderFault CSRPortData ForwardNodes ActualEdgeSnapshot MemoryDataRequest CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointEventVisible EventPortGuard MemoryAssertion.
From NutFixed Require Import EventPortRegisters PCPortRegisters.
Module EventReplayCauseInput.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane EventPortRegisters.EventPortRegisters EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Definition code x m:=if lsb (Store.acc 75993%num x) && raised m then cause m else 0.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma encoder m:Store.acc 78466%num s=vector m ->
 Store.acc 76618%num s=from_nat 4 (code s m).
Proof.
 move=> Bits. have [T77839 Priority]:=priority snap m Bits.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Wire _]]]]]:=EventPortCommit.EventPortCommit.bits1.
 have T75982:=wire snap _ _ Wire.
 have [T76924 V76924]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20807 ltac:(by left))) Logic.eq_refl.
 change (TE.vtyp 76936%num te=Fuint 1) in T76924.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V76924.
 have Active : Store.acc 76936%num s=[::raised m].
 { rewrite V76924. change (C.fit (Fuint 1) [::raised m]=[::raised m]). by case: (raised m). }
 have [T77840 V77840]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21574 ltac:(do 33 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V77840. cbn [L.type_of_fexpr] in T77840,V77840.
 rewrite T76924 T75982 in T77840,V77840. change (TE.vtyp 77852%num te=Fuint 1) in T77840.
 have [T76606 V76606]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21575 ltac:(do 34 right;by left))) Logic.eq_refl.
 rewrite value_mux value_literal !value_ref in V76606. cbn [L.type_of_fexpr] in T76606,V76606.
 rewrite T77839 in T76606,V76606. change (TE.vtyp 76618%num te=Fuint 4) in T76606.
 have Accepted:Store.acc 75994%num s=[::lsb (Store.acc 75993%num s)].
 { rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.accepted).
   by case:(Store.acc _ _)=>[|[] [|a tl]]. }
 rewrite V76606 Priority V77840 Accepted Active /code.
 by case:(lsb _);case:(raised m).
Qed.
End Current.
Section Views.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem delay m:Store.acc 78466%num x=vector m ->
 Store.acc 76933%num y=from_nat 64 (code x m).
Proof.
 move=> Bits. have B:=encoder (PCPortRegisters.PCPortRegisters.snap v) m Bits.
 have Y:=transfer w C1 u Logic.eq_refl. have Z:=transfer v C0 w Logic.eq_refl.
 cbn [reg data width lane_store] in Y,Z.
 rewrite /lane_store (EventPortSignals.EventPortSignals.cause (PCPortRegisters.PCPortRegisters.snap u)) Y Z B /code.
 case:(_ && _);last reflexivity. unfold cause. split_priority m.
Qed.
End Views.
Print Assumptions delay.
End EventReplayCauseInput.
