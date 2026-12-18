From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot EventPortCommitRegisters RFPortJointFlushLine
 RFPortJointWritePulse RFPortJointBits CSRPortPCXGate CSRPortPCFIFO CSRPortPCPulse CSRPortPCFlush.
Module CSRPortPCWGate.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCPulse.CSRPortPCPulse CSRPortPCXGate.CSRPortPCXGate.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Snapshot.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma cancelled:Store.acc 8920%num s=[::clear s].
Proof.
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93481 ltac:(by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93613 ltac:(do 6 right;by left))) Logic.eq_refl.
 have Same:Store.acc 8350%num s=Store.acc 8920%num s by rewrite X Y.
 have [_ [Eq Width]]:=RFJointBits.raw snap 8350%num 1072%num 1 1 RFJointFlushLine.m8350.
 have Good:size (Store.acc 8350%num s)= 1 by rewrite Eq.
 have A:=proj1 (RFJointFlushLine.both snap).
 rewrite (path_value snap _ _ _ _ flush) (fit_at_width _ _ Good) in A.
 by rewrite -Same -A (CSRPortPCXGate.CSRPortPCXGate.flushed snap).
Qed.
Lemma reset_bit :size (Store.acc 2%num s)= 1 -> Store.acc 8322%num s=[::cold s].
Proof.
 move=> Size. rewrite (path_value snap _ _ _ _ RFJointWritePulse.wbu)
  (path_value snap _ _ _ _ rst) !fit_idempotent (fit_at_width _ _ Size).
 exact (one _ Size).
Qed.
Lemma redirects :size (Store.acc 2%num s)= 1 -> cold s=false -> clear s=true -> fires s=true.
Proof.
 move=> Size Warm En. unfold fires. rewrite (reset_bit Size) Warm.
 case Stop:(is_zero (Store.acc 8321%num s));last reflexivity.
 have Clash:=RFJointFlushLine.off snap Stop.
 by rewrite (CSRPortPCXGate.CSRPortPCXGate.flushed snap) En in Clash.
Qed.
End Snapshot.
Theorem writeback {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 size (Store.acc 2%num (lane_store v))= 1 ->
 size (Store.acc 2%num (lane_store w))= 1 ->
 cold (lane_store w)=false ->
 fires (lane_store w)= (~~cold (lane_store v) && ~~clear (lane_store v) && launched (lane_store v)).
Proof.
 move=> Size Next Warm.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Snap1:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have V:=carry w ValidWB _ (view_root v).
 rewrite (next v ValidWB) /body /ref value_mux !value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr reg width data reset lane_store] in V.
 have [T Fire]:=valid_mux Snap.
 rewrite (cancelled Snap) in Fire.
 rewrite T Fire (path_value Snap _ _ _ _ rst) (fit_at_width _ _ Size) (one _ Size) in V.
 unfold lane_store in Next,Warm,Size |- *.
 unfold fires. rewrite (reset_bit Snap1 Next) Warm (path_value Snap1 _ _ _ _ wb_valid) V.
 unfold launched,cold.
 by case:(is_zero (Store.acc 2%num _));case:(clear _);case:(is_zero (Store.acc 8856%num _)).
Qed.
Print Assumptions redirects.
Print Assumptions writeback.
End CSRPortPCWGate.
