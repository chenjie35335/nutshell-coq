From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortResetFacts CSRPortWrites.
Module CSRPortCommitReady.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit
 CSRPortResetFacts.CSRPortResetFacts CSRPortWrites.CSRPortWrites CSRPortData.CSRPortData.
Lemma reset_line : chain S.table S.base CheckerWiring.regs 1 76030%num 2%num [::23532;94030;102316].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma transfer :
 active y 11610%num = true ->
 Store.acc 8409%num x = [::true] /\ Store.acc 8351%num x = [::false].
Proof.
 move=> Active. have /andP[_ /andP[A _]]:=bits1.
 have En:=from_reference (PCPortRegisters.PCPortRegisters.snap u) (negbTE Active).
 have M:=live w ValidCommit u (CheckerRows.CheckerRows.wire (PCPortRegisters.PCPortRegisters.snap w) _ _ A) En.
 cbn [data lane_store] in M.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ wb_valid) in M.
 have snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [T V]:=valid_mux snap.
 have D:=live v ValidWB w T (unfit _ _ (unfit _ _ M)).
 cbn [data lane_store] in D. rewrite V in D.
 have [Clear Fire]:=decompose _ _ D.
 split;first exact (from_capture snap Fire).
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93463 ltac:(by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93595 ltac:(do 6 right;by left))) Logic.eq_refl.
 have Same:Store.acc 8350%num x=Store.acc 8920%num x by unfold lane_store; rewrite X Y.
 rewrite /lane_store (path_value snap _ _ _ _ flush). unfold lane_store in Same. rewrite Same.
 apply bit_false;first by rewrite fit_uint_low size_low.
 exact (zero_fit _ _ Clear).
Qed.
Lemma ready :
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 C.lookup 2%num i0 = Some [::false] -> active y 11610%num = true ->
 Store.acc 8409%num x = [::true] /\ Store.acc 8351%num x = [::false] /\
 Store.acc 76030%num x = [::false].
Proof.
 move=> Eval Low En. have [Valid Flush]:=transfer En.
 have [st [Root [Reset _]]] := sample_reset _ _ _ _ _ _ _ Eval Low.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst st.
 split;first exact Valid. split;first exact Flush.
 apply bit_false.
 - rewrite /lane_store (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ reset_line).
   by rewrite fit_uint_low size_low.
 - exact (negbFE Reset).
Qed.
End Triple.
Print Assumptions ready.
End CSRPortCommitReady.
