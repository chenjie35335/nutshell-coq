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
From NutUpdated Require Import CSRPortCandidate CSRPortLaunch CSRPortResetFacts.
Module CSRPortForward.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit.
Definition rstpositions b := match b with ValidWB=>[::102316] | ValidCommit=>[::94111;102316] end.
Lemma reset_path b : chain S.table S.base CheckerWiring.regs 1 (reset b) 2%num (rstpositions b).
Proof. destruct b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma commit {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 Store.acc 8990%num s = [::true] -> Store.acc 11610%num s = [::true].
Proof.
 move=> s Yes.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_91698 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [L.type_of_fexpr] in V.
 unfold s in Yes |- *.
 by rewrite (path_value snap _ _ _ _ ref_valid) V
   (path_value snap _ _ _ _ PCPortCursor.PCPortCursor.enable)
   (wire snap _ _ PCPortCursor.PCPortCursor.enable_wire) Yes.
Qed.
Lemma sent {choices phase prev sample states} (v:edge_view choices phase prev sample states)
 b {p j st} (w:edge_view choices p states j st) :
 CSRPortData.CSRPortData.active (lane_store v) 76030%num = false ->
 TE.vtyp (data b) (view_types v) = Fuint 1 ->
 Store.acc (data b) (lane_store v) = [::true] ->
 Store.acc (reg b) (lane_store w) = [::true].
Proof.
 move=> Clear T D.
 rewrite (carry w b _ (view_root v)) (next v b).
 rewrite /body /ref value_mux !value_ref value_literal.
 cbn [L.type_of_fexpr]. rewrite T D.
 have snap:=PCPortRegisters.PCPortRegisters.snap v.
 unfold CSRPortData.CSRPortData.active,lane_store in Clear.
 rewrite (path_value snap _ _ _ _ EventPortHistory.EventPortHistory.master) in Clear.
 unfold lane_store. by rewrite (path_value snap _ _ _ _ (reset_path b)) Clear.
Qed.
Theorem forward {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 CSRPortData.CSRPortData.active (lane_store v) 76030%num = false ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 C.lookup 2%num i1 = Some [::false] ->
 is_zero (CSRPortCandidate.CSRPortCandidate.candidate (lane_store v)) = false ->
 CSRPortData.CSRPortData.active (lane_store u) 11610%num = true.
Proof.
 move=> Clear Mid Low Hit.
 have [state [Root [Reset _]]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Mid Low.
 rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst state.
 have snap:=PCPortRegisters.PCPortRegisters.snap v.
 have WB:=sent v ValidWB w Clear (proj1 (valid_mux snap)) (CSRPortLaunch.CSRPortLaunch.valid snap Hit).
 have W:=PCPortRegisters.PCPortRegisters.snap w.
 have En:Store.acc 8321%num (lane_store w) = [::true].
 { cbn [reg lane_store] in WB. unfold lane_store. by rewrite (path_value W _ _ _ _ wb_valid) WB. }
 have /andP[_ /andP[A _]]:=bits1.
 have Last:=sent w ValidCommit u Reset (wire W _ _ A) En.
 have Y:=commit (PCPortRegisters.PCPortRegisters.snap u) Last.
 by rewrite /CSRPortData.CSRPortData.active /lane_store Y.
Qed.
Print Assumptions forward.
End CSRPortForward.
