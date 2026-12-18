From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
Module RFJointWritePulse.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters.
Lemma wb : chain S.table S.base regs 1 8429%num 9613%num [::94038;93038].
Proof. vm_compute;reflexivity. Qed.
Lemma isu : chain S.table S.base regs 1 8544%num 1297%num [::93924].
Proof. vm_compute;reflexivity. Qed.
Lemma wbu : chain S.table S.base regs 1 8322%num 1297%num [::94129].
Proof. vm_compute;reflexivity. Qed.
Lemma types : check_wire S.table S.base 8275%num 1 /\ check_wire S.table S.base 8321%num 1.
Proof. split;vm_compute;reflexivity. Qed.
Lemma member : List.In lo_module_0_stmt_92701 lo_module_0_stmts.
Proof.
 have I : select [::92701]=[::lo_module_0_stmt_92701] by vm_compute;reflexivity.
 have H : List.In lo_module_0_stmt_92701 (select [::92701]) by rewrite I;left.
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::92701]);last exact H.
 move=> i [<-|Bad];last contradiction. vm_compute;reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma valid {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 is_zero (Store.acc 8429%num s)=false -> Store.acc 8321%num s=[::true].
Proof.
 cbn zeta. have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ member) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in Val.
 cbn [L.type_of_fexpr] in Val.
 rewrite (wire snap _ _ (proj1 types)) (wire snap _ _ (proj2 types)) in Val.
 rewrite (path_value snap _ _ _ _ wb) Val. move=> W.
 apply EventPortCommit.EventPortCommit.bit_true.
 - by rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) fit_uint_low size_low.
 - have X:=EventPortCommit.EventPortCommit.unfit _ _ (EventPortCommit.EventPortCommit.unfit _ _ W).
   case E:(is_zero (Store.acc 8321%num (C.current_values state)));last done.
   by rewrite (zero_band_uint_right _ _ _ _ E) in X.
Qed.
Theorem next_commit {choices phase previous inputs states} (v:edge_view choices phase previous inputs states)
 {p j st} (u:edge_view choices p states j st) :
 is_zero (Store.acc 8544%num (lane_store v))=true ->
 is_zero (Store.acc 8429%num (lane_store v))=false ->
 is_zero (Store.acc 11610%num (lane_store u))=false.
Proof.
 move=> Run W.
 have S1:=PCPortRegisters.PCPortRegisters.snap v.
 have S2:=PCPortRegisters.PCPortRegisters.snap u.
 have Hit:=valid S1 W.
 have Rst:is_zero (Store.acc 8322%num (lane_store v))=true.
 { unfold lane_store in Run |- *. by rewrite (path_value S1 _ _ _ _ wbu) -(path_value S1 _ _ _ _ isu). }
 have Commit:=carry u ValidCommit _ (view_root v).
 rewrite (next v ValidCommit) /body /ref value_mux !value_ref value_literal in Commit.
 cbn [L.type_of_fexpr reg reset data lane_store] in Commit.
 unfold lane_store in Rst. rewrite Rst (wire S1 _ _ (proj2 types)) Hit in Commit.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes S2 _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [L.type_of_fexpr] in V.
 unfold lane_store. by rewrite (path_value S2 _ _ _ _ EventPortCommit.EventPortCommit.ref_valid) V
   (wire S2 _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire)
   (path_value S2 _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.enable) Commit.
Qed.
Print Assumptions next_commit.
End RFJointWritePulse.
