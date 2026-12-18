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
Module EventPortCommit.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters.
Definition positions := [::93481;93483;93484;93485;93486;93487;93613;91716;23078;23030;23031].
Definition all_nodes := [::lo_module_0_stmt_93481;lo_module_0_stmt_93483;lo_module_0_stmt_93484;
 lo_module_0_stmt_93485;lo_module_0_stmt_93486;lo_module_0_stmt_93487;
 lo_module_0_stmt_93613;lo_module_0_stmt_91716;lo_module_0_stmt_23078;
 lo_module_0_stmt_23030;lo_module_0_stmt_23031].
Lemma locations : select positions=all_nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma ref_valid : chain S.table S.base regs 1 11610%num 9959%num [::91019;92075].
Proof. vm_compute;reflexivity. Qed.
Lemma wb_valid : chain S.table S.base regs 1 8321%num 7568%num [::94130].
Proof. vm_compute;reflexivity. Qed.
Lemma ex_valid : chain S.table S.base regs 1 8918%num 76400%num [::23129].
Proof. vm_compute;reflexivity. Qed.
Lemma entry : chain S.table S.base regs 1 8409%num 7680%num [::94049].
Proof. vm_compute;reflexivity. Qed.
Lemma flush : chain S.table S.base regs 1 8351%num 8350%num [::94106].
Proof. vm_compute;reflexivity. Qed.
Lemma accepted : chain S.table S.base regs 1 75994%num 75993%num [::23583].
Proof. vm_compute;reflexivity. Qed.
Lemma bits1 : all (fun id=>check_wire S.table S.base id 1)
 [::7568%num;8321%num;8351%num;8409%num;75994%num].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma unfit t x : is_zero (C.fit t x)=false -> is_zero x=false.
Proof.
 move=> H. case E:(is_zero x); last done. by rewrite (zero_fit _ _ E) in H.
Qed.
Lemma first_active t u x y : is_zero (L.ebinop_op Band t u x y)=false -> is_zero x=false.
Proof.
 move=> H. case E:(is_zero x); last done. by rewrite (zero_band_left t u _ y E) in H.
Qed.
Lemma bit_true x : size x = 1 -> is_zero x=false -> x=[::true].
Proof. destruct x as [|b [|a tl]];try done. by destruct b. Qed.
Lemma bit_false x : size x = 1 -> is_zero x=true -> x=[::false].
Proof. destruct x as [|b [|a tl]];try done. by destruct b. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
(* WB valid does not retain stale instructions. 8921's true selector
   clears the previous validity even when the data registers hold. *)
Lemma valid_mux : TE.vtyp 7567%num te=Fuint 1 /\
 Store.acc 7567%num s=[::is_zero (Store.acc 8920%num s) && ~~is_zero (Store.acc 8856%num s)].
Proof.
 have /andP[X _]:=bits1.
 have [A a]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93483 ltac:(right;by left))) Logic.eq_refl.
 have [_ b]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93484 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [D d]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93485 ltac:(do 3 right;by left))) Logic.eq_refl.
 have [E e]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93486 ltac:(do 4 right;by left))) Logic.eq_refl.
 have [_ g]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93487 ltac:(do 5 right;by left))) Logic.eq_refl.
 have Same:Store.acc 8922%num s=Store.acc 8856%num s by rewrite b g.
 rewrite value_mux !value_literal value_ref in a.
 rewrite value_mux value_literal !value_ref in d. rewrite value_mux value_literal !value_ref in e.
 cbn [L.type_of_fexpr] in A,a,D,d,E,e.
 rewrite (wire snap _ _ X) in A,a. rewrite A in D,d. rewrite D in E,e.
 split;first exact E. rewrite e d a Same.
 by case:(is_zero (Store.acc 8920%num s));case:(is_zero (Store.acc 8856%num s)).
Qed.
Lemma from_reference : is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc 8990%num s)=false.
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_91716 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V.
 rewrite (path_value snap _ _ _ _ ref_valid) V (path_value snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.enable).
 move=> H. exact (unfit _ _ (first_active _ _ _ _ (unfit _ _ (unfit _ _ H)))).
Qed.
Lemma from_capture : is_zero (Store.acc 8856%num s)=false -> Store.acc 8409%num s=[::true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93487 ltac:(do 5 right;by left))) Logic.eq_refl.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23078 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 rewrite LoExpressionFacts.value_binary !value_ref in W.
 rewrite V (path_value snap _ _ _ _ ex_valid) W. move=> H. apply bit_true.
 - by rewrite (path_value snap _ _ _ _ entry) fit_uint_low size_low.
 - exact (first_active _ _ _ _ (unfit _ _ (unfit _ _ (first_active _ _ _ _ (unfit _ _ H))))).
Qed.
Lemma csr_valid : is_zero (Store.acc 8920%num s)=true -> is_zero (Store.acc 8856%num s)=false ->
 Store.acc 75994%num s=[::true].
Proof.
 move=> Clear Fire. have /andP[_ /andP[_ /andP[A /andP[B _]]]]:=bits1.
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93481 ltac:(by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93613 ltac:(do 6 right;by left))) Logic.eq_refl.
 have Same:Store.acc 8350%num s=Store.acc 8920%num s by rewrite X Y.
 have Flushed : Store.acc 8351%num s=[::false].
 { rewrite (path_value snap _ _ _ _ flush) Same. apply bit_false;first by rewrite fit_uint_low size_low.
   exact (zero_fit _ _ Clear). }
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23030 ltac:(do 9 right;by left))) Logic.eq_refl.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23031 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 rewrite LoExpressionFacts.value_binary !value_ref in W. cbn [L.type_of_fexpr] in T,V,W.
 by rewrite (path_value snap _ _ _ _ accepted) W T V (wire snap _ _ A) (wire snap _ _ B) Flushed (from_capture Fire).
Qed.
End Runtime.
Lemma decompose a b : is_zero (C.fit (Fuint 1) [::a && ~~b])=false ->
 a=true /\ b=false.
Proof. destruct a,b;try discriminate. by split. Qed.
Theorem commit_capture {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc 11610%num (lane_store u))=false ->
 is_zero (Store.acc 8856%num (lane_store v))=false /\ Store.acc 75994%num (lane_store v)=[::true].
Proof.
 move=> Active. have /andP[_ /andP[A _]]:=bits1.
 have En:=from_reference (PCPortRegisters.PCPortRegisters.snap u) Active.
 have M:=live w ValidCommit u (wire (PCPortRegisters.PCPortRegisters.snap w) _ _ A) En.
 cbn [data lane_store] in M.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ wb_valid) in M.
 have [T V]:=valid_mux (PCPortRegisters.PCPortRegisters.snap v).
 have D:=live v ValidWB w T (unfit _ _ (unfit _ _ M)).
 cbn [data lane_store] in D. rewrite V in D.
 have G:=csr_valid (PCPortRegisters.PCPortRegisters.snap v).
 have [Clear Fire]:=decompose _ _ D.
 exact (conj Fire (G Clear Fire)).
Qed.
Print Assumptions commit_capture.
End EventPortCommit.
