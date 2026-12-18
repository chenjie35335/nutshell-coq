From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot CheckerRows InterruptReport InterruptHistory.

Import InterruptReport.InterruptReport.
Import InterruptHistory.InterruptHistory.
Import CheckerRows.CheckerRows.

Lemma interrupt_width : check_wire S.table S.base (76608%num) 4.
Proof. vm_compute. reflexivity. Qed.
Lemma interrupt_row : List.In event_intrNO rows.
Proof. do 3 right. by left. Qed.

Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma statement_member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 move=> Member. have H := pending _ Member. unfold nut_pending,C.pending in H.
 apply List.filter_In in H. exact (proj1 H).
Qed.

Local Opaque C.pending.
Section Observation.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).

Lemma interrupt_operands : second s -> Store.acc (9668%num) s = Store.acc (10457%num) s.
Proof.
 move=> Held.
 have /andP [_ /andP [Left Right]] := N.all_list_member _ _ _ _ checked interrupt_row.
 have TL : TE.vtyp (9668%num) te = Fuint 64 := wire snap _ _ Left.
 have TR : TE.vtyp (10457%num) te = Fuint 64 := wire snap _ _ Right.
 have TD := wire snap _ _ interrupt_width.
 have Pad := S.nodes snap (76922%num) (@Eprim_unop VarOrder.T (Upad 64)
   (@Eref VarOrder.T (76608%num))) (statement_member _ ltac:(right; by left)).
 have [_ V] := Z.node _ _ _ _ _ _ _ Pad Logic.eq_refl.
 have H0 : is_zero (Store.acc (76922%num) s) = true.
 { rewrite V. apply W.zero_fit. unfold C.value. simpl. unfold second in Held.
   rewrite TD Held. reflexivity. }
 have H1 := wire_zero _ _ _ _ (76351%num) (76922%num)
   (S.connections snap _ _ (pending _ ltac:(do 2 right; by left))) H0.
 have H2 := wire_zero _ _ _ _ (8615%num) (76351%num)
   (S.connections snap _ _ (pending _ ltac:(do 3 right; by left))) H1.
 have H3 := node_zero _ _ _ _ (8179%num) (8615%num)
   (S.nodes snap _ _ (statement_member _ ltac:(do 4 right; by left))) H2.
 have H4 := wire_zero _ _ _ _ (8180%num) (8179%num)
   (S.connections snap _ _ (pending _ ltac:(do 5 right; by left))) H3.
 have H5 := node_zero _ _ _ _ (9061%num) (8180%num)
   (S.nodes snap _ _ (statement_member _ ltac:(do 6 right; by left))) H4.
 have H6 := wire_zero _ _ _ _ (9062%num) (9061%num)
   (S.connections snap _ _ (pending _ ltac:(do 7 right; by left))) H5.
 have DUT := out_zero _ _ _ _ (9668%num) (9062%num)
   (S.connections snap _ _ (pending _ ltac:(do 8 right; by left))) TL H6.
 have Const := S.nodes snap (13845%num) (@Econst VarOrder.T (Fuint 64) (zeros 64))
   (statement_member _ ltac:(do 9 right; by left)).
 have [_ VC] := Z.node _ _ _ _ _ _ _ Const Logic.eq_refl.
 have H7 : is_zero (Store.acc (13845%num) s) = true by rewrite VC.
 have H8 := wire_zero _ _ _ _ (12959%num) (13845%num)
   (S.connections snap _ _ (pending _ ltac:(do 10 right; by left))) H7.
 have Ref := out_zero _ _ _ _ (10457%num) (12959%num)
   (S.connections snap _ _ (pending _ ltac:(do 11 right; by left))) TR H8.
 by rewrite DUT Ref.
Qed.
End Observation.

Theorem interrupt_number_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result ->
 no_report_at_source choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_78_9 choices (R.observation_phase inputs)
    (C.final_state result).
Proof.
 move=> Run Scope.
 have [state [Root Held]] := observed_second choices inputs result Run Scope.
 have [actual [te Snapshot]] := S.observed choices inputs result Run.
 rewrite (S.root Snapshot) in Root. have Same := Some_inj Root. subst actual.
 apply (from_operands Snapshot event_intrNO interrupt_row). move=> _.
 exact (interrupt_operands Snapshot Held).
Qed.
Print Assumptions interrupt_number_at_observation.
