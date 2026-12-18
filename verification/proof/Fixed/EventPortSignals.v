From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 CheckerRoutes ReferenceEventValid.
Module EventPortSignals.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions := [::85534;85624;85625;85630;92051;93550;93050;26307;26308;26309;22556].
Definition all_nodes := [::lo_module_0_stmt_85534;lo_module_0_stmt_85624;lo_module_0_stmt_85625;lo_module_0_stmt_85630;
 lo_module_0_stmt_92051;lo_module_0_stmt_93550;lo_module_0_stmt_93050;lo_module_0_stmt_26307;
 lo_module_0_stmt_26308;lo_module_0_stmt_26309;lo_module_0_stmt_22556].
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma wb : chain S.table S.base regs 64 8917%num 8408%num [::23130].
Proof. vm_compute. reflexivity. Qed.
Lemma dut : chain S.table S.base regs 64 76035%num 8408%num [::23544].
Proof. vm_compute. reflexivity. Qed.
Lemma commit : chain S.table S.base regs 64 8320%num 7566%num [::94131].
Proof. vm_compute. reflexivity. Qed.
Lemma ref_inst : chain S.table S.base regs 32 11611%num 9604%num [::91018;92074;92392].
Proof. vm_compute. reflexivity. Qed.
Lemma dut_pc : chain S.table S.base regs 39 76034%num 7676%num [::23545;94051].
Proof. vm_compute. reflexivity. Qed.
Lemma widths : all (fun p=>check_wire S.table S.base p.1 p.2)
 [::(7566%num,64);(8917%num,64);(9604%num,32);(11611%num,32);(76617%num,4);(76622%num,1);(76034%num,39)].
Proof. vm_compute. reflexivity. Qed.
Lemma outside : ~~ KeyTrie.seen 9604%num regs.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma valid :
 Store.acc 13846%num s=[:: ~~ is_zero (Store.acc 11610%num s) && ~~is_zero (Store.acc 19315%num s)].
Proof.
 have [A Va]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85534 ltac:(by left))) Logic.eq_refl.
 have [B Vb]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85624 ltac:(right;by left))) Logic.eq_refl.
 have [D Vd]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85625 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [_ Ve]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85630 ltac:(do 3 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19156%num te = Fuint 1) in A. change (TE.vtyp 19155%num te = Fuint 1) in B.
 rewrite value_mux value_ref !value_literal in Va. rewrite value_literal in Vb.
 rewrite value_mux !value_ref in Vd. rewrite value_ref in Ve.
 cbn [L.type_of_fexpr] in D,Vd,Ve. rewrite A B in D,Vd.
 rewrite (ReferenceEventValid.ReferenceEventValid.valid_from_commit snap) Ve D Vd Va Vb.
 by case:(is_zero (Store.acc 11610%num s));case:(is_zero (Store.acc 19315%num s)).
Qed.
Lemma wb_value : is_zero (Store.acc 8856%num s)=false ->
 Store.acc 7565%num s=C.fit (Fuint 64) (Store.acc 8408%num s).
Proof.
 move=> Active. have /andP[A /andP[B _]]:=widths.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93550 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite V (wire snap _ _ A) (wire snap _ _ B) Active (path_value snap _ _ _ _ wb).
 by rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 ?fit_idempotent.
Qed.
Lemma instruction : is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc 75730%num s)=false ->
 Store.acc 19145%num s=C.fit (Fuint 32) (extract 31 0 (Store.acc 8989%num s)).
Proof.
 move=> Valid Status. have /andP[_ /andP[_ /andP[A /andP[B _]]]]:=widths.
 have [word [Eval Save]] := S.connections snap _ _
  (connection_pending _ _ (member lo_module_0_stmt_93050 ltac:(do 6 right;by left)) outside).
 change (Some (extract 31 0 (Store.acc 8989%num s))=Some word) in Eval.
 have [U X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26307 ltac:(do 7 right;by left))) Logic.eq_refl.
 have [V Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26308 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26309 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in X. rewrite value_mux !value_ref in Y. rewrite value_ref in Z.
 cbn [L.type_of_fexpr] in U,V,X,Y,Z. rewrite (wire snap _ _ B) in U,X. change (TE.vtyp 75729%num te=Fuint 32) in U.
 rewrite U in V,Y. change (TE.vtyp 75728%num te=Fuint 32) in V.
 rewrite Z V Y Valid X Status (path_value snap _ _ _ _ ref_inst) Save (wire snap _ _ A) -(Some_inj Eval).
 cbn -[C.fit zext extract]. by rewrite ?zext0 ?fit_idempotent.
Qed.
Lemma unary_ref op source store gamma :
 firrtl.LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op(@Eref VarOrder.T source))store gamma=
 LoFirrtl.eunop_op op(TE.vtyp source gamma)(Store.acc source store).
Proof. reflexivity. Qed.
Lemma cause : Store.acc 76933%num s = C.fit (Fuint 64) (L.eunop_op (Upad 64) (Fuint 4) (Store.acc 76617%num s)).
Proof.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[T _]]]]]:=widths.
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_22556 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite unary_ref in X. cbn [L.type_of_fexpr] in X. by rewrite X (wire snap _ _ T).
Qed.
End Runtime.
End EventPortSignals.
