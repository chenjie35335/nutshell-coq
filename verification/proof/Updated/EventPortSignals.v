From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoExpressionFacts ParameterizedRFTransitionCone.
From NutUpdated Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 CheckerRoutes ReferenceEventValid MemoryDataRequest.
Module EventPortSignals.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions := [::85516;85606;85607;85612;92033;93532;93032;26301;26302;26303;22550].
Definition all_nodes := [::lo_module_0_stmt_85516;lo_module_0_stmt_85606;lo_module_0_stmt_85607;lo_module_0_stmt_85612;
 lo_module_0_stmt_92033;lo_module_0_stmt_93532;lo_module_0_stmt_93032;lo_module_0_stmt_26301;
 lo_module_0_stmt_26302;lo_module_0_stmt_26303;lo_module_0_stmt_22550].
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma wb : chain S.table S.base regs 64 8917%num 8408%num [::23124].
Proof. vm_compute. reflexivity. Qed.
Lemma dut : chain S.table S.base regs 64 76023%num 8408%num [::23538].
Proof. vm_compute. reflexivity. Qed.
Lemma commit : chain S.table S.base regs 64 8320%num 7566%num [::94113].
Proof. vm_compute. reflexivity. Qed.
Lemma ref_inst : chain S.table S.base regs 32 11611%num 9604%num [::91000;92056;92374].
Proof. vm_compute. reflexivity. Qed.
Lemma dut_pc : chain S.table S.base regs 39 76022%num 7676%num [::23539;94033].
Proof. vm_compute. reflexivity. Qed.
Lemma widths : all (fun p=>check_wire S.table S.base p.1 p.2)
 [::(7566%num,64);(8917%num,64);(9604%num,32);(11611%num,32);(76605%num,4);(76610%num,1);(76022%num,39)].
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
 have [A Va]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85516 ltac:(by left))) Logic.eq_refl.
 have [B Vb]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85606 ltac:(right;by left))) Logic.eq_refl.
 have [D Vd]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85607 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [_ Ve]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85612 ltac:(do 3 right;by left))) Logic.eq_refl.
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
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_93532 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite V (wire snap _ _ A) (wire snap _ _ B) Active (path_value snap _ _ _ _ wb).
 by rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 ?fit_idempotent.
Qed.
Lemma instruction : is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc 75718%num s)=false ->
 Store.acc 19145%num s=C.fit (Fuint 32) (extract 31 0 (Store.acc 8989%num s)).
Proof.
 move=> Valid Status. have /andP[_ /andP[_ /andP[A /andP[B _]]]]:=widths.
 have [word [Eval Save]] := S.connections snap _ _
  (connection_pending _ _ (member lo_module_0_stmt_93032 ltac:(do 6 right;by left)) outside).
 change (Some (extract 31 0 (Store.acc 8989%num s))=Some word) in Eval.
 have [U X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26301 ltac:(do 7 right;by left))) Logic.eq_refl.
 have [V Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26302 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26303 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in X. rewrite value_mux !value_ref in Y. rewrite value_ref in Z.
 cbn [L.type_of_fexpr] in U,V,X,Y,Z. rewrite (wire snap _ _ B) in U,X. change (TE.vtyp 75717%num te=Fuint 32) in U.
 rewrite U in V,Y. change (TE.vtyp 75716%num te=Fuint 32) in V.
 rewrite Z V Y Valid X Status (path_value snap _ _ _ _ ref_inst) Save (wire snap _ _ A) -(Some_inj Eval).
 cbn -[C.fit zext extract]. by rewrite ?zext0 ?fit_idempotent.
Qed.
Lemma cause : Store.acc 76921%num s = C.fit (Fuint 64) (L.eunop_op (Upad 64) (Fuint 4) (Store.acc 76605%num s)).
Proof.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[T _]]]]]:=widths.
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_22550 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in X. cbn [L.type_of_fexpr] in X. by rewrite X (wire snap _ _ T).
Qed.
End Runtime.
End EventPortSignals.
