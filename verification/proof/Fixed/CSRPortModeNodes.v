From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData CSRPortModeTypes.
Module CSRPortModeNodes.
Module M:=CSRPortModeTypes.CSRPortModeTypes.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData.
Definition loc:= [::26155;88806;89427;89428;89158;21410;21100;21141;21142;21143;20977;21086;21087;21088;21214;21338;21490;85366;85402;85363;85438;85441;85447;85486;85444;85525;85528;85531;59507;59749;59750;54208;54266;54267;54268;59482;59489;59751;59758;85535;85619;85627;21091;26245;37100;20966;59496].
Definition ops:= [::lo_module_0_stmt_26155;lo_module_0_stmt_88806;lo_module_0_stmt_89427;lo_module_0_stmt_89428;lo_module_0_stmt_89158;lo_module_0_stmt_21410;lo_module_0_stmt_21100;lo_module_0_stmt_21141;lo_module_0_stmt_21142;lo_module_0_stmt_21143;lo_module_0_stmt_20977;lo_module_0_stmt_21086;lo_module_0_stmt_21087;lo_module_0_stmt_21088;lo_module_0_stmt_21214;lo_module_0_stmt_21338;lo_module_0_stmt_21490;lo_module_0_stmt_85366;lo_module_0_stmt_85402;lo_module_0_stmt_85363;lo_module_0_stmt_85438;lo_module_0_stmt_85441;lo_module_0_stmt_85447;lo_module_0_stmt_85486;lo_module_0_stmt_85444;lo_module_0_stmt_85525;lo_module_0_stmt_85528;lo_module_0_stmt_85531;lo_module_0_stmt_59507;lo_module_0_stmt_59749;lo_module_0_stmt_59750;lo_module_0_stmt_54208;lo_module_0_stmt_54266;lo_module_0_stmt_54267;lo_module_0_stmt_54268;lo_module_0_stmt_59482;lo_module_0_stmt_59489;lo_module_0_stmt_59751;lo_module_0_stmt_59758;lo_module_0_stmt_85535;lo_module_0_stmt_85619;lo_module_0_stmt_85627;lo_module_0_stmt_21091;lo_module_0_stmt_26245;lo_module_0_stmt_37100;lo_module_0_stmt_20966;lo_module_0_stmt_59496].
Lemma wire11536 : chain S.table S.base regs 2 11536%num 11535%num [::91060].
Proof. vm_compute;reflexivity. Qed.
Lemma wire12591 : chain S.table S.base regs 2 12591%num 13771%num [::88560].
Proof. vm_compute;reflexivity. Qed.
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma n19164 : Store.acc 19164%num s=C.fit (Fuint 2) (Store.acc 11536%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26155 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t11536 snap) in V.
 exact V.
Qed.
Lemma n13501 : Store.acc 13501%num s=C.fit (Fuint 2) [::true;true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_88806 ltac:(do 1 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n13500 : Store.acc 13500%num s=C.fit (Fuint 2) (Store.acc 13501%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_89427 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t13501 snap) in V.
 exact V.
Qed.
Lemma n12085 : Store.acc 12085%num s=C.fit (Fuint 2) (Store.acc 13500%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_89428 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t13500 snap) in V.
 exact V.
Qed.
Lemma n12084 : Store.acc 12084%num s=C.fit (Fuint 2) (if active s 10430%num then (Store.acc 10395%num s) else (Store.acc 12591%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_89158 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t10395 snap) (M.t12591 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n77905 : Store.acc 77905%num s=C.fit (Fuint 2) (if active s 77999%num then ([::true;false]) else ([::true;true])).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21410 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n78229 : Store.acc 78229%num s=C.fit (Fuint 1) (extract 8 8 (Store.acc 78231%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21100 ltac:(do 6 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n78228 : Store.acc 78228%num s=C.fit (Fuint 1) (Store.acc 78229%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21141 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78229 snap) in V.
 exact V.
Qed.
Lemma n78227 : Store.acc 78227%num s=C.fit (Fuint 1) (Store.acc 78228%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21142 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78228 snap) in V.
 exact V.
Qed.
Lemma n78135 : Store.acc 78135%num s=C.fit (Fuint 2) ((Store.acc 78227%num s) ++ [::false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21143 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78227 snap) in V.
 exact V.
Qed.
Lemma n78238 : Store.acc 78238%num s=C.fit (Fuint 2) (extract 12 11 (Store.acc 78331%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20977 ltac:(do 10 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n78237 : Store.acc 78237%num s=C.fit (Fuint 2) (Store.acc 78238%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21086 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78238 snap) in V.
 exact V.
Qed.
Lemma n78236 : Store.acc 78236%num s=C.fit (Fuint 2) (Store.acc 78237%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21087 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78237 snap) in V.
 exact V.
Qed.
Lemma n78134 : Store.acc 78134%num s=C.fit (Fuint 2) (if active s 78233%num then (Store.acc 78236%num s) else (Store.acc 76658%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21088 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78236 snap) (M.t76658 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n78034 : Store.acc 78034%num s=C.fit (Fuint 2) (if active s 78131%num then (Store.acc 78135%num s) else (Store.acc 78134%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21214 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78135 snap) (M.t78134 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n77904 : Store.acc 77904%num s=C.fit (Fuint 2) (if active s 78033%num then ([::false;false]) else (Store.acc 78034%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21338 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78034 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n76657 : Store.acc 76657%num s=C.fit (Fuint 2) (if active s 77895%num then (Store.acc 77905%num s) else (Store.acc 77904%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21490 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t77905 snap) (M.t77904 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19453 : Store.acc 19453%num s=C.fit (Fuint 1) [::true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85366 ltac:(do 17 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n19458 : Store.acc 19458%num s=C.fit (Fuint 1) [::true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85402 ltac:(do 18 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n19457 : Store.acc 19457%num s=C.fit (Fuint 1) [::true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85363 ltac:(do 19 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n19452 : Store.acc 19452%num s=C.fit (Fuint 1) (if active s 19455%num then (Store.acc 19458%num s) else (Store.acc 19457%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85438 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19458 snap) (M.t19457 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19325 : Store.acc 19325%num s=C.fit (Fuint 1) (if active s 19449%num then (Store.acc 19453%num s) else (Store.acc 19452%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85441 ltac:(do 21 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19453 snap) (M.t19452 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19332 : Store.acc 19332%num s=C.fit (Fuint 2) [::true;true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85447 ltac:(do 22 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n19338 : Store.acc 19338%num s=C.fit (Fuint 2) [::true;true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85486 ltac:(do 23 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n19337 : Store.acc 19337%num s=C.fit (Fuint 2) [::true;true].
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85444 ltac:(do 24 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n19331 : Store.acc 19331%num s=C.fit (Fuint 2) (if active s 19334%num then (Store.acc 19338%num s) else (Store.acc 19337%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85525 ltac:(do 25 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19338 snap) (M.t19337 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19324 : Store.acc 19324%num s=C.fit (Fuint 2) (if active s 19328%num then (Store.acc 19332%num s) else (Store.acc 19331%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85528 ltac:(do 26 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19332 snap) (M.t19331 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19317 : Store.acc 19317%num s=C.fit (Fuint 2) (if active s 19320%num then zext 1 (Store.acc 19325%num s) else (Store.acc 19324%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85531 ltac:(do 27 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19325 snap) (M.t19324 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n45133 : Store.acc 45133%num s=C.fit (Fuint 2) (extract 12 11 (Store.acc 45339%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59507 ltac:(do 28 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n45132 : Store.acc 45132%num s=C.fit (Fuint 2) (Store.acc 45133%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59749 ltac:(do 29 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t45133 snap) in V.
 exact V.
Qed.
Lemma n45131 : Store.acc 45131%num s=C.fit (Fuint 2) (Store.acc 45132%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59750 ltac:(do 30 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t45132 snap) in V.
 exact V.
Qed.
Lemma n50422 : Store.acc 50422%num s=C.fit (Fuint 1) (extract 8 8 (Store.acc 50424%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54208 ltac:(do 31 right;by left))) Logic.eq_refl.
 exact V.
Qed.
Lemma n50421 : Store.acc 50421%num s=C.fit (Fuint 1) (Store.acc 50422%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54266 ltac:(do 32 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t50422 snap) in V.
 exact V.
Qed.
Lemma n50420 : Store.acc 50420%num s=C.fit (Fuint 1) (Store.acc 50421%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54267 ltac:(do 33 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t50421 snap) in V.
 exact V.
Qed.
Lemma n45357 : Store.acc 45357%num s=C.fit (Fuint 2) ((Store.acc 50420%num s) ++ [::false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_54268 ltac:(do 34 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t50420 snap) in V.
 exact V.
Qed.
Lemma n45349 : Store.acc 45349%num s=C.fit (Fuint 2) (if active s 45354%num then (Store.acc 19164%num s) else (Store.acc 45357%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59482 ltac:(do 35 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19164 snap) (M.t45357 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n45122 : Store.acc 45122%num s=C.fit (Fuint 2) (if active s 45344%num then (Store.acc 45349%num s) else (Store.acc 19164%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59489 ltac:(do 36 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t45349 snap) (M.t19164 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n45123 : Store.acc 45123%num s=C.fit (Fuint 2) (if active s 45128%num then (Store.acc 45131%num s) else (Store.acc 45122%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59751 ltac:(do 37 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t45131 snap) (M.t45122 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19316 : Store.acc 19316%num s=C.fit (Fuint 2) (if active s 45115%num then (Store.acc 45123%num s) else (Store.acc 45122%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59758 ltac:(do 38 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t45123 snap) (M.t45122 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19165 : Store.acc 19165%num s=C.fit (Fuint 2) (if active s 19315%num then (Store.acc 19317%num s) else (Store.acc 19316%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85535 ltac:(do 39 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19317 snap) (M.t19316 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n19154 : Store.acc 19154%num s=C.fit (Fuint 2) (if active s 11610%num then (Store.acc 19165%num s) else (Store.acc 19164%num s)).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85619 ltac:(do 40 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t19165 snap) (M.t19164 snap) in V.
 rewrite ?value_literal ?zext0 in V.
 exact V.
Qed.
Lemma n13771 : Store.acc 13771%num s=C.fit (Fuint 2) (Store.acc 19154%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_85627 ltac:(do 41 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t19154 snap) in V.
 exact V.
Qed.
Lemma n78231 : Store.acc 78231%num s=C.fit (Fuint 64) (Store.acc 76599%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21091 ltac:(do 42 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76599 snap) in V.
 exact V.
Qed.
Lemma n21061 : Store.acc 21061%num s=C.fit (Fuint 64) (Store.acc 11524%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26245 ltac:(do 43 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t11524 snap) in V.
 exact V.
Qed.
Lemma n50424 : Store.acc 50424%num s=C.fit (Fuint 64) (Store.acc 21061%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37100 ltac:(do 44 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t21061 snap) in V.
 exact V.
Qed.
Lemma n78331 : Store.acc 78331%num s=C.fit (Fuint 64) (Store.acc 76599%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20966 ltac:(do 45 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76599 snap) in V.
 exact V.
Qed.
Lemma n45339 : Store.acc 45339%num s=C.fit (Fuint 64) (Store.acc 21061%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_59496 ltac:(do 46 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t21061 snap) in V.
 exact V.
Qed.
End Snap.
Print Assumptions n19154.
Print Assumptions n76657.
End CSRPortModeNodes.
