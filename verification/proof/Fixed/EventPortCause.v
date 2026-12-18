From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring EventPortPriority
 CSRTypePath CSRPortCauseTypes.
Module EventPortCause.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortPriority.EventPortPriority.
(* Reference exceptionVec flags in hardware priority order. *)
Definition flags f s :=
 is_zero (Store.acc 65822%num s)= ~~nth false (vector f) 3 /\
 is_zero (Store.acc 65828%num s)= ~~nth false (vector f) 12 /\
 is_zero (Store.acc 65834%num s)= ~~nth false (vector f) 1 /\
 is_zero (Store.acc 65837%num s)= ~~nth false (vector f) 2 /\
 is_zero (Store.acc 70270%num s)= ~~nth false (vector f) 0 /\
 is_zero (Store.acc 70608%num s)= ~~nth false (vector f) 11 /\
 is_zero (Store.acc 70614%num s)= ~~nth false (vector f) 9 /\
 is_zero (Store.acc 70621%num s)= ~~nth false (vector f) 8 /\
 is_zero (Store.acc 70629%num s)= ~~nth false (vector f) 6 /\
 is_zero (Store.acc 70649%num s)= ~~nth false (vector f) 4 /\
 is_zero (Store.acc 70675%num s)= ~~nth false (vector f) 15 /\
 is_zero (Store.acc 72336%num s)= ~~nth false (vector f) 13 /\
 is_zero (Store.acc 75862%num s)= ~~nth false (vector f) 7 /\
 is_zero (Store.acc 75864%num s)= ~~nth false (vector f) 5.
(* 64-bit trap CSR write. The report reads the CSR of the target privilege. *)
Definition report f s := flags f s /\
 if is_zero (Store.acc 19152%num s) then
   is_zero (Store.acc 19320%num s)=true /\ is_zero (Store.acc 19328%num s)=true /\ is_zero (Store.acc 19334%num s)=false
 else
   is_zero (Store.acc 19320%num s)=false /\ is_zero (Store.acc 19449%num s)=true /\ is_zero (Store.acc 19455%num s)=false.
Definition positions := [::26146;
 26149;
 30369;
 32261;
 32298;
 32326;
 32337;
 32344;
 32350;
 32682;
 37143;
 37146;
 37152;
 37158;
 74769;
 74770;
 74833;
 74834;
 74835;
 74836;
 74837;
 74838;
 63682;
 63683;
 63684;
 63685;
 63686;
 63687;
 63688;
 63689].
Definition all_nodes := [::lo_module_0_stmt_26146;
 lo_module_0_stmt_26149;
 lo_module_0_stmt_30369;
 lo_module_0_stmt_32261;
 lo_module_0_stmt_32298;
 lo_module_0_stmt_32326;
 lo_module_0_stmt_32337;
 lo_module_0_stmt_32344;
 lo_module_0_stmt_32350;
 lo_module_0_stmt_32682;
 lo_module_0_stmt_37143;
 lo_module_0_stmt_37146;
 lo_module_0_stmt_37152;
 lo_module_0_stmt_37158;
 lo_module_0_stmt_74769;
 lo_module_0_stmt_74770;
 lo_module_0_stmt_74833;
 lo_module_0_stmt_74834;
 lo_module_0_stmt_74835;
 lo_module_0_stmt_74836;
 lo_module_0_stmt_74837;
 lo_module_0_stmt_74838;
 lo_module_0_stmt_63682;
 lo_module_0_stmt_63683;
 lo_module_0_stmt_63684;
 lo_module_0_stmt_63685;
 lo_module_0_stmt_63686;
 lo_module_0_stmt_63687;
 lo_module_0_stmt_63688;
 lo_module_0_stmt_63689].
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Section TypeFacts.
Import CSRPortCauseTypes.CSRPortCauseTypes.
Definition boundary := [::31112%num;21038%num;41339%num;21505%num;31116%num;41343%num].
Lemma available_extra : all (fun id=>id \in P.outputs leaves type_slice) boundary.
Proof. vm_compute;reflexivity. Qed.
Lemma checked_extra : let te:=P.infer initial type_slice in
 all (fun id=>TE.vtyp id te == Fuint 64) (take 4 boundary) &&
 all (fun id=>TE.vtyp id te == Fuint 32) (drop 4 boundary).
Proof. vm_compute;reflexivity. Qed.
Local Opaque type_slice leaves S.table TE.vtyp lo_module_0_stmts.
Lemma extra {choices phase states state te} (snapshot:S.snapshot choices phase states state te) :
 TE.vtyp 31112%num te=Fuint 64 /\ TE.vtyp 21038%num te=Fuint 64 /\
 TE.vtyp 41339%num te=Fuint 64 /\ TE.vtyp 21505%num te=Fuint 64 /\
 TE.vtyp 31116%num te=Fuint 32 /\ TE.vtyp 41343%num te=Fuint 32.
Proof.
 have Nodes v e (H:List.In (@Snode VarOrder.T v e) type_slice) :=
   proj1 (S.nodes snapshot v e (CSRPortCauseTypes.CSRPortCauseTypes.member _ H)).
 have Agree : P.agrees leaves te initial.
 { move=> i M. apply (S.frame snapshot). exact (eqP (N.all_list_member _ _ _ _ frame_checked M)). }
 have Ag := P.infer_sound te type_slice leaves initial Nodes type_ready Agree.
 have Width i : List.In i boundary -> TE.vtyp i te = TE.vtyp i (P.infer initial type_slice).
 { move=> M. exact (Ag i (P.available _ _ (N.all_list_member _ _ _ _ available_extra M))). }
 have /andP[A B]:=checked_extra.
 split. - rewrite (Width _ ltac:(by left)). exact (eqP (N.all_list_member _ _ _ _ A ltac:(by left))).
 split. - rewrite (Width _ ltac:(do 1 right;by left)). exact (eqP (N.all_list_member _ _ _ _ A ltac:(do 1 right;by left))).
 split. - rewrite (Width _ ltac:(do 2 right;by left)). exact (eqP (N.all_list_member _ _ _ _ A ltac:(do 2 right;by left))).
 split. - rewrite (Width _ ltac:(do 3 right;by left)). exact (eqP (N.all_list_member _ _ _ _ A ltac:(do 3 right;by left))).
 split. - rewrite (Width _ ltac:(do 4 right;by left)). exact (eqP (N.all_list_member _ _ _ _ B ltac:(by left))).
 rewrite (Width _ ltac:(do 5 right;by left)). exact (eqP (N.all_list_member _ _ _ _ B ltac:(do 1 right;by left))).
Qed.
End TypeFacts.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma priority f : flags f s -> TE.vtyp 19341%num te=Fuint 6 /\ Store.acc 19341%num s=from_nat 6 (cause f).
Proof.
 move=> H.
 have [T75849 V75849]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26146 ltac:(by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V75849. cbn [L.type_of_fexpr] in T75849,V75849.
 change (TE.vtyp 75861%num te=Fuint 6) in T75849.
 have [T72323 V72323]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26149 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V72323. cbn [L.type_of_fexpr] in T72323,V72323.
 rewrite T75849 in T72323,V72323.
 change (TE.vtyp 72335%num te=Fuint 6) in T72323.
 have [T70662 V70662]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_30369 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70662. cbn [L.type_of_fexpr] in T70662,V70662.
 rewrite T72323 in T70662,V70662.
 change (TE.vtyp 70674%num te=Fuint 6) in T70662.
 have [T70636 V70636]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32261 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70636. cbn [L.type_of_fexpr] in T70636,V70636.
 rewrite T70662 in T70636,V70636.
 change (TE.vtyp 70648%num te=Fuint 6) in T70636.
 have [T70616 V70616]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32298 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70616. cbn [L.type_of_fexpr] in T70616,V70616.
 rewrite T70636 in T70616,V70616.
 change (TE.vtyp 70628%num te=Fuint 6) in T70616.
 have [T70608 V70608]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32326 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70608. cbn [L.type_of_fexpr] in T70608,V70608.
 rewrite T70616 in T70608,V70608.
 change (TE.vtyp 70620%num te=Fuint 6) in T70608.
 have [T70601 V70601]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32337 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70601. cbn [L.type_of_fexpr] in T70601,V70601.
 rewrite T70608 in T70601,V70601.
 change (TE.vtyp 70613%num te=Fuint 6) in T70601.
 have [T70595 V70595]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32344 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70595. cbn [L.type_of_fexpr] in T70595,V70595.
 rewrite T70601 in T70595,V70595.
 change (TE.vtyp 70607%num te=Fuint 6) in T70595.
 have [T70257 V70257]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32350 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V70257. cbn [L.type_of_fexpr] in T70257,V70257.
 rewrite T70595 in T70257,V70257.
 change (TE.vtyp 70269%num te=Fuint 6) in T70257.
 have [T65836 V65836]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_32682 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V65836. cbn [L.type_of_fexpr] in T65836,V65836.
 rewrite T70257 in T65836,V65836.
 change (TE.vtyp 65836%num te=Fuint 6) in T65836.
 have [T65833 V65833]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37143 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V65833. cbn [L.type_of_fexpr] in T65833,V65833.
 rewrite T65836 in T65833,V65833.
 change (TE.vtyp 65833%num te=Fuint 6) in T65833.
 have [T65827 V65827]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37146 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V65827. cbn [L.type_of_fexpr] in T65827,V65827.
 rewrite T65833 in T65827,V65827.
 change (TE.vtyp 65827%num te=Fuint 6) in T65827.
 have [T65821 V65821]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37152 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V65821. cbn [L.type_of_fexpr] in T65821,V65821.
 rewrite T65827 in T65821,V65821.
 change (TE.vtyp 65821%num te=Fuint 6) in T65821.
 have [T19341 V19341]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37158 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V19341. cbn [L.type_of_fexpr] in T19341,V19341.
 rewrite T65821 in T19341,V19341.
 change (TE.vtyp 19341%num te=Fuint 6) in T19341.
 split;first exact T19341.
 move: H=> [X0 [X1 [X2 [X3 [X4 [X5 [X6 [X7 [X8 [X9 [X10 [X11 [X12 X13]]]]]]]]]]]]].
 rewrite V19341 X0.
 rewrite V65821 X1.
 rewrite V65827 X2.
 rewrite V65833 X3.
 rewrite V65836 X4.
 rewrite V70257 X5.
 rewrite V70595 X6.
 rewrite V70601 X7.
 rewrite V70608 X8.
 rewrite V70616 X9.
 rewrite V70636 X10.
 rewrite V70662 X11.
 rewrite V72323 X12.
 rewrite V75849 X13.
 destruct f;last destruct stMis,ldMis,ldPage,stPage. all:reflexivity.
Qed.
Lemma supervisor f : flags f s -> is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc 19315%num s)=false ->
 is_zero (Store.acc 19320%num s)=false -> is_zero (Store.acc 19449%num s)=true ->
 is_zero (Store.acc 19455%num s)=false ->
 Store.acc 13540%num s=from_nat 64 (cause f).
Proof.
 move=> H A B D E F1.
 have [T19341 V19341]:=priority f H.
 have [T31112 [T21038 [T41339 [T21505 [T31116 T41343]]]]]:=extra snap.
 have [T31175 V31175]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74769 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_literal !value_ref in V31175. cbn [L.type_of_fexpr] in T31175,V31175.
 rewrite T19341 in T31175,V31175. change (TE.vtyp 31175%num te=Fuint 63) in T31175.
 have [T31117 V31117]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74770 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_literal !value_ref in V31117. cbn [L.type_of_fexpr] in T31117,V31117.
 rewrite T31175 in T31117,V31117. change (TE.vtyp 31117%num te=Fuint 64) in T31117.
 have [T31115 V31115]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74833 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V31115. cbn [L.type_of_fexpr] in T31115,V31115.
 rewrite T31117 T31112 in T31115,V31115. change (TE.vtyp 31115%num te=Fuint 64) in T31115.
 have [T31114 V31114]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74834 ltac:(do 17 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V31114. cbn [L.type_of_fexpr] in T31114,V31114.
 rewrite T31116 T31115 in T31114,V31114. change (TE.vtyp 31114%num te=Fuint 64) in T31114.
 have [T31113 V31113]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74835 ltac:(do 18 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V31113. cbn [L.type_of_fexpr] in T31113,V31113.
 rewrite T31114 T31112 in T31113,V31113. change (TE.vtyp 31113%num te=Fuint 64) in T31113.
 have [T31111 V31111]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74836 ltac:(do 19 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V31111. cbn [L.type_of_fexpr] in T31111,V31111.
 rewrite T31113 T31112 in T31111,V31111. change (TE.vtyp 31111%num te=Fuint 64) in T31111.
 have [T31110 V31110]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74837 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V31110. cbn [L.type_of_fexpr] in T31110,V31110.
 rewrite T31111 T21038 in T31110,V31110. change (TE.vtyp 31110%num te=Fuint 64) in T31110.
 have [T13540 V13540]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_74838 ltac:(do 21 right;by left))) Logic.eq_refl.
 rewrite !value_ref in V13540. cbn [L.type_of_fexpr] in T13540,V13540.
 rewrite T31110 in T13540,V13540. change (TE.vtyp 13540%num te=Fuint 64) in T13540.
 rewrite V13540 V31110 V31111 V31113 V31114 V31115 V31117 V31175 V19341 A B D E F1.
 destruct f;last destruct stMis,ldMis,ldPage,stPage. all:reflexivity.
Qed.
Lemma machine f : flags f s -> is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc 19315%num s)=false ->
 is_zero (Store.acc 19320%num s)=true -> is_zero (Store.acc 19328%num s)=true ->
 is_zero (Store.acc 19334%num s)=false ->
 Store.acc 13754%num s=from_nat 64 (cause f).
Proof.
 move=> H A B D E F1.
 have [T19341 V19341]:=priority f H.
 have [T31112 [T21038 [T41339 [T21505 [T31116 T41343]]]]]:=extra snap.
 have [T41345 V41345]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63682 ltac:(do 22 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_literal !value_ref in V41345. cbn [L.type_of_fexpr] in T41345,V41345.
 rewrite T19341 in T41345,V41345. change (TE.vtyp 41345%num te=Fuint 63) in T41345.
 have [T41344 V41344]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63683 ltac:(do 23 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_literal !value_ref in V41344. cbn [L.type_of_fexpr] in T41344,V41344.
 rewrite T41345 in T41344,V41344. change (TE.vtyp 41344%num te=Fuint 64) in T41344.
 have [T41342 V41342]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63684 ltac:(do 24 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V41342. cbn [L.type_of_fexpr] in T41342,V41342.
 rewrite T41344 T41339 in T41342,V41342. change (TE.vtyp 41342%num te=Fuint 64) in T41342.
 have [T41341 V41341]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63685 ltac:(do 25 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V41341. cbn [L.type_of_fexpr] in T41341,V41341.
 rewrite T41343 T41342 in T41341,V41341. change (TE.vtyp 41341%num te=Fuint 64) in T41341.
 have [T41340 V41340]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63686 ltac:(do 26 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V41340. cbn [L.type_of_fexpr] in T41340,V41340.
 rewrite T41339 T41341 in T41340,V41340. change (TE.vtyp 41340%num te=Fuint 64) in T41340.
 have [T41338 V41338]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63687 ltac:(do 27 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V41338. cbn [L.type_of_fexpr] in T41338,V41338.
 rewrite T41340 T41339 in T41338,V41338. change (TE.vtyp 41338%num te=Fuint 64) in T41338.
 have [T41337 V41337]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63688 ltac:(do 28 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V41337. cbn [L.type_of_fexpr] in T41337,V41337.
 rewrite T41338 T21505 in T41337,V41337. change (TE.vtyp 41337%num te=Fuint 64) in T41337.
 have [T13754 V13754]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_63689 ltac:(do 29 right;by left))) Logic.eq_refl.
 rewrite !value_ref in V13754. cbn [L.type_of_fexpr] in T13754,V13754.
 rewrite T41337 in T13754,V13754. change (TE.vtyp 13754%num te=Fuint 64) in T13754.
 rewrite V13754 V41337 V41338 V41340 V41341 V41342 V41344 V41345 V19341 A B D E F1.
 destruct f;last destruct stMis,ldMis,ldPage,stPage. all:reflexivity.
Qed.
End Runtime.
End EventPortCause.
