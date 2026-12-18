From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import EventPortSignals EventPortDelay.
Module CSRPortFetchPage.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Signals := EventPortSignals.EventPortSignals.
Module Commit := EventPortCommit.EventPortCommit.
Module Delay := EventPortDelay.EventPortDelay.
Import CSRPortData.CSRPortData.
Definition positions:=[::26304;26305;26306;37147;37148;37149;37150;37151].
Definition statements:=[::lo_module_0_stmt_26304;lo_module_0_stmt_26305;lo_module_0_stmt_26306;lo_module_0_stmt_37147;lo_module_0_stmt_37148;lo_module_0_stmt_37149;lo_module_0_stmt_37150;lo_module_0_stmt_37151].
Lemma locations : CheckerWiring.select positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Definition adr word := C.fit (Fuint 12) (extract 11 0 word).
Definition src word := C.fit (Fuint 64) (extract 63 0 word).
Definition payload word := C.fit (Fuint 32) (extract 31 0 word).
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma fetch : is_zero (Store.acc 11610%num s)=false -> Store.acc 19145%num s<>from_nat 32 19 ->
 is_zero (Store.acc 75730%num s)=false.
Proof.
 move=> Valid NotNop. case Status:(is_zero (Store.acc 75730%num s)); last reflexivity.
 exfalso. apply NotNop.
 have /andP[_ /andP[_ /andP[_ /andP[B _]]]]:=Signals.widths.
 have [U X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Signals.member lo_module_0_stmt_26307 ltac:(do 7 right;by left))) Logic.eq_refl.
 have [V Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Signals.member lo_module_0_stmt_26308 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Signals.member lo_module_0_stmt_26309 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in X. rewrite value_mux !value_ref in Y. rewrite value_ref in Z.
 cbn [L.type_of_fexpr] in U,V,X,Y,Z. rewrite (CheckerRows.CheckerRows.wire snap _ _ B) in U,X. change (TE.vtyp 75729%num te=Fuint 32) in U.
 rewrite U in V,Y. change (TE.vtyp 75728%num te=Fuint 32) in V.
 rewrite Z V Y Valid X Status. reflexivity.
Qed.
Theorem actual : active s 65828%num = (active s 11610%num && ~~active s 75730%num).
Proof.
 have [T75732 V75732]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26304 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V75732.
 cbn [L.type_of_fexpr] in T75732,V75732.
 change (TE.vtyp 75732%num te=Fuint 1) in T75732.
 have [T75731 V75731]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26305 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V75731.
 cbn [L.type_of_fexpr] in T75731,V75731.
 rewrite T75732 in T75731 V75731.
 change (TE.vtyp 75731%num te=Fuint 1) in T75731.
 have [T75730 V75730]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26306 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite !value_ref in V75730.
 cbn [L.type_of_fexpr] in T75730,V75730.
 rewrite T75731 in T75730 V75730.
 change (TE.vtyp 75730%num te=Fuint 1) in T75730.
 have [T65830 V65830]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37147 ltac:(do 3 right;by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr] in T65830,V65830.
 change (TE.vtyp 65830%num te=Fuint 1) in T65830.
 have [T65832 V65832]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37148 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65832.
 cbn [L.type_of_fexpr] in T65832,V65832.
 rewrite T65830 in T65832 V65832.
 change (TE.vtyp 65832%num te=Fuint 1) in T65832.
 have [T65831 V65831]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37149 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65831.
 cbn [L.type_of_fexpr] in T65831,V65831.
 rewrite T65832 T65830 in T65831 V65831.
 change (TE.vtyp 65831%num te=Fuint 1) in T65831.
 have [T65829 V65829]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37150 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V65829.
 cbn [L.type_of_fexpr] in T65829,V65829.
 rewrite T65831 T65830 in T65829 V65829.
 change (TE.vtyp 65829%num te=Fuint 1) in T65829.
 have [T65828 V65828]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37151 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite !value_ref in V65828.
 cbn [L.type_of_fexpr] in T65828,V65828.
 rewrite T65829 in T65828 V65828.
 change (TE.vtyp 65828%num te=Fuint 1) in T65828.
 rewrite /active V65828 V65829 V65831 V65832 V65830 V75730 V75731 V75732.
 by case:(is_zero (Store.acc 11610%num s));case:(is_zero (Store.acc 65728%num s));case:(is_zero (Store.acc 65739%num s)).
Qed.
Theorem ordinary : active s 11610%num=true -> Store.acc 19145%num s<>from_nat 32 19 ->
 active s 65828%num=false.
Proof.
 move=> Live Code. by rewrite actual /active (fetch (negbTE Live) Code) andbF.
Qed.
End Snapshot.
Print Assumptions actual.
Print Assumptions ordinary.
End CSRPortFetchPage.
