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
From NutFixed Require Import CSRPortDecode.
Module CSRPortXRetCheck.
Import CSRPortDecode.CSRPortDecode.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData.
Definition loc:=[::37094;37095;37096;37097;37098;37099;37100;37101;37102;37103;37104;37105;37106].
Definition ops:=[::lo_module_0_stmt_37094;lo_module_0_stmt_37095;lo_module_0_stmt_37096;lo_module_0_stmt_37097;lo_module_0_stmt_37098;lo_module_0_stmt_37099;lo_module_0_stmt_37100;lo_module_0_stmt_37101;lo_module_0_stmt_37102;lo_module_0_stmt_37103;lo_module_0_stmt_37104;lo_module_0_stmt_37105;lo_module_0_stmt_37106].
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
Definition tsr word:=~~is_zero (extract 22 22 (C.fit (Fuint 64) word)).
Definition reject mode (b:bool):=~~is_zero (run_binop Bor 1 1
 (run_binop (Bcomp Blt) 2 1 mode [::true])
 (run_binop Band 1 1 (run_binop (Bcomp Beq) 2 1 mode [::true]) [::b])).
Lemma single word : size word = 1 -> word=[::~~is_zero word].
Proof. by case:word=>[|[|][|a aa]]. Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem flags :
 active s 45128%num=testR 2 2 [::true;true] (Store.acc 19164%num s) /\
 active s 45354%num=reject (Store.acc 19164%num s) (tsr (Store.acc 21061%num s)).
Proof.
 have T19164:=CSRPortModeTypes.CSRPortModeTypes.t19164 snap.
 have T21061:=CSRPortModeTypes.CSRPortModeTypes.t21061 snap.
 have [T65882 V65882]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37094 ltac:(do 0 right;by left))) Logic.eq_refl.
 change (TE.vtyp 65882%num te=Fuint 2) in T65882.
 change (Store.acc 65882%num s=[::true;true]) in V65882.
 have [T45128 V45128]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37095 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite value_binary !value_ref in V45128. cbn [L.type_of_fexpr] in T45128,V45128.
 rewrite ?T19164 ?T65882 in T45128 V45128.
 change (TE.vtyp 45128%num te=Fuint 1) in T45128.
 have [T65881 V65881]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37096 ltac:(do 2 right;by left))) Logic.eq_refl.
 change (TE.vtyp 65881%num te=Fuint 1) in T65881.
 change (Store.acc 65881%num s=[::true]) in V65881.
 have [T65874 V65874]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37097 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite value_binary !value_ref in V65874. cbn [L.type_of_fexpr] in T65874,V65874.
 rewrite ?T19164 ?T65881 in T65874 V65874.
 change (TE.vtyp 65874%num te=Fuint 1) in T65874.
 have [T65880 V65880]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37098 ltac:(do 4 right;by left))) Logic.eq_refl.
 change (TE.vtyp 65880%num te=Fuint 1) in T65880.
 change (Store.acc 65880%num s=[::true]) in V65880.
 have [T65876 V65876]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37099 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_binary !value_ref in V65876. cbn [L.type_of_fexpr] in T65876,V65876.
 rewrite ?T19164 ?T65880 in T65876 V65876.
 change (TE.vtyp 65876%num te=Fuint 1) in T65876.
 have [T50424 V50424]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37100 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_ref in V50424. cbn [L.type_of_fexpr] in T50424,V50424.
 rewrite ?T21061 in T50424 V50424.
 change (TE.vtyp 50424%num te=Fuint 64) in T50424.
 have [T65879 V65879]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37101 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V65879. cbn [L.type_of_fexpr] in T65879,V65879.
 rewrite ?T50424 in T65879 V65879.
 change (TE.vtyp 65879%num te=Fuint 1) in T65879.
 have [T65878 V65878]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37102 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite value_ref in V65878. cbn [L.type_of_fexpr] in T65878,V65878.
 rewrite ?T65879 in T65878 V65878.
 change (TE.vtyp 65878%num te=Fuint 1) in T65878.
 have [T65877 V65877]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37103 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_ref in V65877. cbn [L.type_of_fexpr] in T65877,V65877.
 rewrite ?T65878 in T65877 V65877.
 change (TE.vtyp 65877%num te=Fuint 1) in T65877.
 have [T65875 V65875]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37104 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V65875. cbn [L.type_of_fexpr] in T65875,V65875.
 rewrite ?T65877 in T65875 V65875.
 change (TE.vtyp 65875%num te=Fuint 1) in T65875.
 have [T65873 V65873]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37105 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite value_binary !value_ref in V65873. cbn [L.type_of_fexpr] in T65873,V65873.
 rewrite ?T65876 ?T65875 in T65873 V65873.
 change (TE.vtyp 65873%num te=Fuint 1) in T65873.
 have [T45354 V45354]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37106 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite value_binary !value_ref in V45354. cbn [L.type_of_fexpr] in T45354,V45354.
 rewrite ?T65874 ?T65873 in T45354 V45354.
 change (TE.vtyp 45354%num te=Fuint 1) in T45354.
 have W:Store.acc 65875%num s=[::tsr (Store.acc 21061%num s)].
 { rewrite V65875 V65877 V65878 V65879 V50424 /tsr.
   have Len:size (extract 22 22 (C.fit (Fuint 64) (Store.acc 21061%num s))) = 1 by rewrite size_extract.
   change (C.fit (Fuint 1) (extract 0 0 (C.fit (Fuint 1) (C.fit (Fuint 1) (C.fit (Fuint 1)
      (extract 22 22 (C.fit (Fuint 64) (Store.acc 21061%num s)))))))=[::~~is_zero (extract 22 22 (C.fit (Fuint 64) (Store.acc 21061%num s)))]).
   by move:Len;case:(extract 22 22 (C.fit (Fuint 64) (Store.acc 21061%num s)))=>[|[|][|a aa]].
 }
 split;first by rewrite /active V45128 V65882.
 by rewrite /active V45354 V65873 V65874 V65876 V65880 V65881 W.
Qed.
End Snap.
Print Assumptions flags.
End CSRPortXRetCheck.
