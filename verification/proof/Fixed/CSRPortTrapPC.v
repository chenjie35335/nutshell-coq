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
From NutFixed Require Import CSRPortData CSRPortDecode CommitPCContract.
Module CSRPortTrapPC.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Definition loc:= [::21395;21396;21397;21390;21391;21392].
Definition ops:= [::lo_module_0_stmt_21395;lo_module_0_stmt_21396;lo_module_0_stmt_21397;lo_module_0_stmt_21390;lo_module_0_stmt_21391;lo_module_0_stmt_21392].
Lemma connect:chain S.table S.base regs 39 76034%num 7676%num [::23545;94051].
Proof. vm_compute;reflexivity. Qed.
Lemma execute:chain S.table S.base regs 39 76112%num 7676%num [::23472;94051].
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
Theorem high :
 CommitPCContract.CommitPCContract.pc_sign_extension39 (Store.acc 76112%num s) =
 run_binop Bcat 25 39 (Store.acc (if active s 77999%num then 78026%num else 78023%num) s) (Store.acc 76034%num s).
Proof.
 have Eq:Store.acc 76112%num s=Store.acc 76034%num s by rewrite (path_value snap _ _ _ _ connect) (path_value snap _ _ _ _ execute).
 rewrite Eq /CommitPCContract.CommitPCContract.pc_sign_extension39 /CommitPCContract.CommitPCContract.pc_sign_bit.
 case:(active s 77999%num).
 - have [_ V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21390 ltac:(do 3 right;by left))) Logic.eq_refl.
   have [_ V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21391 ltac:(do 4 right;by left))) Logic.eq_refl.
   have [_ V2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21392 ltac:(do 5 right;by left))) Logic.eq_refl.
   change (Store.acc 78028%num s=C.fit (Fuint 1) (extract 38 38 (Store.acc 76034%num s))) in V0.
   change (Store.acc 78027%num s=C.fit (Fuint 1) (extract 0 0 (Store.acc 78028%num s))) in V1.
   rewrite value_mux value_ref !value_literal in V2.
   rewrite V2 V1 V0. by case:(is_zero _).
 - have [_ V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21395 ltac:(do 0 right;by left))) Logic.eq_refl.
   have [_ V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21396 ltac:(do 1 right;by left))) Logic.eq_refl.
   have [_ V2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21397 ltac:(do 2 right;by left))) Logic.eq_refl.
   change (Store.acc 78025%num s=C.fit (Fuint 1) (extract 38 38 (Store.acc 76034%num s))) in V0.
   change (Store.acc 78024%num s=C.fit (Fuint 1) (extract 0 0 (Store.acc 78025%num s))) in V1.
   rewrite value_mux value_ref !value_literal in V2.
   rewrite V2 V1 V0. by case:(is_zero _).
Qed.
End Snap.
Print Assumptions high.
End CSRPortTrapPC.
