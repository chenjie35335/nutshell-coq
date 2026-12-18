From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts LoRootInstances.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 MemoryDataQueueDataFormat MemoryDataQueueDataMath MemoryDataQueueDataReference
 MemoryDataQueueDataMask MemoryDataQueueDataCapture.
Module MemoryDataQueueDataChecker.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MemoryDataQueueDataMask.MemoryDataQueueDataMask.
Module R:=MemoryDataQueueDataReference.MemoryDataQueueDataReference.
Module D:=MemoryDataQueueDataCapture.MemoryDataQueueDataCapture.
Definition ref v := @Eref VarOrder.T v.
Definition literal := @Econst VarOrder.T (Fuint 1) [::false].
Definition op v a b := @Eprim_binop VarOrder.T v (ref a) (ref b).
Definition nodes := [::
 @Snode VarOrder.T 10961%num (@Emux VarOrder.T (ref 10976%num) (ref 10147%num) (ref 10977%num));
 @Snode VarOrder.T 10679%num (op Bxor 10681%num 10680%num);
 @Snode VarOrder.T 10677%num (op Band 10679%num 10678%num);
 @Snode VarOrder.T 10101%num (@Eprim_binop VarOrder.T (Bcomp Beq) (ref 10677%num) literal)].
Definition positions := [::91425;91756;91757;91758].
Lemma locations : select positions = nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i => i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma valid : chain S.table S.base regs 64 10147%num 9040%num [::92364;92676] &&
 (chain S.table S.base regs 64 10681%num 10961%num [::91436] &&
 (check_wire S.table S.base 10147%num 64 && (check_wire S.table S.base 10977%num 64 &&
 (check_wire S.table S.base 10681%num 64 && check_wire S.table S.base 10680%num 64)))).
Proof. vm_compute. reflexivity. Qed.
Lemma bit : S.lookup 10101%num S.table = Some true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma masked a b word :
 let m:=M.mask (M.width a b) in
 C.fit (Fuint 64) (andB (C.fit (Fuint 64)
  (xorB (D.sent a b word) (R.result (M.width a b) word))) m) = zeros 64.
Proof.
 set n:=M.width a b. move=> m.
 have Bound : n<=64 by destruct a,b.
 have Width : n+(64-n)=64 by rewrite addnC subnK.
 have X : size (D.sent a b word) = 64 by rewrite /D.sent fit_uint_low size_low.
 have Y : size (C.fit (Fuint 64) word) = 64 by rewrite fit_uint_low size_low.
 have Z : size m = 64 by rewrite /m /M.mask size_cat size_ones size_zeros.
 have Low : low n (D.sent a b word) = low n (C.fit (Fuint 64) word).
 { rewrite /D.sent !fit_uint_low !(low_low _ Bound).
   exact (MemoryStoreFormatProjection.low_format a b word). }
 have A := MemoryDataQueueDataMath.MemoryDataQueueDataMath.selected_bits n (64-n)
   (D.sent a b word) (C.fit (Fuint 64) word) ltac:(by rewrite Width) ltac:(by rewrite Width) Low.
 rewrite Width in A.
 have Masked : size (andB (C.fit (Fuint 64) word) m) = 64 by rewrite size_andB Y Z.
 have Xor : size (xorB (D.sent a b word) (andB (C.fit (Fuint 64) word) m)) = 64
   by rewrite size_xorB X Masked.
 unfold R.result. rewrite (fit_at_width _ _ Masked) (fit_at_width _ _ Xor).
 rewrite A. exact (fit_at_width _ _ (size_zeros 64)).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma mux_value : Store.acc 10681%num s =
 C.fit (Fuint 64) (if is_zero (Store.acc 10976%num s) then Store.acc 10977%num s else Store.acc 9040%num s).
Proof.
 have /andP [In /andP [Out /andP [A /andP [B _]]]] := valid.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap 10961%num
    (@Emux VarOrder.T (ref 10976%num) (ref 10147%num) (ref 10977%num))
    (member _ ltac:(by left))) Logic.eq_refl.
 unfold ref in V. rewrite value_mux !value_ref in V.
 cbn [L.type_of_fexpr] in V. rewrite (wire snap _ _ A) (wire snap _ _ B) (path_value snap _ _ _ _ In) in V.
 rewrite (path_value snap _ _ _ _ Out) V.
 case: (is_zero _); cbn -[C.fit zext]; by rewrite zext0 !fit_idempotent.
Qed.
Lemma predicate a b word :
 Store.acc 10681%num s = D.sent a b word ->
 Store.acc 10680%num s = R.result (M.width a b) word ->
 TE.vtyp 10678%num te = Fuint 64 -> Store.acc 10678%num s = M.mask (M.width a b) ->
 Store.acc 10101%num s = [::true].
Proof.
 move=> Left Right Ty Mask.
 have /andP [_ /andP [_ /andP [_ /andP [_ /andP [A B]]]]] := valid.
 have [T1 V1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap 10679%num
   (op Bxor 10681%num 10680%num) (member _ ltac:(right;by left))) Logic.eq_refl.
 have [T2 V2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap 10677%num
   (op Band 10679%num 10678%num) (member _ ltac:(do 2 right;by left))) Logic.eq_refl.
 have [_ V3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap 10101%num
   (@Eprim_binop VarOrder.T (Bcomp Beq) (ref 10677%num) literal)
   (member _ ltac:(do 3 right;by left))) Logic.eq_refl.
 unfold op,ref in T1,V1,T2,V2. unfold ref,literal in V3.
 rewrite LoExpressionFacts.value_binary !value_ref in V1.
 rewrite LoExpressionFacts.value_binary !value_ref in V2.
 rewrite LoExpressionFacts.value_binary value_literal value_ref in V3.
 cbn [L.type_of_fexpr] in T1,V1,T2,V2,V3.
 rewrite (wire snap _ _ A) (wire snap _ _ B) in T1,V1.
 change (TE.vtyp 10679%num te = Fuint 64) in T1.
 rewrite T1 Ty in T2,V2. change (TE.vtyp 10677%num te = Fuint 64) in T2.
 rewrite T2 in V3.
 rewrite V1 Left Right Mask in V2.
 cbn -[C.fit zext xorB andB D.sent R.result M.mask M.width] in V2.
 rewrite !zext0 (masked a b word) in V2. by rewrite V3 V2.
Qed.
Definition decoded a b word st :=
 M.D.selected M.D.st st = Some (M.D.tag a b) /\
 R.selected R.lanes st (M.width a b) word.
Theorem checked a b word : decoded a b word s ->
 is_zero (Store.acc 11610%num s) = false ->
 Store.acc 10681%num s = D.sent a b word ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices phase states.
Proof.
 move=> [Width Data] Active Left.
 have W:=M.reference_width snap a b Width Active.
 have [Ty Mask]:= M.value snap a b 10678%num (M.width a b) W ltac:(by left).
 have Right:=R.store snap a b W word Data Active.
 have Value:=predicate a b word Left Right Ty Mask.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 81 choices phase lo_assert_81_enable
   lo_assert_81_predicate states nutcore_top_lookup nutcore_instance_free)).
 rewrite (S.root snap). move=> _. split.
 - have T:=S.predicate_type 10101%num bit. unfold S.canonical,S.base in T. exact T.
 - change (Some (Store.acc 10101%num s) = Some [::true]). by rewrite Value.
Qed.
End Runtime.
End MemoryDataQueueDataChecker.
