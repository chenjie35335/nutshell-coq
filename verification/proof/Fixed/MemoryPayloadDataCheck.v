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
From NutFixed Require Import MemoryDataQueueDataChecker MemoryPayloadGate MemoryPayloadDecode
 MemoryPayloadAddress MemoryWidthReference MemoryLaneReference MemoryDataAddressReference.
Module MemoryPayloadDataCheck.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma necessary n p (x y:bits) :
 size x = n+p -> size y = n+p ->
 let m := ones n ++ zeros p in andB (xorB x (andB y m)) m = zeros (n+p) -> low n x = low n y.
Proof.
 elim: n x y => [|n IH] x y X Y.
 - by rewrite !low0.
 rewrite addSn in X,Y *. destruct x as [|a x]; first discriminate.
 destruct y as [|b y]; first discriminate.
 have SX := Nat.succ_inj _ _ X. have SY := Nat.succ_inj _ _ Y.
 cbn zeta. rewrite -ones_cons cat_cons (andB_cons b y true _) xorB_cons andB_cons.
 move=> E. have Tail:=congr1 (@behead bool) E.
 have Low:=IH x y SX SY Tail.
 rewrite !low_cons Low. destruct a,b;[reflexivity|discriminate E|discriminate E|reflexivity].
Qed.
Lemma exact_mask a b word x :size x = 64 ->
 let m:=M.mask (M.width a b) in
 (C.fit (Fuint 64) (andB (C.fit (Fuint 64)
  (xorB x (R.result (M.width a b) word))) m) = zeros 64 <->
 low (M.width a b) x=low (M.width a b) word).
Proof.
 move=> X. set n:=M.width a b. move=> m.
 have Bound : n<=64 by destruct a,b.
 have Width : n+(64-n)=64 by rewrite addnC subnK.
 have Y : size (C.fit (Fuint 64) word) = 64 by rewrite fit_uint_low size_low.
 have Z : size m = 64 by rewrite /m /M.mask size_cat size_ones size_zeros.
 have Masked : size (andB (C.fit (Fuint 64) word) m) = 64 by rewrite size_andB Y Z.
 have Xor : size (xorB x (andB (C.fit (Fuint 64) word) m)) = 64 by rewrite size_xorB X Masked.
 unfold R.result. rewrite (fit_at_width _ _ Masked) (fit_at_width _ _ Xor).
 have A:size (andB (xorB x (andB (C.fit (Fuint 64) word) m)) m) = 64 by rewrite size_andB Xor Z.
 rewrite (fit_at_width 64 _ A).
 have E:=necessary n (64-n) x (C.fit (Fuint 64) word) ltac:(by rewrite Width) ltac:(by rewrite Width).
 have H:=MemoryDataQueueDataMath.MemoryDataQueueDataMath.selected_bits n (64-n) x
    (C.fit (Fuint 64) word) ltac:(by rewrite Width) ltac:(by rewrite Width).
 have L:low n (C.fit (Fuint 64) word)=low n word by rewrite fit_uint_low (low_low _ Bound).
 rewrite Width L in E,H. exact (conj E H).
Qed.
Lemma zero_test x:size x = 64 ->
 (C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 64) (Fuint 1) x [::false])=[::true] <->
 x=zeros 64).
Proof.
 move=> X. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]. rewrite X zext0.
 change ([::x==zeros 64]=[::true] <-> x=zeros 64).
 split;[by move=> [= /eqP E]|by move=> ->;rewrite eqxx].
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma predicate_exact a b word x :size x = 64 ->
 Store.acc 10681%num s=x ->
 Store.acc 10680%num s = R.result (M.width a b) word ->
 TE.vtyp 10678%num te = Fuint 64 -> Store.acc 10678%num s = M.mask (M.width a b) ->
 (Store.acc 10101%num s = [::true] <-> low (M.width a b) x=low (M.width a b) word).
Proof.
 move=> X Left Right Ty Mask.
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
 rewrite !zext0 in V2. rewrite V3.
 have Width:size (Store.acc 10677%num s) = 64 by rewrite V2 fit_uint_low size_low.
 rewrite (zero_test _ Width) V2.
 exact (exact_mask a b word x X).
Qed.
End Runtime.
Print Assumptions predicate_exact.
End MemoryPayloadDataCheck.
