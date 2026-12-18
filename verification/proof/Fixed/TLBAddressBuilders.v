From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits.
Module TLBAddressBuilders.
Import CSRRead RFJointBits.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Definition vpn raw:=NBitsDef.extract 38 12 (C.fit (Fuint 39) raw).
Definition index n raw:=NBitsDef.extract (n*9+8) (n*9) (vpn raw).
Definition address p i:=zeros 3 ++ (i ++ p).
Definition first pp va:=address (NBitsDef.extract 19 0 (C.fit (Fuint 64) pp)) (index 2 va).
Definition descend word n va:=address (NBitsDef.extract 29 10 (C.fit (Fuint 64) word)) (index n va).
Lemma t3603:check_wire S.table S.base 3603%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t3621:check_wire S.table S.base 3621%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t3605:check_wire S.table S.base 3605%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t4296:check_wire S.table S.base 4296%num 2.
Proof. vm_compute;reflexivity. Qed.
Lemma m5555:hit 5555%num (@Eref VarOrder.T (3621%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5554:hit 5554%num (@Eprim_unop VarOrder.T (Uextr 38 12) (@Eref VarOrder.T (5555%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5553:hit 5553%num (@Eref VarOrder.T (5554%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5552:hit 5552%num (@Eref VarOrder.T (5553%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5537:hit 5537%num (@Eprim_unop VarOrder.T (Uextr 26 18) (@Eref VarOrder.T (5552%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4999:hit 4999%num (@Eref VarOrder.T (5537%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5536:hit 5536%num (@Eprim_unop VarOrder.T (Uextr 17 9) (@Eref VarOrder.T (5552%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4998:hit 4998%num (@Eref VarOrder.T (5536%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5535:hit 5535%num (@Eprim_unop VarOrder.T (Uextr 8 0) (@Eref VarOrder.T (5552%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4996:hit 4996%num (@Eref VarOrder.T (5535%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5551:hit 5551%num (@Eref VarOrder.T (3603%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5208:hit 5208%num (@Eprim_unop VarOrder.T (Uextr 19 0) (@Eref VarOrder.T (5551%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5207:hit 5207%num (@Eref VarOrder.T (5208%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5206:hit 5206%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5207%num)) (@Eref VarOrder.T (4999%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5205:hit 5205%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5206%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5223:hit 5223%num (@Eref VarOrder.T (3605%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5170:hit 5170%num (@Eprim_unop VarOrder.T (Uextr 29 10) (@Eref VarOrder.T (5223%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4882:hit 4882%num (@Eref VarOrder.T (5170%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5171:hit 5171%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4296%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5169:hit 5169%num (@Emux VarOrder.T (@Eref VarOrder.T (5171%num)) (@Eref VarOrder.T (4998%num)) (@Eref VarOrder.T (4996%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5168:hit 5168%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4882%num)) (@Eref VarOrder.T (5169%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5166:hit 5166%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5168%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])).
Proof. vm_compute;reflexivity. Qed.
Section Snapshot.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma copied d v n : hit d (ref v) ->check_wire S.table S.base v n ->
 good te s d n (C.fit (Fuint n) (Store.acc v s)).
Proof.
 move=> H Ty. have [A B]:=CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite T.value_ref in B. cbn [ref E.type_of_fexpr] in A,B.
 rewrite (wire snap _ _ Ty) in A B. refine (conj A (conj B _)).
 by rewrite T.fit_uint_low size_low.
Qed.
Lemma virtual:
 good te s 5552%num 27 (vpn (Store.acc 3621%num s)).
Proof.
 have A:=copied _ _ _ m5555 t3621.
 have B:=slice snap 5554%num 5555%num 38 12 _ _ m5554 A.
 have D:=alias snap _ _ _ _ m5553 B.
 exact (alias snap _ _ _ _ m5552 D).
Qed.
Theorem root :good te s 5205%num 32 (first (Store.acc 3603%num s) (Store.acc 3621%num s)).
Proof.
 have A:=copied _ _ _ m5551 t3603.
 have B:=slice snap 5208%num 5551%num 19 0 _ _ m5208 A.
 have D:=alias snap _ _ _ _ m5207 B.
 have I:=slice snap 5537%num 5552%num 26 18 _ _ m5537 virtual.
 have J:=alias snap _ _ _ _ m4999 I.
 have K:=cat2 snap _ _ _ _ _ _ _ m5206 D J.
 exact (shift snap 5205%num 5206%num 3 _ _ m5205 K).
Qed.
Lemma level b:Store.acc 4296%num s=[::b;true] ->Store.acc 5171%num s=[::b].
Proof.
 move=> Level. have [_ H]:=CSRRead.read snap _ _ m5171 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in H. cbn [LoFirrtl.type_of_fexpr] in H.
 rewrite (wire snap _ _ t4296) Level in H. by destruct b.
Qed.
Lemma choose b:Store.acc 4296%num s=[::b;true] ->
 good te s 5169%num 9 (index (if b then 1 else 0) (Store.acc 3621%num s)).
Proof.
 move=> Level.
 have [L [V W]]:=alias snap _ _ _ _ m4998 (slice snap _ _ 17 9 _ _ m5536 virtual).
 have [Q [R0 Y]]:=alias snap _ _ _ _ m4996 (slice snap _ _ 8 0 _ _ m5535 virtual).
 have [A H]:=CSRRead.read snap _ _ m5169 Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in A,H.
 rewrite L Q in A H. rewrite (level b Level) V R0 in H.
 change (TE.vtyp 5169%num te=Fuint 9) in A.
 change (Store.acc 5169%num s=C.fit (Fuint 9)
    (if ~~ is_zero [::b] then zext 0 (index 1 (Store.acc 3621%num s))
     else zext 0 (index 0 (Store.acc 3621%num s)))) in H.
 rewrite !zext0 in H.
 split;first exact A. destruct b.
 - split;last exact W. rewrite H. exact (T.fit_at_width _ _ W).
 split;last exact Y. rewrite H. exact (T.fit_at_width _ _ Y).
Qed.
Theorem child b:Store.acc 4296%num s=[::b;true] ->
 good te s 5166%num 32 (descend (Store.acc 3605%num s) (if b then 1 else 0) (Store.acc 3621%num s)).
Proof.
 move=> Mode.
 have A:=copied _ _ _ m5223 t3605.
 have B:=slice snap 5170%num 5223%num 29 10 _ _ m5170 A.
 have D:=alias snap _ _ _ _ m4882 B.
 have K:=cat2 snap _ _ _ _ _ _ _ m5168 D (choose b Mode).
 exact (shift snap 5166%num 5168%num 3 _ _ m5166 K).
Qed.
End Snapshot.
End TLBAddressBuilders.
Print Assumptions TLBAddressBuilders.root.
Print Assumptions TLBAddressBuilders.child.
