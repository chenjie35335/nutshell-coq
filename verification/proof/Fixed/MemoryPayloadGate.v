From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoVerification LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot
 X0Logic MemoryAssertion ForwardNodes MemoryWidthReference.
Module MemoryPayloadGate.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead.
Definition cast := @Ecast VarOrder.T AsUInt (ref 9944%num).
Definition off w := bin (Bcomp Beq) (ref w) blank.
Definition checked g w := [&& hit w cast,hit g (off w) &
 S.lookup g S.table == Some true].
Lemma gates :
 [&& checked 10102%num 10676%num, checked 10105%num 10691%num,
 checked 10107%num 10694%num, checked 10111%num 10700%num &
 checked 10114%num 10704%num].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp ForwardNodes.ForwardNodes.dictionary.
Definition on choices ph st n req guard :=
 P.expr_true choices ph [::] (F.PropertyEnable n) lo_module_0_ports lo_module_0_stmts
 (MemoryAssertion.MemoryAssertion.enable req guard) st.
Section Edge.
Context {choices ph states st te} (snap:S.snapshot choices ph states st te).
Local Notation s:=(C.current_values st).
Lemma transfer a b req g w h k: checked g w -> checked h k ->
 on choices ph st a req g -> on choices ph st b req h.
Proof.
 move=> /andP[W /andP[G /eqP T]] /andP[K /andP[H /eqP U]] [TypeA V].
 have [TW VW]:=CSRRead.read snap _ _ W Logic.eq_refl.
 have [TK VK]:=CSRRead.read snap _ _ K Logic.eq_refl.
 have [_ VG]:=CSRRead.read snap _ _ G Logic.eq_refl.
 have [_ VH]:=CSRRead.read snap _ _ H Logic.eq_refl.
 have Same:Store.acc g s=Store.acc h s.
 { rewrite VG VH /off /bin /ref !LoExpressionFacts.value_binary !value_ref.
   cbn [L.type_of_fexpr]. by rewrite TW TK VW VK. }
 rewrite (F.invalid_free_value (MemoryAssertion.MemoryAssertion.enable req g)
  choices ph [::] (F.PropertyEnable a) s S.canonical Logic.eq_refl) in V.
 have TY:=S.predicate_type g T. have TZ:=S.predicate_type h U.
 split.
 - change (L.type_of_fexpr (MemoryAssertion.MemoryAssertion.enable req h) S.canonical = Fuint 1).
   change (L.type_of_fexpr (MemoryAssertion.MemoryAssertion.enable req g) S.canonical = Fuint 1) in TypeA.
   unfold MemoryAssertion.MemoryAssertion.enable,MemoryAssertion.MemoryAssertion.band,
     X0Logic.X0Logic.ref in TypeA |- *.
   cbn [L.type_of_fexpr] in TypeA |- *.
   rewrite TY in TypeA. rewrite TZ. exact TypeA.
 rewrite (F.invalid_free_value (MemoryAssertion.MemoryAssertion.enable req h)
  choices ph [::] (F.PropertyEnable b) s S.canonical Logic.eq_refl).
 unfold MemoryAssertion.MemoryAssertion.enable,MemoryAssertion.MemoryAssertion.band,
   X0Logic.X0Logic.ref in V |- *.
 rewrite !LoExpressionFacts.value_binary !value_ref in V |- *.
 cbn [L.type_of_fexpr] in V |- *.
 rewrite TY Same in V. rewrite TZ. exact V.
Qed.
Theorem address (read:bool):
 CheckerRows.CheckerRows.enabled (if read then load_addr else store_addr) choices ph st ->
 CheckerRows.CheckerRows.enabled (MemoryWidthReference.check read) choices ph st.
Proof.
 have /andP[A /andP[B /andP[D /andP[E I]]]]:=gates.
 destruct read.
 - exact (transfer 86 85 10112%num _ _ _ _ I E).
 exact (transfer 83 82 10103%num _ _ _ _ D B).
Qed.
Theorem data:on choices ph st 81 10103%num 10102%num ->
 CheckerRows.CheckerRows.enabled (MemoryWidthReference.check false) choices ph st.
Proof.
 have /andP[A /andP[B _]]:=gates.
 exact (transfer 81 82 10103%num _ _ _ _ A B).
Qed.
End Edge.
Print Assumptions address.
Print Assumptions data.
End MemoryPayloadGate.
