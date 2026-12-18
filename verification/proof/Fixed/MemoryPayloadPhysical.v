From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
From NutFixed Require Import MemoryDataAddressReference MemoryDataAddress MemoryDataAddressRoute.
From NutFixed Require Import ForwardNodes MemoryPayloadAddress.
From NutFixed Require Import MemoryPayloadBlend.
Module MemoryPayloadPhysical.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition cut hi lo x:=@Eprim_unop VarOrder.T (Uextr hi lo) (atv x).
Definition merge r:=
 let n:=off r in
 [&& hit (n 69%num) (cut 53 10 (n 70%num)),
     hit (n 68%num) (atv (n 69%num)),
     hit (n 67%num) (cut 11 0 (raw r)),
     hit (n 60%num) (bin Bcat (atv (n 68%num)) (atv (n 67%num))),
     hit (n 59%num) (@Eprim_unop VarOrder.T Unot (atv (n 61%num))),
     hit (n 51%num) (bin Band (atv (n 60%num)) (atv (n 59%num))),
     hit (n 50%num) (bin Band (atv (raw r)) (atv (n 52%num))) &
     hit (n 49%num) (bin Bor (atv (n 51%num)) (atv (n 50%num)))].
Lemma table:all merge (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition op w k a b x y:=C.fit (Fuint w) (LoFirrtl.ebinop_op k (Fuint a) (Fuint b) x y).
Definition physical level pte va:=
 let m:=mask level in
 let page:=op 56 Bcat 44 12 (extract 53 10 pte) (extract 11 0 va) in
 op 64 Bor 56 64 (op 56 Band 56 44 page (C.fit (Fuint 44) (invB m))) (op 64 Band 64 44 va m).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma operands xs fallback r:
 (forall v,List.In v (tree xs fallback) ->List.In v cone) ->
 (forall v,List.In v (fields xs) ->List.In v Types.targets) ->
 List.In r xs -> TE.vtyp (raw r) te=Fuint 64 /\ Store.acc (raw r) s=MemoryPayloadAddress.operands r s.
Proof.
 elim:xs=>[|a xs IH] A B In;first contradiction.
 case:In=>[Eq|In].
 - subst a. exact (addition snap r (A _ ltac:(do 4 right;by left)) (A _ ltac:(do 3 right;by left))
      (Types.typed snap _ (B _ ltac:(by left)))).
 exact (IH ltac:(move=> v M;apply A;do 5 right;exact M) ltac:(move=> v M;apply B;do 3 right;exact M) In).
Qed.
Lemma raw_value r:List.In r (st++ld) ->
 TE.vtyp (raw r) te=Fuint 64 /\ Store.acc (raw r) s=MemoryPayloadAddress.operands r s.
Proof.
 move=> Mem. have [In|In]:=List.in_app_or st ld r Mem.
 - exact (operands st 41159%num r ltac:(move=> v H;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by left) In).
 exact (operands ld 41156%num r ltac:(move=> v H;apply List.in_or_app;right;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by right) In).
Qed.
Theorem output r:List.In r (st++ld) ->
 TE.vtyp (off r 55%num) te=Fuint 2 ->size (Store.acc (off r 55%num) s) = 2 ->
 TE.vtyp (off r 49%num) te=Fuint 64 /\ Store.acc (off r 49%num) s=
 physical (Store.acc (off r 55%num) s) (Store.acc (off r 70%num) s) (MemoryPayloadAddress.operands r s).
Proof.
 move=> In Ty Width.
 have [TR VR]:=raw_value r In.
 have /andP[P Q]:=N.all_list_member _ _ _ _ MemoryPayloadBlend.table In.
 have [TM VM]:=evaluated snap _ _ _ _ _ _ _ P Ty Width.
 have [TN VN]:=evaluated snap _ _ _ _ _ _ _ Q Ty Width.
 have /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H /andP[I J]]]]]]]:=N.all_list_member _ _ _ _ table In.
 have [T69 V69]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T69,V69.
 change (TE.vtyp (off r 69%num) te=Fuint 44) in T69.
 have [T68 V68]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V68.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T68,V68.
 rewrite T69 in T68 V68.
 change (TE.vtyp (off r 68%num) te=Fuint 44) in T68.
 have [T67 V67]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T67,V67.
 change (TE.vtyp (off r 67%num) te=Fuint 12) in T67.
 have [T60 V60]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V60.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T60,V60.
 rewrite T68 T67 in T60 V60.
 change (TE.vtyp (off r 60%num) te=Fuint 56) in T60.
 have [T59 V59]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T59,V59.
 rewrite TN in T59 V59.
 change (TE.vtyp (off r 59%num) te=Fuint 44) in T59.
 have [T51 V51]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V51.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T51,V51.
 rewrite T60 T59 in T51 V51.
 change (TE.vtyp (off r 51%num) te=Fuint 56) in T51.
 have [T50 V50]:=ForwardNodes.CSRRead.read snap _ _ I Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V50.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T50,V50.
 rewrite TR TM in T50 V50.
 change (TE.vtyp (off r 50%num) te=Fuint 64) in T50.
 have [T49 V49]:=ForwardNodes.CSRRead.read snap _ _ J Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V49.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T49,V49.
 rewrite T51 T50 in T49 V49.
 change (TE.vtyp (off r 49%num) te=Fuint 64) in T49.
 change (Store.acc (off r 69%num) s=C.fit (Fuint 44) (extract 53 10 (Store.acc (off r 70%num) s))) in V69.
 change (Store.acc (off r 67%num) s=C.fit (Fuint 12) (extract 11 0 (Store.acc (raw r) s))) in V67.
 change (Store.acc (off r 59%num) s=C.fit (Fuint 44) (invB (Store.acc (off r 61%num) s))) in V59.
 split;first exact T49.
 rewrite V49 V51 V50 V60 V59 V68 V69 V67 VN VM VR fit_idempotent.
 rewrite (fit_at_width _ _ (size_extract 53 10 _)) (fit_at_width _ _ (size_extract 11 0 _)).
 reflexivity.
Qed.
End Runtime.
Print Assumptions output.
End MemoryPayloadPhysical.
