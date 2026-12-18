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
From NutFixed Require Import MemoryPayloadPhysical MemoryPayloadDestination.
Module MemoryPayloadRepack.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadPhysical MemoryPayloadDestination.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition parts x top page mid flags a b c d upper lower dst:=
 [&& hit top (cut 63 54 x), hit page (cut 53 10 x), hit mid (cut 9 8 x), hit flags (cut 7 0 x),
 hit a (atv top), hit b (atv page), hit c (atv mid), hit d (atv flags),
 hit upper (bin Bcat (atv a) (atv b)), hit lower (bin Bcat (atv c) (atv d)) &
 hit dst (bin Bcat (atv upper) (atv lower))].
Definition lanes r:=let p:=port r in let n:=off r in let special:=translated r==62688%num in
 [&& parts (p 77%num) (p 81%num) (p 80%num) (p 76%num) (p 131%num)
    (p 79%num) (p 78%num) (p 75%num) (p 74%num) (p 73%num) (p 72%num) (p 70%num),
 parts (p 91%num) (p 94%num) (p 93%num) (p 90%num) (p (if special then 152%num else 151%num))
    (p 92%num) (n 175%num) (p 89%num) (p 88%num) (p 87%num) (p 86%num) (p 85%num) &
 parts (p 104%num) (p 107%num) (p 106%num) (p 103%num) (p (if special then 171%num else 169%num))
    (p 105%num) (n 187%num) (p 102%num) (p 101%num) (p 100%num) (p 99%num) (p 98%num)].
Lemma table:all lanes (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition combine x:=op 64 Bcat 54 10
 (op 54 Bcat 10 44 (extract 63 54 x) (extract 53 10 x))
 (op 10 Bcat 2 8 (extract 9 8 x) (extract 7 0 x)).
Lemma assembled x:size x=64 ->combine x=x.
Proof.
 do 64 (destruct x as [|? x];first discriminate).
 destruct x;[reflexivity|discriminate].
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma joined x top page mid flags a b c d upper lower dst:
 parts x top page mid flags a b c d upper lower dst ->size (Store.acc x s)=64 ->
 TE.vtyp dst te=Fuint 64 /\ Store.acc dst s=Store.acc x s.
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H /andP[I /andP[J /andP[K /andP[L M]]]]]]]]]] Width.
 have [T0 V0]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T0,V0.
 change (TE.vtyp top te=Fuint 10) in T0.
 change (Store.acc top s=C.fit (Fuint 10) (extract 63 54 (Store.acc x s))) in V0.
 have [T1 V1]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T1,V1.
 change (TE.vtyp page te=Fuint 44) in T1.
 change (Store.acc page s=C.fit (Fuint 44) (extract 53 10 (Store.acc x s))) in V1.
 have [T2 V2]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T2,V2.
 change (TE.vtyp mid te=Fuint 2) in T2.
 change (Store.acc mid s=C.fit (Fuint 2) (extract 9 8 (Store.acc x s))) in V2.
 have [T3 V3]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T3,V3.
 change (TE.vtyp flags te=Fuint 8) in T3.
 change (Store.acc flags s=C.fit (Fuint 8) (extract 7 0 (Store.acc x s))) in V3.
 have [T4 V4]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V4.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T4,V4.
 rewrite T0 in T4 V4.
 change (TE.vtyp a te=Fuint 10) in T4.
 have [T5 V5]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V5.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T5,V5.
 rewrite T1 in T5 V5.
 change (TE.vtyp b te=Fuint 44) in T5.
 have [T6 V6]:=ForwardNodes.CSRRead.read snap _ _ I Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V6.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T6,V6.
 rewrite T2 in T6 V6.
 change (TE.vtyp c te=Fuint 2) in T6.
 have [T7 V7]:=ForwardNodes.CSRRead.read snap _ _ J Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V7.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T7,V7.
 rewrite T3 in T7 V7.
 change (TE.vtyp d te=Fuint 8) in T7.
 have [T8 V8]:=ForwardNodes.CSRRead.read snap _ _ K Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V8.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T8,V8.
 rewrite T4 T5 in T8 V8.
 change (TE.vtyp upper te=Fuint 54) in T8.
 have [T9 V9]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V9.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T9,V9.
 rewrite T6 T7 in T9 V9.
 change (TE.vtyp lower te=Fuint 10) in T9.
 have [T10 V10]:=ForwardNodes.CSRRead.read snap _ _ M Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V10.
 cbn [bin cut ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T10,V10.
 rewrite T8 T9 in T10 V10.
 change (TE.vtyp dst te=Fuint 64) in T10.
 split;first exact T10.
 rewrite V10 V9 V8 V7 V6 V5 V4 V3 V2 V1 V0 !fit_idempotent.
 rewrite (fit_at_width _ _ (size_extract 63 54 _)) (fit_at_width _ _ (size_extract 53 10 _))
         (fit_at_width _ _ (size_extract 9 8 _)) (fit_at_width _ _ (size_extract 7 0 _)).
 exact (assembled _ Width).
Qed.
End Runtime.
Print Assumptions joined.
End MemoryPayloadRepack.
