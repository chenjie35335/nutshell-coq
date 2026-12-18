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
From NutFixed Require Import MemoryPayloadPhysical.
Module MemoryPayloadDestination.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition status r:=
 if translated r==52671%num then 72107%num else
 if translated r==53348%num then 71912%num else
 if translated r==56385%num then 71684%num else
 if translated r==57105%num then 71489%num else
 if translated r==58875%num then 71293%num else
 if translated r==62166%num then 71097%num else
 if translated r==62429%num then 70901%num else
 if translated r==62688%num then 70702%num else
 if translated r==53081%num then 74643%num else
 if translated r==53754%num then 74448%num else
 if translated r==56838%num then 74220%num else
 if translated r==57510%num then 74025%num else
 if translated r==59276%num then 73548%num else
 if translated r==59676%num then 73352%num else
 if translated r==63088%num then 73156%num else
 if translated r==63488%num then 72960%num else
 if translated r==63891%num then 72764%num else
 if translated r==64294%num then 72568%num else
 if translated r==64681%num then 72372%num else
 0%num.
Definition port r k:=BinNat.N.add (status r) k.
Definition depth r:=
 let p:=port r in
 [&& hit (p 111%num) (gate (atv (p 113%num)) (num 2 [::false;true]) (num 2 [::true;true])),
 hit (p 109%num) (gate (atv (p 112%num)) (num 1 [::true]) (atv (p 111%num))) &
 hit (off r 55%num) (gate (atv (p 110%num)) blank (atv (p 109%num)))].
Definition accepted r:=
 let n:=off r in let p:=port r in
 [&& hit (p 3%num) (gate (atv (n 45%num)) blank (num 1 [::true])),
 hit (p 2%num) (gate (atv (n 39%num)) (atv (p 3%num)) blank),
 hit (p 1%num) (gate (atv (n 33%num)) (atv (p 2%num)) blank),
 hit (p 0%num) (gate (atv (n 18%num)) (atv (p 1%num)) blank) &
 hit (n 14%num) (atv (p 0%num))].
Definition path r:=
 let n:=off r in
 [&& hit (n 43%num) (gate (atv (n 45%num)) blank (atv (n 49%num))),
 hit (n 37%num) (gate (atv (n 39%num)) (atv (n 43%num)) blank),
 hit (n 22%num) (gate (atv (n 33%num)) (atv (n 37%num)) blank),
 hit (n 16%num) (gate (atv (n 18%num)) (atv (n 22%num)) blank),
 hit (n 15%num) (atv (n 16%num)) &
 hit (translated r) (gate (atv (n 14%num)) (atv (n 15%num)) (atv (raw r)))].
Lemma table:all (fun r=>depth r && accepted r && path r) (st++ld).
Proof. vm_compute;reflexivity. Qed.
Definition pair r:=
 [&& hit (off r 70%num) (atv (off r 71%num)),
 hit (off r 71%num) (atv (off r 72%num)),
 hit (off r 157%num) (atv (port r 8%num)) &
 hit (port r 8%num) (atv (off r 72%num))].
Lemma twins:all pair (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition success r s:=let n:=off r in
 [&& enabled s (n 18%num),enabled s (n 33%num),enabled s (n 39%num) & ~~enabled s (n 45%num)].
Definition page r s:=MemoryPayloadPhysical.physical (Store.acc (off r 55%num) s)
 (Store.acc (off r 70%num) s) (MemoryPayloadAddress.operands r s).
Definition requirement r s:Prop:=
 if is_zero (Store.acc (translation r) s) then MemoryCanonicalAddress39.canonical (MemoryPayloadAddress.operands r s)
 else MemoryPayloadAddress.report (MemoryPayloadAddress.operands r s)=
   (if success r s then page r s else MemoryPayloadAddress.operands r s).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma level r:depth r ->TE.vtyp (off r 55%num) te=Fuint 2 /\ size (Store.acc (off r 55%num) s) = 2.
Proof.
 move=> /andP[A /andP[B D]].
 have [T111 V111]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T111,V111.
 change (TE.vtyp (port r 111%num) te=Fuint 2) in T111.
 have [T109 V109]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T109,V109.
 rewrite T111 in T109 V109.
 change (TE.vtyp (port r 109%num) te=Fuint 2) in T109.
 have [T55 V55]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T55,V55.
 rewrite T109 in T55 V55.
 change (TE.vtyp (off r 55%num) te=Fuint 2) in T55.
 split;first exact T55.
 by rewrite V55 fit_uint_low size_low.
Qed.
Lemma permit r:accepted r -> enabled s (off r 14%num)=success r s.
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E G]]]].
 have [T3 V3]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V3.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T3,V3.
 change (TE.vtyp (port r 3%num) te=Fuint 1) in T3.
 have [T2 V2]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V2.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T2,V2.
 rewrite T3 in T2 V2.
 change (TE.vtyp (port r 2%num) te=Fuint 1) in T2.
 have [T1 V1]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V1.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T1,V1.
 rewrite T2 in T1 V1.
 change (TE.vtyp (port r 1%num) te=Fuint 1) in T1.
 have [T0 V0]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V0.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T0,V0.
 rewrite T1 in T0 V0.
 change (TE.vtyp (port r 0%num) te=Fuint 1) in T0.
 have [T14 V14]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V14.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T14,V14.
 rewrite T0 in T14 V14.
 change (TE.vtyp (off r 14%num) te=Fuint 1) in T14.
 rewrite /success /enabled V14 V0 V1 V2 V3.
 by case:(is_zero (Store.acc (off r 18%num) s));case:(is_zero (Store.acc (off r 33%num) s));
    case:(is_zero (Store.acc (off r 39%num) s));case:(is_zero (Store.acc (off r 45%num) s)).
Qed.
Lemma same_entry r:List.In r (st++ld) ->
 Store.acc (off r 70%num) s=Store.acc (off r 157%num) s.
Proof.
 move=> In. have /andP[A /andP[B /andP[D E]]]:=N.all_list_member _ _ _ _ twins In.
 have [_ VA]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 have [TB VB]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 have [_ VD]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 have [TE VE]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref !value_ref in VA VB VD VE.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in VA,VB,VD,VE,TB,TE.
 by rewrite VA VD TB TE VB VE.
Qed.
Lemma selected r:List.In r (st++ld) ->enabled s (off r 14%num)=success r s.
Proof.
 move=> In. have /andP[/andP[_ P] _]:=N.all_list_member _ _ _ _ table In.
 exact (permit _ P).
Qed.
Lemma forwarded r:List.In r (st++ld) ->
 C.fit (Fuint 64) (Store.acc (translated r) s)=
   (if success r s then page r s else MemoryPayloadAddress.operands r s).
Proof.
 move=> In.
 have /andP[/andP[D P] H]:=N.all_list_member _ _ _ _ table In.
 have [Ty Width]:=level r D.
 have [T49 V49]:=MemoryPayloadPhysical.output snap r In Ty Width.
 have [TR VR]:=MemoryPayloadPhysical.raw_value snap r In.
 have On:=permit r P.
 have /andP[A /andP[B /andP[L /andP[E /andP[G J]]]]]:=H.
 have [T43 V43]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V43.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T43,V43.
 rewrite T49 in T43 V43.
 change (TE.vtyp (off r 43%num) te=Fuint 64) in T43.
 have [T37 V37]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V37.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T37,V37.
 rewrite T43 in T37 V37.
 change (TE.vtyp (off r 37%num) te=Fuint 64) in T37.
 have [T22 V22]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V22.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T22,V22.
 rewrite T37 in T22 V22.
 change (TE.vtyp (off r 22%num) te=Fuint 64) in T22.
 have [T16 V16]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V16.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T16,V16.
 rewrite T22 in T16 V16.
 change (TE.vtyp (off r 16%num) te=Fuint 64) in T16.
 have [T15 V15]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in V15.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T15,V15.
 rewrite T16 in T15 V15.
 change (TE.vtyp (off r 15%num) te=Fuint 64) in T15.
 have [_ V]:=ForwardNodes.CSRRead.read snap _ _ J Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref in V.
 cbn [gate ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in V.
 rewrite T15 TR in V.
 rewrite V. rewrite /enabled in On. rewrite On VR.
 case Good:(success r s).
 - have /and4P[Top Found Rights /negP Aligned]:=Good.
   have Fit:is_zero (Store.acc (off r 45%num) s)=true.
   { case Z:(is_zero _);first reflexivity. exfalso. apply Aligned. by rewrite /enabled Z. }
   rewrite /enabled in Top Found Rights.
   rewrite V15 V16 V22 V37 V43 Top Found Rights Fit V49 /page.
   change (C.fit (Fuint 64) (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (C.fit (Fuint 64)
    (zext 0 (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (zext 0 (page r s))))))))))))=page r s).
   by rewrite !zext0 /page /MemoryPayloadPhysical.physical /MemoryPayloadPhysical.op !fit_idempotent.
 change (C.fit (Fuint 64) (C.fit (Fuint 64) (zext 0 (MemoryPayloadAddress.operands r s)))=MemoryPayloadAddress.operands r s).
 by rewrite zext0 /MemoryPayloadAddress.operands /effective !fit_idempotent.
Qed.
Theorem comparable r:List.In r (st++ld) ->
 (MemoryPayloadAddress.comparable r s <-> requirement r s).
Proof. move=> In. by rewrite /MemoryPayloadAddress.comparable /requirement (forwarded _ In). Qed.
End Runtime.
Print Assumptions comparable.
End MemoryPayloadDestination.
