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
From NutFixed Require Import MemoryPayloadRepack.
From NutFixed Require Import MemoryPayloadCandidate.
Module MemoryPayloadHeight.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadDestination MemoryPayloadCandidate.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition test allow deny leaf c b a dst:=
 [&& hit c (gate (atv leaf) (num 1 [::true]) blank),
 hit b (gate (atv deny) blank (atv c)),
 hit a (gate (atv allow) (atv b) blank) &
 hit dst (atv a)].
Definition lane r i:=let special:=translated r==62688%num in
 port r (if special then BinNat.N.add i (if BinNat.N.leb 152%num i then 2%num else 1%num) else i).
Definition route r:=let p:=port r in let n:=off r in let j:=lane r in
 [&& test (n 162%num) (p 69%num) (p 71%num) (p 119%num) (p 118%num) (p 117%num) (p 115%num),
 test (n 166%num) (n 169%num) (n 171%num) (j 139%num) (j 138%num) (j 137%num) (j 135%num),
 test (n 178%num) (n 181%num) (n 183%num) (j 157%num) (j 156%num) (j 155%num) (j 136%num),
 hit (p 116%num) (bin Bcat (atv (j 136%num)) (atv (j 135%num))) &
 hit (p 114%num) (bin Bcat (atv (p 116%num)) (atv (p 115%num)))].
Definition lookup r:=let p:=port r in let h:=atv (p 114%num) in
 [&& hit (p 110%num) (bin (Bcomp Beq) (num 1 [::true]) h),
 hit (p 112%num) (bin (Bcomp Beq) (num 2 [::false;true]) h) &
 hit (p 113%num) (bin (Bcomp Beq) (num 3 [::false;false;true]) h)].
Lemma table:all (fun r=>route r && lookup r) (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition height (a b c:bool):=
 if a then (if b || c then from_nat 2 3 else from_nat 2 0)
 else if b then (if c then from_nat 2 3 else from_nat 2 1)
 else if c then from_nat 2 2 else from_nat 2 3.
Definition observed r s:=let p:=port r in let n:=off r in
 height (kept s (n 162%num) (p 69%num) (p 71%num)) (kept s (n 166%num) (n 169%num) (n 171%num))
        (kept s (n 178%num) (n 181%num) (n 183%num)).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma branch allow deny leaf c b a dst:test allow deny leaf c b a dst ->
 TE.vtyp dst te=Fuint 1 /\ Store.acc dst s=[::kept s allow deny leaf].
Proof.
 move=> /andP[D /andP[E /andP[G H]]].
 have [TC VC]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VC.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TC,VC.
 change (TE.vtyp c te=Fuint 1) in TC.
 have [TB VB]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VB.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TB,VB.
 rewrite TC in TB VB.
 change (TE.vtyp b te=Fuint 1) in TB.
 have [TA VA]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VA.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TA,VA.
 rewrite TB in TA VA.
 change (TE.vtyp a te=Fuint 1) in TA.
 have [TO VO]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VO.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TO,VO.
 rewrite TA in TO VO.
 change (TE.vtyp dst te=Fuint 1) in TO.
 split;first exact TO.
 rewrite /kept /enabled VO VA VB VC.
 by case:(is_zero (Store.acc allow s));case:(is_zero (Store.acc deny s));case:(is_zero (Store.acc leaf s)).
Qed.
Lemma combine r a b c:lookup r ->depth r ->
 TE.vtyp (port r 114%num) te=Fuint 3 ->
 Store.acc (port r 114%num) s=[::a;b;c] ->
 Store.acc (off r 55%num) s=height a b c.
Proof.
 move=> /andP[A /andP[B C0]] /andP[D /andP[E G]] Ty Value.
 have [T110 V110]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V110.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T110,V110.
 rewrite Ty Value in V110.
 change (TE.vtyp (port r 110%num) te=Fuint 1) in T110.
 have [T112 V112]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V112.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T112,V112.
 rewrite Ty Value in V112.
 change (TE.vtyp (port r 112%num) te=Fuint 1) in T112.
 have [T113 V113]:=ForwardNodes.CSRRead.read snap _ _ C0 Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V113.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T113,V113.
 rewrite Ty Value in V113.
 change (TE.vtyp (port r 113%num) te=Fuint 1) in T113.
 have [T111 V111]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V111.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T111,V111.
 change (TE.vtyp (port r 111%num) te=Fuint 2) in T111.
 have [T109 V109]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V109.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T109,V109.
 rewrite T111 in T109 V109.
 change (TE.vtyp (port r 109%num) te=Fuint 2) in T109.
 have [T55 V55]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V55.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T55,V55.
 rewrite T109 in T55 V55.
 change (TE.vtyp (off r 55%num) te=Fuint 2) in T55.
 rewrite V55 V109 V111 V110 V112 V113. by destruct a,b,c.
Qed.
Theorem actual r:List.In r (st++ld) ->Store.acc (off r 55%num) s=observed r s.
Proof.
 move=> In.
 have /andP[/andP[D _] _]:=N.all_list_member _ _ _ _ MemoryPayloadDestination.table In.
 have /andP[/andP[A /andP[B /andP[C0 /andP[E G]]]] L]:=N.all_list_member _ _ _ _ table In.
 have [TA VA]:=branch _ _ _ _ _ _ _ A.
 have [TB VB]:=branch _ _ _ _ _ _ _ B.
 have [TC VC]:=branch _ _ _ _ _ _ _ C0.
 have [T116 V116]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V116.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T116,V116.
 rewrite TC TB in T116 V116. change (TE.vtyp (port r 116%num) te=Fuint 2) in T116.
 have [T114 V114]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V114.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T114,V114.
 rewrite T116 TA in T114 V114. change (TE.vtyp (port r 114%num) te=Fuint 3) in T114.
 unfold observed. refine (combine _ _ _ _ L D T114 _).
 by rewrite V114 V116 VC VB VA.
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadHeight.
