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
From NutFixed Require Import MemoryPayloadFlags MemoryPayloadOctet MemoryPayloadHeight MemoryPayloadLeaves EventReplayIFlags.
Module EventReplayILevel.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryPayloadHeight MemoryPayloadCandidate MemoryPayloadOctet MemoryPayloadFlags.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition route:=
 [&& test 65784%num 75801%num 75802%num 75800%num 75799%num 75798%num 75796%num,
 test 65789%num 65793%num 65795%num 75823%num 75822%num 75821%num 75819%num,
 test 65802%num 65806%num 65808%num 75842%num 75841%num 75840%num 75820%num,
 hit 75797%num (bin Bcat (atv 75820%num) (atv 75819%num)) &
 hit 75795%num (bin Bcat (atv 75797%num) (atv 75796%num))].
Definition next:=
 [&& hit 65802%num (num 1 [::true]),
 MemoryPayloadLeaves.pass 65802%num 65806%num 65808%num 75839%num 75838%num 75837%num 65789%num &
 MemoryPayloadLeaves.pass 65789%num 65793%num 65795%num 75818%num 75817%num 75816%num 65784%num].
Definition lookup:=let h:=atv 75795%num in
 [&& hit 75791%num (bin (Bcomp Beq) (num 1 [::true]) h),
 hit 75793%num (bin (Bcomp Beq) (num 2 [::false;true]) h) &
 hit 75794%num (bin (Bcomp Beq) (num 3 [::false;false;true]) h)].
Definition depth:=
 [&& hit 75792%num (gate (atv 75794%num) (num 2 [::false;true]) (num 2 [::true;true])),
 hit 75790%num (gate (atv 75793%num) (num 1 [::true]) (atv 75792%num)) &
 hit 65764%num (gate (atv 75791%num) blank (atv 75790%num))].
Lemma table:[&&route,lookup,depth & next].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition observed s:=height (kept s 65784%num 75801%num 75802%num)
 (kept s 65789%num 65793%num 65795%num) (kept s 65802%num 65806%num 65808%num).
Definition level s:=MemoryPayloadLeaves.walk (Store.acc 11605%num s) (Store.acc 11604%num s) (Store.acc 11603%num s).
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma combine a b c:lookup ->depth ->
 TE.vtyp 75795%num te=Fuint 3 ->
 Store.acc 75795%num s=[::a;b;c] ->
 TE.vtyp 65764%num te=Fuint 2 /\ Store.acc 65764%num s=height a b c.
Proof.
 move=> /andP[A /andP[B C0]] /andP[D /andP[E G]] Ty Value.
 have [T110 V110]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V110.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T110,V110.
 rewrite Ty Value in V110.
 change (TE.vtyp 75791%num te=Fuint 1) in T110.
 have [T112 V112]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V112.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T112,V112.
 rewrite Ty Value in V112.
 change (TE.vtyp 75793%num te=Fuint 1) in T112.
 have [T113 V113]:=ForwardNodes.CSRRead.read snap _ _ C0 Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref !value_literal in V113.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T113,V113.
 rewrite Ty Value in V113.
 change (TE.vtyp 75794%num te=Fuint 1) in T113.
 have [T111 V111]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V111.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T111,V111.
 change (TE.vtyp 75792%num te=Fuint 2) in T111.
 have [T109 V109]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V109.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T109,V109.
 rewrite T111 in T109 V109.
 change (TE.vtyp 75790%num te=Fuint 2) in T109.
 have [T55 V55]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in V55.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T55,V55.
 rewrite T109 in T55 V55.
 change (TE.vtyp 65764%num te=Fuint 2) in T55.
 split;first exact T55. rewrite V55 V109 V111 V110 V112 V113. by destruct a,b,c.
Qed.
Lemma snapshot:TE.vtyp 65764%num te=Fuint 2 /\ Store.acc 65764%num s=observed s.
Proof.
 have /andP[/andP[A /andP[B /andP[C0 /andP[E G]]]] /andP[L /andP[D _]]]:=table.
 have [TA VA]:=MemoryPayloadHeight.branch snap _ _ _ _ _ _ _ A.
 have [TB VB]:=MemoryPayloadHeight.branch snap _ _ _ _ _ _ _ B.
 have [TC VC]:=MemoryPayloadHeight.branch snap _ _ _ _ _ _ _ C0.
 have [T116 V116]:=ForwardNodes.CSRRead.read snap _ _ E Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V116.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T116,V116.
 rewrite TC TB in T116 V116. change (TE.vtyp 75797%num te=Fuint 2) in T116.
 have [T114 V114]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /bin /ForwardNodes.CSRRead.ref LoExpressionFacts.value_binary !value_ref in V114.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in T114,V114.
 rewrite T116 TA in T114 V114. change (TE.vtyp 75795%num te=Fuint 3) in T114.
 unfold observed. refine (combine _ _ _ L D T114 _).
 by rewrite V114 V116 VC VB VA.
Qed.
Theorem actual:TE.vtyp 65764%num te=Fuint 2 /\ Store.acc 65764%num s=level s.
Proof.
 have [Ty Value]:=snapshot. split;first exact Ty.
 have /andP[_ /andP[_ /andP[_ /andP[A /andP[B D]]]]]:=table.
 have [_ VA]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 have Top:enabled s 65802%num=true by rewrite /enabled VA.
 have Mid:=MemoryPayloadLeaves.branch snap _ _ _ _ _ _ _ B.
 have Last:=MemoryPayloadLeaves.branch snap _ _ _ _ _ _ _ D.
 have [[BX FX] [[BY FY] [BZ FZ]]]:=EventReplayIFlags.actual snap.
 rewrite Value /observed /kept Last /MemoryPayloadLeaves.advance Mid /MemoryPayloadLeaves.advance Top.
 rewrite BX FX BY FY BZ FZ /level /MemoryPayloadLeaves.walk /MemoryPayloadLeaves.through /MemoryPayloadLeaves.leaf.
 by case:(bad (octet (Store.acc 11605%num s)));case:(found (octet (Store.acc 11605%num s)));
    case:(bad (octet (Store.acc 11604%num s)));case:(found (octet (Store.acc 11604%num s)));
    case:(bad (octet (Store.acc 11603%num s)));case:(found (octet (Store.acc 11603%num s))).
Qed.
End Current.
Print Assumptions actual.
End EventReplayILevel.
