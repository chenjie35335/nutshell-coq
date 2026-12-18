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
From NutFixed Require Import MemoryPayloadHeight MemoryPayloadPick EventReplayIFlags EventReplayILevel.
Module EventReplayIPick.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryPayloadRepack MemoryPayloadCandidate MemoryPayloadPick.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Definition mux:=let h:=atv 65764%num in
 [&& hit 75744%num (@Evalidif VarOrder.T (bin (Bcomp Beq) blank h) (atv 75746%num)),
 hit 75742%num (gate (bin (Bcomp Beq) (num 1 [::true]) h) (atv 75745%num) (atv 75744%num)) &
 hit 65781%num (gate (bin (Bcomp Beq) (num 2 [::false;true]) h) (atv 75743%num) (atv 75742%num))].
Definition taps source via x raw allow a dst:=
 [&& hit via (atv source),hit x (atv via),hit a (gate (atv allow) (atv raw) blank) & hit dst (atv a)].
Lemma table:
 [&& parts 75754%num 75758%num 75757%num 75753%num 75814%num 75756%num 75755%num 75752%num 75751%num 75750%num 75749%num 75748%num,
 parts 75766%num 75769%num 75768%num 75765%num 75835%num 75767%num 65799%num 75764%num 75763%num 75762%num 75761%num 75760%num,
 parts 75777%num 75780%num 75779%num 75776%num 75854%num 75778%num 65812%num 75775%num 75774%num 75773%num 75772%num 75771%num,
 taps 11603%num 75815%num 75754%num 75748%num 65784%num 75747%num 75746%num,
 taps 11604%num 75836%num 75766%num 75760%num 65789%num 75759%num 75745%num,
 taps 11605%num 75855%num 75777%num 75771%num 65802%num 75770%num 75743%num & mux].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Definition take s allow q:=if enabled s allow then C.fit (Fuint 64) q else zeros 64.
Lemma settled s a q:C.fit (Fuint 64) (take s a q)=take s a q.
Proof. rewrite /take. case:(enabled _ _);first by rewrite fit_idempotent. reflexivity. Qed.
Definition entry s:=picked (Store.acc 65764%num s)
 (take s 65784%num (Store.acc 11603%num s))
 (take s 65789%num (Store.acc 11604%num s))
 (take s 65802%num (Store.acc 11605%num s)).
Definition pte s:=C.fit (Fuint 64) (picked (EventReplayILevel.level s)
 (Store.acc 11603%num s) (Store.acc 11604%num s) (Store.acc 11605%num s)).
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma gated source via x raw allow a dst:
 taps source via x raw allow a dst ->check_wire S.table S.base source 64 ->
 (size (Store.acc x s)=64 -> TE.vtyp raw te=Fuint 64 /\ Store.acc raw s=Store.acc x s) ->
 TE.vtyp dst te=Fuint 64 /\ Store.acc dst s=take s allow (Store.acc source s).
Proof.
 move=> /andP[A /andP[B /andP[G H]]] W Pack.
 have TS:=wire snap _ _ W.
 have [TV VV]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VV.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TV,VV.
 rewrite TS in TV VV.
 have [TX VX]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VX.
 cbn [ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TX,VX.
 rewrite TV in TX VX.
 have [TR VR]:=Pack ltac:(by rewrite VX fit_uint_low size_low).
 have [TA VA]:=ForwardNodes.CSRRead.read snap _ _ G Logic.eq_refl.
 rewrite /gate /ForwardNodes.CSRRead.ref value_mux !value_ref !value_literal in VA.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TA,VA.
 rewrite TR in TA VA.
 change (TE.vtyp a te=Fuint 64) in TA.
 have [TO VO]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in VO.
 cbn [gate blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TO,VO.
 rewrite TA in TO VO.
 change (TE.vtyp dst te=Fuint 64) in TO.
 split;first exact TO.
 rewrite /take /enabled VO VA VR VX VV.
 case:(is_zero (Store.acc allow s));first reflexivity.
 change (C.fit (Fuint 64) (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc source s)))))=
   C.fit (Fuint 64) (Store.acc source s)).
 by rewrite zext0 !fit_idempotent.
Qed.
Lemma selected:Store.acc 65764%num s<>from_nat 2 3 ->
 TE.vtyp 65781%num te=Fuint 64 /\ Store.acc 65781%num s=entry s.
Proof.
 move=> Valid.
 have [TH V]:=EventReplayILevel.snapshot snap.
 have Width:size (Store.acc 65764%num s) = 2.
 { rewrite V /EventReplayILevel.observed /MemoryPayloadHeight.height.
   case:(kept _ _ _ _);case:(kept _ _ _ _);case:(kept _ _ _ _);reflexivity. }
 have /andP[P /andP[Q /andP[R0 /andP[A /andP[B /andP[C0 /andP[J /andP[K L]]]]]]]]:=table.
 have /andP[X /andP[Y Z]]:=EventReplayIFlags.widths.
 have [T0 V0]:=gated _ _ _ _ _ _ _ A X (joined snap _ _ _ _ _ _ _ _ _ _ _ _ P).
 have [T1 V1]:=gated _ _ _ _ _ _ _ B Y (joined snap _ _ _ _ _ _ _ _ _ _ _ _ Q).
 have [T2 V2]:=gated _ _ _ _ _ _ _ C0 Z (joined snap _ _ _ _ _ _ _ _ _ _ _ _ R0).

 have [TJ [word [Eval Eq]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ J).
 cbn [LoFirrtl.type_of_fexpr ForwardNodes.CSRRead.ref] in TJ,Eq. rewrite T0 in TJ Eq.
 have [TK VK]:=ForwardNodes.CSRRead.read snap _ _ K Logic.eq_refl.
 rewrite /gate /bin /ForwardNodes.CSRRead.ref value_mux LoExpressionFacts.value_binary !value_ref !value_literal in VK.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TK,VK.
 rewrite T1 TJ in TK VK. rewrite TH in VK.
 change (TE.vtyp 75742%num te=Fuint 64) in TK.
 have [TL VL]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /gate /bin /ForwardNodes.CSRRead.ref value_mux LoExpressionFacts.value_binary !value_ref !value_literal in VL.
 cbn [gate bin blank num ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TL,VL.
 rewrite T2 TK in TL VL. rewrite TH in VL.
 split;first exact TL.
 cbn [F.formal_value F.formal_value_at LoFirrtl.type_of_fexpr ForwardNodes.CSRRead.ref bin blank num] in Eval.
 rewrite TH in Eval.
 rewrite /entry VL VK V2 V1 Eq.
 have [H|[H|H]]:=two _ Width Valid;rewrite H in Eval |- *.
 - change (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (zext 0
      (take s 65789%num (Store.acc 11604%num s)))))=
      take s 65789%num (Store.acc 11604%num s)).
   by rewrite !zext0 !settled.
 - change (C.fit (Fuint 64) (zext 0
      (take s 65802%num (Store.acc 11605%num s)))=
      take s 65802%num (Store.acc 11605%num s)).
   by rewrite zext0 settled.
 change (Some (Store.acc 75746%num s)=Some word) in Eval.
 rewrite -(Some_inj Eval) V0.
 change (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64)
   (take s 65784%num (Store.acc 11603%num s))))))=
   take s 65784%num (Store.acc 11603%num s)).
 by rewrite !zext0 !settled.
Qed.
Lemma clean a b c x y z u v w:
 let level:=MemoryPayloadHeight.height (a && x) (b && y) (c && z) in
 level<>from_nat 2 3 ->
 picked level (if a then C.fit (Fuint 64) u else zeros 64)
 (if b then C.fit (Fuint 64) v else zeros 64) (if c then C.fit (Fuint 64) w else zeros 64)=
 C.fit (Fuint 64) (picked level u v w).
Proof. destruct a,b,c,x,y,z;cbv zeta;move=> Valid;first [reflexivity | exfalso;exact (Valid Logic.eq_refl)]. Qed.
Theorem actual:Store.acc 65764%num s<>from_nat 2 3 ->
 TE.vtyp 65781%num te=Fuint 64 /\ Store.acc 65781%num s=pte s.
Proof.
 move=> Good. have [T E]:=selected Good. split;first exact T.
 rewrite E /entry /pte -(proj2 (EventReplayILevel.actual snap)).
 rewrite (proj2 (EventReplayILevel.snapshot snap)) /EventReplayILevel.observed /kept in Good |- *. rewrite /take.
 exact (clean _ _ _ _ _ _ _ _ _ Good).
Qed.
End Current.
Print Assumptions actual.
End EventReplayIPick.
