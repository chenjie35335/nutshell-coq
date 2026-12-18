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
From NutFixed Require Import MemoryPayloadDestination.
From NutFixed Require Import MemoryPayloadLivePage.
From NutFixed Require Import RFPortJointBits RFPortJointReportBit.
From NutFixed Require Import MemoryPayloadCandidate MemoryPayloadHeight MemoryPayloadFlags EventReplayVM EventReplaySuperpage EventReplayIFlags EventReplayILevel
 EventReplayIPick EventReplayIChoice MemoryPayloadLeaves MemoryPayloadPick CSRPortModeTypes.
Module EventReplayIFetch.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead RFJointReportBit MemoryPayloadBlend.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Local Notation ext:=RFJointBits.ext.
Local Notation pick:=MemoryPayloadPick.picked.
Local Notation blocked:=EventReplaySuperpage.misaligned.
Definition translating s:=(extract 63 60 (Store.acc 21029%num s)==from_nat 4 8) &&
 (Store.acc 19164%num s!=from_nat 2 3).
Definition denied choices phase s:=
 let q:=EventReplayIChoice.word choices phase in
 let h:=MemoryPayloadLeaves.walk (q 0) (q 1) (q 2) in
 translating s && ((h==from_nat 2 3) || blocked h (C.fit (Fuint 64) (pick h (q 2) (q 1) (q 0)))).
Lemma space:
 [&& hit 65728%num (bin Band (atv 75857%num) (atv 75856%num)),
 hit 75857%num (bin (Bcomp Beq) (atv 75859%num) (num 4 (from_nat 4 8))),
 hit 75856%num (bin (Bcomp Blt) (atv 19164%num) (atv 75858%num)),
 hit 75858%num (@Ecast VarOrder.T AsUInt (num 2 [::true;true])),
 hit 75859%num (atv 75860%num),hit 75860%num (ext 63 60 65820%num) &
 hit 65820%num (atv 21029%num)].
Proof. vm_compute;reflexivity. Qed.
Lemma gates:
 [&& hit 75730%num (atv 75731%num),hit 75731%num (gate (atv 65728%num) (atv 75732%num) one),
 hit 75732%num (gate (atv 65739%num) one blank),hit 65739%num (atv 75733%num),
 hit 75733%num (gate (atv 65743%num) (atv 75734%num) blank),hit 65743%num one,
 hit 75734%num (gate (atv 65754%num) (atv 75735%num) blank),
 hit 75735%num (gate (atv 65756%num) (atv 75736%num) blank),
 hit 75736%num (gate (atv 65758%num) blank one),
 hit 65754%num (EventReplayIFlags.not1 75789%num),
 hit 75789%num (bin (Bcomp Beq) (atv 65764%num) (num 2 [::true;true])),
 hit 65756%num (bin Bor (atv 75786%num) one) & hit 75786%num (ext 0 0 75787%num)].
Proof. vm_compute;reflexivity. Qed.
Lemma low:
 [&& hit 65758%num (bin (Bcomp Bneq) (atv 75737%num) blank),
 hit 75737%num (bin Band (atv 75739%num) (atv 75738%num)),
 hit 75738%num (atv 75740%num),hit 75740%num (ext 53 10 65782%num),
 hit 65782%num (atv 75741%num),hit 75741%num (atv 65781%num) &
 pattern 65764%num 75782%num 75784%num 75785%num 75783%num 75781%num 75739%num].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Lemma equal3 h:size h = 2 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (Fuint 2) h [::true;true])=[::h==from_nat 2 3].
Proof. case:h=>[|[] [|[] [|q tl]]];try discriminate;reflexivity. Qed.
Lemma reduce (vm found bad:bool):
 is_zero [::if vm then (if ~~is_zero [::if found then (if bad then false else true) else false] then true else false) else true]
 = (vm && (~~found || bad)).
Proof. destruct vm,found,bad;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation h:=(Store.acc 65764%num s).
Lemma width:size h = 2.
Proof.
 rewrite (proj2 (EventReplayILevel.snapshot snap)) /EventReplayILevel.observed /MemoryPayloadHeight.height.
 case:(MemoryPayloadCandidate.kept _ _ _ _);case:(MemoryPayloadCandidate.kept _ _ _ _);case:(MemoryPayloadCandidate.kept _ _ _ _);reflexivity.
Qed.
Lemma control:enabled s 65728%num=translating s.
Proof.
 have /andP[A /andP[B /andP[D /andP[E /andP[F /andP[G H]]]]]]:=space.
 have Base:=RFJointBits.alias snap _ _ _ _ H (EventReplayVM.satp snap).
 have Kind:=RFJointBits.alias snap _ _ _ _ F (RFJointBits.slice snap _ _ _ _ _ _ G Base).
 have Mode:RFJointBits.good te s 19164%num 2 (Store.acc 19164%num s):=
  conj (CSRPortModeTypes.CSRPortModeTypes.t19164 snap) (conj Logic.eq_refl (EventReplayVM.mode_width snap)).
 have [_ [On _]]:=EventReplayVM.join snap _ _ _ _ _ A
  (EventReplayVM.satp8 snap _ _ _ B Kind) (EventReplayVM.user snap _ _ _ _ D E Mode).
 rewrite /enabled On. change (~~is_zero [::translating s]=translating s).
 by case:(translating s).
Qed.
Lemma mask_value:h<>from_nat 2 3 ->enabled s 65758%num=blocked h (EventReplayIPick.pte s).
Proof.
 move=> Good.
 have /andP[B /andP[D /andP[E /andP[F /andP[G /andP[J K]]]]]]:=low.
 have [Ty _]:=EventReplayILevel.actual snap.
 have [TM VM]:=evaluated snap _ _ _ _ _ _ _ K Ty width.
 have [T0 V0]:=EventReplayIPick.actual snap Good.
 have Size:size (EventReplayIPick.pte s) = 64 by rewrite /EventReplayIPick.pte fit_uint_low size_low.
 have Base:=RFJointBits.alias snap _ _ _ _ J (conj T0 (conj V0 Size)).
 have Parent:=RFJointBits.alias snap _ _ _ _ G Base.
 have [TP [VP _]]:=RFJointBits.alias snap _ _ _ _ E (RFJointBits.slice snap _ _ _ _ _ _ F Parent).
 change (TE.vtyp 75738%num te=Fuint 44) in TP.
 have [TD VD]:=ForwardNodes.CSRRead.read snap _ _ D Logic.eq_refl.
 rewrite /bin /atv value_binary !value_ref in VD.
 cbn [bin ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in TD,VD.
 rewrite TM TP in TD VD. rewrite VM VP in VD.
 change (TE.vtyp 75737%num te=Fuint 44) in TD.
 have [_ VB]:=ForwardNodes.CSRRead.read snap _ _ B Logic.eq_refl.
 rewrite /bin /blank /num /atv value_binary value_ref value_literal in VB.
 cbn [LoFirrtl.type_of_fexpr] in VB. rewrite TD VD in VB.
 rewrite /enabled VB. reflexivity.
Qed.
Lemma delivered: is_zero (Store.acc 75730%num s)=
 (translating s && ((h==from_nat 2 3) || enabled s 65758%num)).
Proof.
 have /andP[A /andP[B /andP[D /andP[E /andP[F /andP[G /andP[H /andP[I /andP[J /andP[K /andP[L /andP[M P]]]]]]]]]]]]:=gates.
 have [Ty _]:=EventReplayILevel.actual snap.
 have [TL VL]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /bin /num /atv value_binary value_ref value_literal in VL.
 cbn [LoFirrtl.type_of_fexpr] in VL. rewrite Ty in VL.
 have Same:bit te s 75789%num (h==from_nat 2 3):=conj TL (Logic.eq_trans VL (equal3 h width)).
 have [_ Found]:=EventReplayIFlags.flip snap _ _ _ K Same.
 have [TP VP]:=EventReplayIFlags.flag1 snap _ _ _ P.
 have [_ VM]:=ForwardNodes.CSRRead.read snap _ _ M Logic.eq_refl.
 rewrite /bin /one /num /atv value_binary value_ref value_literal in VM.
 cbn [LoFirrtl.type_of_fexpr] in VM. rewrite TP VP in VM.
 have Permit:Store.acc 65756%num s=[::true].
 { rewrite VM. by case:(MemoryPayloadFlags.flag _ _). }
 have [_ Top]:=source snap _ true G.
 have Zero:pulse te s blank false:=conj Logic.eq_refl Logic.eq_refl.
 have R0:=mux snap _ _ _ _ false true J Logic.eq_refl Zero (@literal state te).
 have R1:=mux snap _ _ _ _ _ _ I Logic.eq_refl (@via state te _ _ R0) Zero.
 have R2:=mux snap _ _ _ _ _ _ H Logic.eq_refl (@via state te _ _ R1) Zero.
 have R3:=mux snap _ _ _ _ _ _ F Logic.eq_refl (@via state te _ _ R2) Zero.
 have [_ Valid]:=route snap _ _ _ E R3.
 have R4:=mux snap _ _ _ _ true false D Logic.eq_refl (@literal state te) Zero.
 have R5:=mux snap _ _ _ _ _ _ B Logic.eq_refl (@via state te _ _ R4) (@literal state te).
 have [_ Result]:=route snap _ _ _ A R5.
 rewrite /enabled Top Found Permit in Valid.
 have onebit:forall b,~~is_zero [::b]=b by case.
 rewrite !onebit in Valid. rewrite Result control /enabled Valid. rewrite (reduce _ _ _) negbK. reflexivity.
Qed.
Theorem actual (Values:EventReplayIChoice.values choices phase states):
 is_zero (Store.acc 75730%num s)=denied choices phase s.
Proof.
 have Q:=Values state (S.root snap).
 have Level:=proj2 (EventReplayILevel.actual snap).
 rewrite delivered /denied -(Q 0) -(Q 1) -(Q 2).
 change (translating s && ((h==from_nat 2 3) || enabled s 65758%num)=
  translating s && ((EventReplayILevel.level s==from_nat 2 3) || blocked (EventReplayILevel.level s) (EventReplayIPick.pte s))).
 rewrite -Level. case Eq:(h==from_nat 2 3);first reflexivity.
 have Good:h<>from_nat 2 3 by move=> P;rewrite P eqxx in Eq.
 rewrite (mask_value Good). reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplayIFetch.
