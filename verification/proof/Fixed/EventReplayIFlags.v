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
From NutFixed Require Import MemoryPayloadHeight MemoryPayloadFlags MemoryPayloadOctet.
From NutFixed Require Import RFPortJointBits RFPortJointReportBit EventReplayAccess.
Module EventReplayIFlags.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryPayloadOctet MemoryPayloadFlags.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Local Notation ext:=RFJointBits.ext.
Local Notation bit:=RFJointReportBit.bit.
Definition not1 y:=@Eprim_unop VarOrder.T Unot (atv y).
Definition path k j deny leaf:=
 let p:=fun i=>BinNat.N.add k i in
 [&& hit (p 0%num) (atv (p 2%num)),hit (p 1%num) (atv (p 8%num)),
 hit (p 2%num) (ext 3 3 j),hit (p 3%num) (bin Band (atv (p 6%num)) (atv (p 5%num))),
 hit (p 4%num) (not1 (p 9%num)),hit (p 5%num) (atv (p 7%num)),
 hit (p 6%num) (not1 (p 1%num)),hit (p 7%num) (ext 2 2 j),
 hit (p 8%num) (ext 1 1 j),hit (p 9%num) (atv (p 10%num)),hit (p 10%num) (ext 0 0 j),
 hit deny (bin Bor (atv (p 4%num)) (atv (p 3%num))) &
 hit leaf (bin Bor (atv (p 1%num)) (atv (p 0%num)))].
Lemma table:
 [&& path 75803%num 65787%num 75801%num 75802%num,
 path 75824%num 65800%num 65793%num 65795%num,
 path 75843%num 65813%num 65806%num 65808%num,
 taps 11603%num 75815%num 75754%num 75814%num 75751%num 65787%num,
 taps 11604%num 75836%num 75766%num 75835%num 75763%num 65800%num &
 taps 11605%num 75855%num 75777%num 75854%num 75774%num 65813%num].
Proof. vm_compute;reflexivity. Qed.
Lemma widths:[&& check_wire S.table S.base 11603%num 64,check_wire S.table S.base 11604%num 64 &
 check_wire S.table S.base 11605%num 64].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma flip x y a:hit x (not1 y) ->bit te s y a ->bit te s x (~~a).
Proof.
 move=> H [T V]. have [A B]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 cbn [not1 ForwardNodes.CSRRead.ref LoFirrtl.type_of_fexpr] in A,B. rewrite T in A B.
 change (Store.acc x s=C.fit (Fuint 1) (invB (Store.acc y s))) in B.
 rewrite V in B. destruct a;exact (conj A B).
Qed.
Lemma flag1 x y i:hit x (ext i i y) ->bit te s x (flag i (Store.acc y s)).
Proof.
 move=> H. have [T [E W]]:=RFJointBits.raw snap _ _ _ _ H.
 rewrite subnn in T W. split;first exact T. rewrite E /flag. exact (singleton _ W).
Qed.
Lemma decoded k j d l:path k j d l ->
 enabled s d=bad (Store.acc j s) /\ enabled s l=found (Store.acc j s).
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H /andP[I /andP[J /andP[K /andP[L /andP[M /andP[P Q]]]]]]]]]]]].
 have X:=RFJointReportBit.route snap _ _ _ A (flag1 _ _ _ D).
 have R:=RFJointReportBit.route snap _ _ _ B (flag1 _ _ _ K).
 have W:=RFJointReportBit.route snap _ _ _ H (flag1 _ _ _ J).
 have V:=RFJointReportBit.route snap _ _ _ L (flag1 _ _ _ M).
 have Y:=EventReplayAccess.both snap _ _ _ _ _ E (flip _ _ _ I R) W.
 have [_ Reject]:=EventReplayAccess.either snap _ _ _ _ _ P (flip _ _ _ G V) Y.
 have [_ Leaf]:=EventReplayAccess.either snap _ _ _ _ _ Q R X.
 rewrite /enabled Reject Leaf.
 have E1:forall a,~~is_zero [::a]=a by case.
 by rewrite !E1.
Qed.
Definition fields d l source:=
 enabled s d=bad (octet (Store.acc source s)) /\ enabled s l=found (octet (Store.acc source s)).
Theorem actual:fields 75801%num 75802%num 11603%num /\ fields 65793%num 65795%num 11604%num /\
 fields 65806%num 65808%num 11605%num.
Proof.
 have /andP[A /andP[B /andP[D /andP[E /andP[F G]]]]]:=table.
 have /andP[X /andP[Y Z]]:=widths.
 rewrite /fields -(read_flags snap _ _ _ _ _ _ E X) -(read_flags snap _ _ _ _ _ _ F Y) -(read_flags snap _ _ _ _ _ _ G Z).
 exact (conj (decoded _ _ _ _ A) (conj (decoded _ _ _ _ B) (decoded _ _ _ _ D))).
Qed.
End Current.
Print Assumptions actual.
End EventReplayIFlags.
