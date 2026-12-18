From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 RFPortJointSignature RFPortJointSignatureMask RFPortJointWBMatch RFPortLoadHistoryPattern
 CSRPortPriority CSRPortDecoderPaths CSRPortDecoderTable CSRPortDecoderFault
 CSRPortQueueRead CSRPortQueuePush CSRPortDecoderOverride CSRPortInverseOverride CSRPortInverseTable
 MemoryLaneDecode MemoryDataSizes MemoryWidthReference.
From NutFixed Require Import MemoryPayloadPlan MemoryPayloadTable MemoryPayloadControl MemoryPayloadImmediate
 RFPortJointPacket CSRPortNonzero MemoryWidthMatch RFPortJointSignatureBits RFPortJointWBEncoding RFPortJointWBEvaluate.
From NutFixed Require Import RFPortJointCompressedRFTable RFPortJointCRightTable
 RFPortJointCompressedRFArms RFPortJointCRightArms RFPortJointCMRightArms
 RFPortJointCompressedSrc RFPortJointCompressedRoute RFPortForwardDecode
 RFPortJointCMRightSelector RFPortJointCRightSelector MemoryPayloadRegister MemoryPayloadKind.
From NutFixed Require Import ForwardNodes RFPortCSRFormat RFPortCSRInputs RFPortJointCMBytes.
From NutFixed Require Import MemoryPayloadFooter.
Module MemoryPayloadFields.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 RFJointSignature RFJointSignatureMask MemoryWidthMatch MemoryPayloadPlan MemoryPayloadKind.
Definition first_idx f b:=if small f then RFJointCompressedSrc.address (stack f) b else extract 19 15 b.
Definition second_idx f b:=if small f then
  (if stack f then extract 6 2 b else extract 4 2 b++[::true;false]) else extract 24 20 b.
Definition dual k:=
 let f:=form (gate k) in
 if (gate k \in MemoryLaneDecode.access) && small f then
  [&& gate k==53286%num, mask64 k==MemoryPayloadFooter.maskref & key k==MemoryPayloadFooter.targetref] ||
  ((RFJointWBEvaluate.evaluate (mask64 k) (key k) RFJointCompressedRFTable.bottom RFJointCompressedRFTable.table==
    Some (from_nat 4 (RFJointCompressedSrc.code (stack f)))) &&
  (if store f then RFJointWBEvaluate.evaluate (mask64 k) (key k)
    RFJointCRightTable.bottom RFJointCRightTable.table==Some (from_nat 3 (if stack f then 5 else 7)) else true))
 else true.
Lemma certificate:all dual MemoryLaneDecode.relevant.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp
 MemoryLaneDecode.access MemoryLaneDecode.relevant.
Section Live.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation raw:=(Store.acc 83858%num s).
Definition left idx:=Store.acc 3349%num s=[::false] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=idx.
Definition right idx:=Store.acc 85378%num s=[::false] /\
 C.fit (Fuint 5) (Store.acc 85374%num s)=idx.
Lemma full f:small f=false ->
 Store.acc 85433%num s=kind_bits f -> extract 1 0 raw=lowpair f ->
 left (first_idx f (low 32 raw)) /\ (store f=true -> right (second_idx f (low 32 raw))).
Proof.
 move=> Full Kind Pair.
 unfold first_idx,second_idx,left,right. rewrite Full.
 unfold kind_bits in Kind. unfold lowpair in Pair. rewrite Full in Pair.
 case D:(store f) in Kind |- *.
 - have [A B]:=MemoryPayloadRegister.left snap true Kind Pair.
   have [E H]:=MemoryPayloadRegister.right snap true Kind Pair.
   change (Store.acc 3345%num s=extract 19 15 raw) in B.
   change (Store.acc 85374%num s=extract 24 20 raw) in H.
   rewrite B H !RFJointWBEncoding.field //.
   rewrite !fit_at_width;try by rewrite size_extract.
   split;first exact (conj A Logic.eq_refl).
   move=> _. exact (conj E Logic.eq_refl).
 have [A B]:=RFForwardDecode.packet snap true Kind Pair.
 change (Store.acc 3345%num s=extract 19 15 raw) in B.
 split;last by discriminate. split;first exact A.
 by rewrite B RFJointWBEncoding.field // fit_at_width // size_extract.
Qed.
Lemma compact_left f:
 small f=true -> Store.acc 85433%num s=kind_bits f -> extract 1 0 raw=lowpair f ->
 Store.acc 85831%num s=from_nat 4 (RFJointCompressedSrc.code (stack f)) ->
 left (first_idx f (low 32 raw)).
Proof.
 move=> Small Kind Pair Select.
 have A:=RFJointCompressedRFArms.actual snap (RFJointCompressedSrc.code (stack f))
    (RFJointCompressedSrc.row (stack f)) Select.
 unfold lowpair in Pair. rewrite Small in Pair.
 change (extract 1 0 raw=[::false;stack f]) in Pair.
 have [Mode Index]:Store.acc 3349%num s=[::false] /\
   Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc 85737%num s).
 { unfold kind_bits in Kind. case E:(store f) in Kind.
   - exact (MemoryPayloadRegister.compact_left snap true _ Kind Pair).
   exact (RFJointCompressedRoute.packet snap true _ Kind Pair). }
 unfold left,first_idx. rewrite Small Index A.
 exact (conj Mode (RFJointCompressedSrc.trim _ _)).
Qed.
Lemma compact_right f:
 small f=true -> store f=true -> Store.acc 85433%num s=kind_bits f -> extract 1 0 raw=lowpair f ->
 Store.acc 85800%num s=from_nat 3 (if stack f then 5 else 7) ->
 right (second_idx f (low 32 raw)).
Proof.
 move=> Small Store Kind Pair Select.
 unfold lowpair in Pair. rewrite Small in Pair.
 change (extract 1 0 raw=[::false;stack f]) in Pair.
 unfold kind_bits in Kind. rewrite Store in Kind.
 have [Mode Index]:=MemoryPayloadRegister.compact_right snap true _ Kind Pair.
 change (Store.acc 85374%num s=C.fit (Fuint 5) (Store.acc 85734%num s)) in Index.
 have [Ty Mid]:=ForwardNodes.CSRRead.read snap _ _ RFJointCMBytes.arrow Logic.eq_refl.
 rewrite /ForwardNodes.CSRRead.ref value_ref in Mid. cbn [L.type_of_fexpr] in Mid.
 change (TE.vtyp 85734%num te=TE.vtyp 85735%num te) in Ty.
 have Width:TE.vtyp 85734%num te=Fuint 5:=RFCSRFormat.types snap _ _ (MemoryPayloadRegister.mid true).
 rewrite -Ty Width in Mid.
 unfold right,second_idx. split;first exact Mode.
 rewrite Small Index Mid !fit_idempotent.
 case A:(stack f) in Select |- *.
 - have Two:=RFJointCMRightArms.actual snap 5 ltac:(do 2 right;by left) Select.
   rewrite Two. change (C.fit (Fuint 5) (extract 6 2 raw)=extract 6 2 (low 32 raw)).
   by rewrite RFJointWBEncoding.field // fit_at_width // size_extract.
 have Two:=RFJointCRightArms.actual snap 7 ltac:(do 3 right;by left) Select.
 rewrite Two. change (C.fit (Fuint 5) (extract 4 2 raw++[::true;false])=extract 4 2 (low 32 raw)++[::true;false]).
 by rewrite RFJointWBEncoding.field // fit_at_width // size_cat size_extract.
Qed.
Definition decoded_rf f word:=left (first_idx f word) /\
 (store f=true -> Store.acc 3348%num s=[::false] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=second_idx f word).
Lemma adapt f b:left (first_idx f b) -> (store f=true ->right (second_idx f b)) ->decoded_rf f b.
Proof.
 move=> Left Right. split;first exact Left. move=> Store.
 have [Mode Index]:=Right Store.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 rewrite R A Mode fit_idempotent Index. exact (conj Logic.eq_refl Logic.eq_refl).
Qed.
Theorem packet {c ph ss st t} (ref_snap:S.snapshot c ph ss st t) q:
 q \in MemoryLaneDecode.access ->
 is_zero (Store.acc q (C.current_values st))=false ->
 Store.acc 19145%num (C.current_values st)=low 32 raw ->
 C.fit (Fuint 3) (decoded FunctionalUnit true s)=from_nat 3 1 ->
 decoded_rf (form q) (low 32 raw) /\
 decoded Immediate true s=MemoryPayloadImmediate.value (form q) (low 32 raw).
Proof.
 move=> In On Word LSU.
 have [Path [Kd Pair]]:=MemoryPayloadKind.path snap true ref_snap q In On Word LSU.
 change (Store.acc 85433%num s=kind_bits (form q)) in Kd.
 change (extract 1 0 raw=lowpair (form q)) in Pair.
 split.
 - case Small:(small (form q));last first.
   { have [A B]:=full _ Small Kd Pair. exact (adapt _ _ A B). }
   have [k [K [Eq Match]]]:=MemoryLaneDecode.decoded ref_snap q ltac:(by rewrite mem_cat In) On.
   have Checks:=N.all_list_member _ _ _ _ certificate K.
   unfold dual in Checks. cbn zeta in Checks. rewrite -Eq In Small in Checks.
   have /andP[/eqP W _]:=N.all_list_member _ _ _ _ (proj1 (proj2 MemoryLaneDecode.certificate)) K.
   rewrite Word in Match.
   have M:key k=low 64 (andB raw (mask64 k)):=RFJointWBMatch.lift _ _ _ W (eqP Match).
   have Len:size (mask64 k)=64 by rewrite /mask64 size_zext W.
   move/orP:Checks=>[/and3P[/eqP E /eqP L /eqP R]|Checks].
   { rewrite L R in M.
     rewrite E in Small Kd Pair |- *.
     apply adapt;first exact (compact_left _ Small Kd Pair (MemoryPayloadFooter.base snap M)).
     move=> D. exact (compact_right _ Small D Kd Pair (MemoryPayloadFooter.payload_port snap M)). }
   move/andP:Checks=>[/eqP Lft Rgt].
   have Left:=RFJointCompressedRFTable.selected snap _ _ _ Len M Lft.
   apply adapt;first exact (compact_left _ Small Kd Pair Left).
   move=> Store. rewrite Store in Rgt.
   exact (compact_right _ Small Store Kd Pair (RFJointCRightTable.selected snap _ _ _ Len M (eqP Rgt))).
 have D:=path_value snap _ _ _ _ (RFCSRInputs.rimm true).
 rewrite (MemoryPayloadImmediate.raw snap true _ Path) in D.
 unfold decoded,fitted. unfold CSRPortDecoderPaths.CSRPortDecoderPaths.entry in D.
 rewrite D MemoryPayloadImmediate.normalized !fit_idempotent.
 apply fit_at_width. exact (MemoryPayloadImmediate.width _ _).
Qed.
End Live.
Print Assumptions packet.
End MemoryPayloadFields.
