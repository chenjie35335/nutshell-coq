From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import RFPortJointBits CSRPortModeTypes.
From NutFixed Require Import MemoryDataAddressReference MemoryPayloadAddress MemoryPayloadModeMask
 CSRPortModeNodes CSRPortModeDriver CSRPortModeLogic CSRPortPhysical CSRPortData
 RFPortJointReportBit EventReplayAlignment.
Module EventReplayVM.
Import CheckerRows.CheckerRows MemoryDataAddressReference.MemoryDataAddressReference
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.CSRRead RFJointBits.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Local Notation off:=EventReplayAlignment.off.
Local Notation flag:=EventReplayAlignment.flag.
Definition effective_mode s:=
 if is_zero (extract 17 17 (Store.acc 21061%num s)) then Store.acc 19164%num s
 else extract 12 11 (Store.acc 21061%num s).
Definition translated_mode s:=
 (extract 63 60 (Store.acc 21029%num s)==from_nat 4 8) && (effective_mode s!=from_nat 2 3).
Definition eligible r s:=EventReplayAlignment.aligned (EventReplayAlignment.size_of r)
 (MemoryPayloadAddress.operands r s) && translated_mode s.
Definition mode_id r:=off r (if decode r==62631%num then 148%num else 145%num).
Definition tree r:=let n:=off r in let ctx:=BinNat.N.sub (flag r) 1%num in
 let space:=BinNat.N.sub (flag r) 2%num in
 [&& hit (translation r) (bin Band (ref (flag r)) (ref (n 24%num))),
 hit (n 24%num) (bin Band (ref (n 22%num)) (ref (n 23%num))),
 hit (n 22%num) (bin (Bcomp Beq) (ref (n 15%num)) (num 4 (from_nat 4 8))),
 hit (n 23%num) (bin (Bcomp Blt) (ref (mode_id r)) (ref (n 21%num))) &
 [&& hit (n 21%num) (@Ecast VarOrder.T AsUInt (num 2 [::true;true])),
 hit (mode_id r) (gate (ref (n 19%num)) (ref (n 20%num)) (ref 19164%num)),
 hit (n 20%num) (ref (n 18%num)),hit (n 19%num) (ext 0 0 (n 17%num)) &
 [&& hit (n 18%num) (ext 12 11 ctx),hit (n 17%num) (ref (n 16%num)),
 hit (n 16%num) (ext 17 17 ctx),hit (n 15%num) (ref (n 14%num)) &
 [&& hit (n 14%num) (ext 63 60 space),hit ctx (ref 21061%num) & hit space (ref 21029%num)]]]].
Lemma certified:all tree (st++ld).
Proof. vm_compute;reflexivity. Qed.
Lemma satp_type:hit 21029%num (ref 11070%num).
Proof. vm_compute;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma satp:good te s 21029%num 64 (Store.acc 21029%num s).
Proof.
 have [Ty _]:=ForwardNodes.CSRRead.read snap _ _ satp_type Logic.eq_refl.
 have W:TE.vtyp 11070%num te=Fuint 64:=wire snap _ _ (CSRPortPhysical.CSRPortPhysical.typed CSRPortPhysical.CSRPortPhysical.RSatp).
 split;first exact (Logic.eq_trans Ty W). split;first reflexivity.
 have E:Store.acc 21029%num s=CSRPortData.CSRPortData.read s 11069%num:=
 CSRPortPhysical.CSRPortPhysical.current snap CSRPortPhysical.CSRPortPhysical.RSatp.
 by rewrite E /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm fit_uint_low size_low.
Qed.
Lemma status:good te s 21061%num 64 (Store.acc 21061%num s).
Proof.
 split;first exact (CSRPortModeTypes.CSRPortModeTypes.t21061 snap). split;first reflexivity.
 by rewrite (CSRPortModeNodes.CSRPortModeNodes.n21061 snap) fit_uint_low size_low.
Qed.
Lemma mode_width:size (Store.acc 19164%num s) = 2.
Proof. by rewrite (CSRPortModeNodes.CSRPortModeNodes.n19164 snap) fit_uint_low size_low. Qed.
Lemma choose x y z:hit x (gate (ref y) (ref z) (ref 19164%num)) ->
 good te s y 1 (extract 0 0 (extract 17 17 (Store.acc 21061%num s))) ->
 good te s z 2 (extract 12 11 (Store.acc 21061%num s)) ->good te s x 2 (effective_mode s).
Proof.
 move=> H [Y [A _]] [Z [B W]]. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref value_mux !value_ref in V.
 cbn [gate ref LoFirrtl.type_of_fexpr] in T,V.
 rewrite Z (CSRPortModeTypes.CSRPortModeTypes.t19164 snap) in T V.
 rewrite A B in V. split;first exact T.
 have L:size (extract 17 17 (Store.acc 21061%num s)) = 1:=size_extract _ _ _.
 have R:extract 0 0 (extract 17 17 (Store.acc 21061%num s))=extract 17 17 (Store.acc 21061%num s).
 { move:L. case:(extract 17 17 _)=>[|[] [|a tl]];try discriminate;reflexivity. }
 rewrite R in V. change (Store.acc x s=C.fit (Fuint 2) (if ~~is_zero (extract 17 17 (Store.acc 21061%num s)) then zext 0 (extract 12 11 (Store.acc 21061%num s)) else zext 0 (Store.acc 19164%num s))) in V. rewrite !zext0 in V. rewrite /effective_mode. case:(is_zero _) in V *.
 - exact (conj (Logic.eq_trans V (fit_at_width _ _ mode_width)) mode_width).
 exact (conj (Logic.eq_trans V (fit_at_width _ _ W)) W).
Qed.
Lemma satp8 x y a:hit x (bin (Bcomp Beq) (ref y) (num 4 (from_nat 4 8))) ->
 good te s y 4 a ->good te s x 1 [::a==from_nat 4 8].
Proof.
 move=> H [T [V W]]. have [U E]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /ref /num value_binary value_ref value_literal in E.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in U,E. rewrite T in U E. rewrite V in E.
 split;first exact U. split;last reflexivity. rewrite E. clear V E. move:W.
 case:a=>[|[] [|[] [|[] [|[] [|k tl]]]]];try discriminate;reflexivity.
Qed.
Lemma user x y z a:hit x (bin (Bcomp Blt) (ref y) (ref z)) ->
 hit z (@Ecast VarOrder.T AsUInt (num 2 [::true;true])) ->
 good te s y 2 a ->good te s x 1 [::a!=from_nat 2 3].
Proof.
 move=> H L [T [V W]]. have [U E]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 have [P Q]:=ForwardNodes.CSRRead.read snap _ _ L Logic.eq_refl.
 change (TE.vtyp z te=Fuint 2) in P. change (Store.acc z s=[::true;true]) in Q.
 rewrite /bin /ref value_binary !value_ref in E.
 cbn [bin ref LoFirrtl.type_of_fexpr] in U,E. rewrite T P in U E. rewrite V Q in E.
 split;first exact U. split;last reflexivity. rewrite E. clear V E. move:W.
 case:a=>[|[] [|[] [|k tl]]];try discriminate;reflexivity.
Qed.
Lemma join x y z (a b:bool):hit x (bin Band (ref y) (ref z)) ->
 good te s y 1 [::a] ->good te s z 1 [::b] ->good te s x 1 [::a&&b].
Proof.
 move=> H Y Z. have E:=MemoryPayloadModeMask.mergeBand snap _ _ _ _ _ H Y Z.
 destruct a,b;exact E.
Qed.
Theorem actual r:List.In r (st++ld) ->enabled s (translation r)=eligible r s.
Proof.
 move=> In. have /andP[A /andP[B /andP[C0 /andP[D /andP[E /andP[F /andP[G /andP[H /andP[I /andP[J /andP[K /andP[L /andP[M /andP[P Q]]]]]]]]]]]]]]:=N.all_list_member _ _ _ _ certified In.
 have Base:=RFJointBits.alias snap _ _ _ _ P status.
 have Flag:=RFJointBits.alias snap _ _ _ _ J (RFJointBits.slice snap _ _ _ _ _ _ K Base).
 have Cond:=RFJointBits.slice snap _ _ _ _ _ _ H Flag.
 have Priv:=RFJointBits.alias snap _ _ _ _ G (RFJointBits.slice snap _ _ _ _ _ _ I Base).
 have Eff:=choose _ _ _ F Cond Priv.
 have Addr:=RFJointBits.alias snap _ _ _ _ Q satp.
 have Kind:=RFJointBits.alias snap _ _ _ _ L (RFJointBits.slice snap _ _ _ _ _ _ M Addr).
 have VM:=join _ _ _ _ _ B (satp8 _ _ _ C0 Kind) (user _ _ _ _ D E Eff).
 have [Ty Val]:=EventReplayAlignment.actual snap _ In.
 have [_ [R _]]:=join _ _ _ _ _ A (conj Ty (conj Val Logic.eq_refl)) VM.
 rewrite /enabled R. change (~~is_zero [::eligible r s]=eligible r s).
 by case:(eligible r s).
Qed.
End Current.
Print Assumptions actual.
End EventReplayVM.
