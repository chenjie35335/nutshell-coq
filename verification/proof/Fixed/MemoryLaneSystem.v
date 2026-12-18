From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import RFPortJointZeroPath.
From NutFixed Require Import RFPortJointZeroNodes RFPortJointWriterDefined RFPortJointCSRNominal
 FixedCSRSelect MemoryLaneDecode CSRPortFetchPage CSRPortData EventPortShared.
Module MemoryLaneSystem.
Import CSRRead RFJointZeroPath RFJointZeroNodes MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma jump_gates:
 [&& hit 70270%num (ref 70271%num),
 hit 70271%num (gate (ref 11610%num) (ref 70273%num) (ref 70272%num)),
 hit 70272%num blank,
 hit 70273%num (gate (ref 64884%num) (ref 70275%num) (ref 70274%num)),
 hit 70274%num (gate (ref 64910%num) (ref 70278%num) (ref 70277%num)),
 hit 70277%num (gate (ref 64936%num) (ref 70281%num) (ref 70280%num)),
 hit 70280%num (gate (ref 64962%num) (ref 70284%num) (ref 70283%num)),
 hit 70283%num (gate (ref 64988%num) (ref 70287%num) (ref 70286%num)),
 hit 70286%num (gate (ref 65014%num) (ref 70290%num) (ref 70289%num)),
 hit 70289%num (gate (ref 65038%num) (ref 70293%num) (ref 70292%num)) &
 hit 70292%num (gate (ref 65191%num) (ref 70294%num) (ref 70272%num))].
Proof. vm_compute;reflexivity. Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Section Disabled.
Hypothesis off:forall g,g \in MemoryLaneDecode.other -> cold s g.
Lemma clear_jump:cold s 70270%num.
Proof.
 have /andP[A /andP[B /andP[C /andP[D /andP[E /andP[F /andP[G /andP[H /andP[I /andP[J K]]]]]]]]]]:=jump_gates.
 have T:=RFJointZeroPath.base snap _ C.
 have V:=RFJointZeroPath.chain snap _ _ _ _ K (or_introl (off 65191%num Logic.eq_refl)) T.
 have V1:=RFJointZeroPath.chain snap _ _ _ _ J (or_introl (off 65038%num Logic.eq_refl)) V.
 have V2:=RFJointZeroPath.chain snap _ _ _ _ I (or_introl (off 65014%num Logic.eq_refl)) V1.
 have V3:=RFJointZeroPath.chain snap _ _ _ _ H (or_introl (off 64988%num Logic.eq_refl)) V2.
 have V4:=RFJointZeroPath.chain snap _ _ _ _ G (or_introl (off 64962%num Logic.eq_refl)) V3.
 have V5:=RFJointZeroPath.chain snap _ _ _ _ F (or_introl (off 64936%num Logic.eq_refl)) V4.
 have V6:=RFJointZeroPath.chain snap _ _ _ _ E (or_introl (off 64910%num Logic.eq_refl)) V5.
 have V7:=RFJointZeroPath.chain snap _ _ _ _ D (or_introl (off 64884%num Logic.eq_refl)) V6.
 exact (RFJointZeroPath.alias snap _ _ A (RFJointZeroPath.chain snap _ _ _ _ B (or_intror V7) T)).
Qed.
Lemma quiet65822:cold s 65822%num.
Proof.
 move:checked65822=> /andP[H65822 /andP[H65823 /andP[H65825 /andP[H65826 H65824]]]].
 have V65824:=RFJointZeroPath.base snap _ H65824.
 have V65826:=RFJointZeroNodes.high snap _ _ _ H65826 (off 59878%num Logic.eq_refl) V65824.
 have V65825:=RFJointZeroNodes.high snap _ _ _ H65825 (off 53958%num Logic.eq_refl) V65826.
 exact (RFJointZeroPath.alias snap _ _ H65822 (RFJointZeroPath.chain snap _ _ _ _ H65823 (or_intror V65825) V65824)).
Qed.
Lemma quiet70608:cold s 70608%num.
Proof.
 move:checked70608=> /andP[H70608 /andP[H70609 /andP[H70611 H70610]]].
 have V70610:=RFJointZeroPath.base snap _ H70610.
 have V70611:=RFJointZeroPath.chain snap _ _ _ _ H70611 (or_introl (off 59887%num Logic.eq_refl)) V70610.
 exact (RFJointZeroPath.alias snap _ _ H70608 (RFJointZeroPath.chain snap _ _ _ _ H70609 (or_intror V70611) V70610)).
Qed.
Lemma quiet70614:cold s 70614%num.
Proof.
 move:checked70614=> /andP[H70614 /andP[H70615 /andP[H70617 H70616]]].
 have V70616:=RFJointZeroPath.base snap _ H70616.
 have V70617:=RFJointZeroPath.chain snap _ _ _ _ H70617 (or_introl (off 59887%num Logic.eq_refl)) V70616.
 exact (RFJointZeroPath.alias snap _ _ H70614 (RFJointZeroPath.chain snap _ _ _ _ H70615 (or_intror V70617) V70616)).
Qed.
Lemma quiet70621:cold s 70621%num.
Proof.
 move:checked70621=> /andP[H70621 /andP[H70622 /andP[H70624 H70623]]].
 have V70623:=RFJointZeroPath.base snap _ H70623.
 have V70624:=RFJointZeroPath.chain snap _ _ _ _ H70624 (or_introl (off 59887%num Logic.eq_refl)) V70623.
 exact (RFJointZeroPath.alias snap _ _ H70621 (RFJointZeroPath.chain snap _ _ _ _ H70622 (or_intror V70624) V70623)).
Qed.
End Disabled.
Lemma known g:g \in MemoryLaneDecode.access -> is_zero (Store.acc g s)=false -> cold s 50243%num.
Proof.
 move=> K On. have [A [_ [D E]]]:=RFJointWriterDefined.verified.
 have In:=elimT allP (proj2 (proj2 (proj2 MemoryLaneDecode.certificate))) _ K.
 have Clean:=RFJointWriterDefined.through snap _ _ A (N.mem_to_list_in _ _ In) On.
 apply (RFJointZeroPath.alias snap _ _ E). unfold cold.
 have [_ V]:=CSRRead.read snap _ _ D Logic.eq_refl. rewrite V. apply zero_fit.
 apply RFJointZeroPath.mux; [by move=>_|by move=>_].
Qed.
Theorem other_causes g:
 g \in MemoryLaneDecode.access -> is_zero (Store.acc g s)=false ->
 enabled s 11610%num=true ->
 enabled s 70270%num=false /\
 enabled s 65837%num=false /\
 enabled s 65822%num=false /\
 enabled s 70621%num=false /\
 enabled s 70614%num=false /\
 enabled s 70608%num=false /\
 enabled s 65828%num=false.
Proof.
 move=> K On Live.
 have [Word [_ Off]]:=MemoryLaneDecode.unique snap _ K On.
 have P:RFJointCSRNominal.permitted s.
 { move=> f X. have Gate:FixedCSRSelect.FixedCSRSelect.op f \in MemoryLaneDecode.other by destruct f.
   by rewrite (Off _ Gate) in X. }
 have Bad:=RFJointCSRNominal.quiet snap P (known g K On) (Off 45115%num Logic.eq_refl) (Off 45344%num Logic.eq_refl).
 have Page:=CSRPortFetchPage.CSRPortFetchPage.ordinary snap Live Word.
 have Jump:=clear_jump Off. have Br:=quiet65822 Off. have M:=quiet70608 Off.
 have Su:=quiet70614 Off. have U:=quiet70621 Off.
 unfold cold in Br,M,Su,U,Bad,Jump. unfold CSRPortData.CSRPortData.active in Page.
 by rewrite /enabled Jump Bad Br U Su M Page.
Qed.
Theorem clear g:
 g \in MemoryLaneDecode.access -> is_zero (Store.acc g s)=false ->
 enabled s 11610%num=true ->
 enabled s 70649%num=false -> enabled s 72336%num=false ->
 enabled s 70629%num=false -> enabled s 70675%num=false ->
 enabled s 19315%num=false.
Proof.
 move=> K On Live Lma Lpf Sma Spf.
 have [Jump [Bad [Br [U [Su [M Page]]]]]]:=other_causes g K On Live.
 have [Z [A B]]:=EventPortShared.EventPortShared.access_clear snap.
 unfold enabled in Br,M,Su,U,Bad,Jump,Page.
 have Eq:=EventPortShared.EventPortShared.shared snap.
 change (~~is_zero (Store.acc 19315%num s)=(~~is_zero (Store.acc 65822%num s)) || ((~~is_zero (Store.acc 65828%num s)) || ((~~is_zero (Store.acc 65834%num s)) || ((~~is_zero (Store.acc 65837%num s)) || ((~~is_zero (Store.acc 70270%num s)) || ((~~is_zero (Store.acc 70608%num s)) || ((~~is_zero (Store.acc 70614%num s)) || ((~~is_zero (Store.acc 70621%num s)) || ((~~is_zero (Store.acc 70629%num s)) || ((~~is_zero (Store.acc 70649%num s)) || ((~~is_zero (Store.acc 70675%num s)) || ((~~is_zero (Store.acc 72336%num s)) || ((~~is_zero (Store.acc 75862%num s)) || ((~~is_zero (Store.acc 75864%num s)) || false)))))))))))))) in Eq.
 by rewrite /enabled Eq Br Page Z Bad Jump M Su U (negbFE Sma) (negbFE Lma) (negbFE Spf) (negbFE Lpf) A B.
Qed.
End Actual.
Print Assumptions other_causes.
Print Assumptions clear.
End MemoryLaneSystem.
