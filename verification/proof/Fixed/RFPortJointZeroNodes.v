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
Module RFJointZeroNodes.
Import CSRRead RFJointZeroPath MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Definition controls:=[::52573%num;53286%num;56287%num;57044%num;58815%num;62106%num;62369%num;62631%num;53958%num;59878%num;59887%num].
Lemma checked70675:
 (hit 70675%num (ref 70676%num) &&
 (hit 70676%num (gate (ref 11610%num) (ref 70678%num) (ref 70677%num)) &&
 (hit 70678%num (gate (ref 52573%num) (ref 70680%num) (ref 70679%num)) &&
 (hit 70679%num (gate (ref 53286%num) (ref 70683%num) (ref 70682%num)) &&
 (hit 70682%num (gate (ref 56287%num) (ref 70686%num) (ref 70685%num)) &&
 (hit 70685%num (gate (ref 57044%num) (ref 70689%num) (ref 70688%num)) &&
 (hit 70688%num (gate (ref 58815%num) (ref 70692%num) (ref 70691%num)) &&
 (hit 70691%num (gate (ref 62106%num) (ref 70695%num) (ref 70694%num)) &&
 (hit 70694%num (gate (ref 62369%num) (ref 70698%num) (ref 70697%num)) &&
 (hit 70697%num (gate (ref 62631%num) (ref 70700%num) (ref 70677%num)) &&
 (hit 70677%num (blank)))))))))))).
Proof. vm_compute;reflexivity. Qed.
Lemma checked70629:
 (hit 70629%num (ref 70630%num) &&
 (hit 70630%num (gate (ref 11610%num) (ref 70632%num) (ref 70631%num)) &&
 (hit 70632%num (gate (ref 52573%num) (ref 70634%num) (ref 70633%num)) &&
 (hit 70633%num (gate (ref 53286%num) (ref 70636%num) (ref 70635%num)) &&
 (hit 70635%num (gate (ref 56287%num) (ref 70638%num) (ref 70637%num)) &&
 (hit 70637%num (gate (ref 57044%num) (ref 70640%num) (ref 70639%num)) &&
 (hit 70639%num (gate (ref 58815%num) (ref 70642%num) (ref 70641%num)) &&
 (hit 70641%num (gate (ref 62106%num) (ref 70644%num) (ref 70643%num)) &&
 (hit 70643%num (gate (ref 62369%num) (ref 70646%num) (ref 70645%num)) &&
 (hit 70645%num (gate (ref 62631%num) (ref 70647%num) (ref 70631%num)) &&
 (hit 70631%num (blank)))))))))))).
Proof. vm_compute;reflexivity. Qed.
Lemma checked65822:
 (hit 65822%num (ref 65823%num) &&
 (hit 65823%num (gate (ref 11610%num) (ref 65825%num) (ref 65824%num)) &&
 (hit 65825%num (gate (ref 53958%num) (num 1 [::true]) (ref 65826%num)) &&
 (hit 65826%num (gate (ref 59878%num) (num 1 [::true]) (ref 65824%num)) &&
 (hit 65824%num (blank)))))).
Proof. vm_compute;reflexivity. Qed.
Lemma checked70608:
 (hit 70608%num (ref 70609%num) &&
 (hit 70609%num (gate (ref 11610%num) (ref 70611%num) (ref 70610%num)) &&
 (hit 70611%num (gate (ref 59887%num) (ref 70612%num) (ref 70610%num)) &&
 (hit 70610%num (blank))))).
Proof. vm_compute;reflexivity. Qed.
Lemma checked70614:
 (hit 70614%num (ref 70615%num) &&
 (hit 70615%num (gate (ref 11610%num) (ref 70617%num) (ref 70616%num)) &&
 (hit 70617%num (gate (ref 59887%num) (ref 70618%num) (ref 70616%num)) &&
 (hit 70616%num (blank))))).
Proof. vm_compute;reflexivity. Qed.
Lemma checked70621:
 (hit 70621%num (ref 70622%num) &&
 (hit 70622%num (gate (ref 11610%num) (ref 70624%num) (ref 70623%num)) &&
 (hit 70624%num (gate (ref 59887%num) (ref 70625%num) (ref 70623%num)) &&
 (hit 70623%num (blank))))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma high v c b:hit v (gate (ref c) (num 1 [::true]) (ref b)) ->
 cold s c -> cold s b -> cold s v.
Proof.
 move=> H A B. unfold cold in *.
 have [_ V]:=read snap _ _ H Logic.eq_refl. rewrite V. apply zero_fit. apply mux.
 - rewrite T.value_ref A. discriminate.
 - by rewrite T.value_ref.
Qed.
Hypothesis off:forall g, g \in controls -> cold s g.
Lemma off70675:cold s 70675%num.
Proof.
 move:checked70675=> /andP[H70675 /andP[H70676 /andP[H70678 /andP[H70679 /andP[H70682 /andP[H70685 /andP[H70688 /andP[H70691 /andP[H70694 /andP[H70697 H70677]]]]]]]]]].
 have V70677:=RFJointZeroPath.base snap _ H70677.
 have V70697:=RFJointZeroPath.chain snap _ _ _ _ H70697 (or_introl (off 62631%num Logic.eq_refl)) V70677.
 have V70694:=RFJointZeroPath.chain snap _ _ _ _ H70694 (or_introl (off 62369%num Logic.eq_refl)) V70697.
 have V70691:=RFJointZeroPath.chain snap _ _ _ _ H70691 (or_introl (off 62106%num Logic.eq_refl)) V70694.
 have V70688:=RFJointZeroPath.chain snap _ _ _ _ H70688 (or_introl (off 58815%num Logic.eq_refl)) V70691.
 have V70685:=RFJointZeroPath.chain snap _ _ _ _ H70685 (or_introl (off 57044%num Logic.eq_refl)) V70688.
 have V70682:=RFJointZeroPath.chain snap _ _ _ _ H70682 (or_introl (off 56287%num Logic.eq_refl)) V70685.
 have V70679:=RFJointZeroPath.chain snap _ _ _ _ H70679 (or_introl (off 53286%num Logic.eq_refl)) V70682.
 have V70678:=RFJointZeroPath.chain snap _ _ _ _ H70678 (or_introl (off 52573%num Logic.eq_refl)) V70679.
 exact (RFJointZeroPath.alias snap _ _ H70675 (RFJointZeroPath.chain snap _ _ _ _ H70676 (or_intror V70678) V70677)).
Qed.
Lemma off70629:cold s 70629%num.
Proof.
 move:checked70629=> /andP[H70629 /andP[H70630 /andP[H70632 /andP[H70633 /andP[H70635 /andP[H70637 /andP[H70639 /andP[H70641 /andP[H70643 /andP[H70645 H70631]]]]]]]]]].
 have V70631:=RFJointZeroPath.base snap _ H70631.
 have V70645:=RFJointZeroPath.chain snap _ _ _ _ H70645 (or_introl (off 62631%num Logic.eq_refl)) V70631.
 have V70643:=RFJointZeroPath.chain snap _ _ _ _ H70643 (or_introl (off 62369%num Logic.eq_refl)) V70645.
 have V70641:=RFJointZeroPath.chain snap _ _ _ _ H70641 (or_introl (off 62106%num Logic.eq_refl)) V70643.
 have V70639:=RFJointZeroPath.chain snap _ _ _ _ H70639 (or_introl (off 58815%num Logic.eq_refl)) V70641.
 have V70637:=RFJointZeroPath.chain snap _ _ _ _ H70637 (or_introl (off 57044%num Logic.eq_refl)) V70639.
 have V70635:=RFJointZeroPath.chain snap _ _ _ _ H70635 (or_introl (off 56287%num Logic.eq_refl)) V70637.
 have V70633:=RFJointZeroPath.chain snap _ _ _ _ H70633 (or_introl (off 53286%num Logic.eq_refl)) V70635.
 have V70632:=RFJointZeroPath.chain snap _ _ _ _ H70632 (or_introl (off 52573%num Logic.eq_refl)) V70633.
 exact (RFJointZeroPath.alias snap _ _ H70629 (RFJointZeroPath.chain snap _ _ _ _ H70630 (or_intror V70632) V70631)).
Qed.
Lemma off65822:cold s 65822%num.
Proof.
 move:checked65822=> /andP[H65822 /andP[H65823 /andP[H65825 /andP[H65826 H65824]]]].
 have V65824:=RFJointZeroPath.base snap _ H65824.
 have V65826:=high _ _ _ H65826 (off 59878%num Logic.eq_refl) V65824.
 have V65825:=high _ _ _ H65825 (off 53958%num Logic.eq_refl) V65826.
 exact (RFJointZeroPath.alias snap _ _ H65822 (RFJointZeroPath.chain snap _ _ _ _ H65823 (or_intror V65825) V65824)).
Qed.
Lemma off70608:cold s 70608%num.
Proof.
 move:checked70608=> /andP[H70608 /andP[H70609 /andP[H70611 H70610]]].
 have V70610:=RFJointZeroPath.base snap _ H70610.
 have V70611:=RFJointZeroPath.chain snap _ _ _ _ H70611 (or_introl (off 59887%num Logic.eq_refl)) V70610.
 exact (RFJointZeroPath.alias snap _ _ H70608 (RFJointZeroPath.chain snap _ _ _ _ H70609 (or_intror V70611) V70610)).
Qed.
Lemma off70614:cold s 70614%num.
Proof.
 move:checked70614=> /andP[H70614 /andP[H70615 /andP[H70617 H70616]]].
 have V70616:=RFJointZeroPath.base snap _ H70616.
 have V70617:=RFJointZeroPath.chain snap _ _ _ _ H70617 (or_introl (off 59887%num Logic.eq_refl)) V70616.
 exact (RFJointZeroPath.alias snap _ _ H70614 (RFJointZeroPath.chain snap _ _ _ _ H70615 (or_intror V70617) V70616)).
Qed.
Lemma off70621:cold s 70621%num.
Proof.
 move:checked70621=> /andP[H70621 /andP[H70622 /andP[H70624 H70623]]].
 have V70623:=RFJointZeroPath.base snap _ H70623.
 have V70624:=RFJointZeroPath.chain snap _ _ _ _ H70624 (or_introl (off 59887%num Logic.eq_refl)) V70623.
 exact (RFJointZeroPath.alias snap _ _ H70621 (RFJointZeroPath.chain snap _ _ _ _ H70622 (or_intror V70624) V70623)).
Qed.
End Actual.
Print Assumptions off70675.
Print Assumptions off65822.
End RFJointZeroNodes.
