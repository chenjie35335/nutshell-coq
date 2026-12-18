From NutFixed Require CSRPortPendingInputs.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require ForwardNodes.
Module CSRPortPendingPack.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead.
Definition checked :=
 hit 79496%num (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (79537%num))) &&
 hit 78794%num (@Eref VarOrder.T (79496%num)) &&
 hit 79495%num (@Eprim_unop VarOrder.T (Uextr 10 10) (@Eref VarOrder.T (79537%num))) &&
 hit 78793%num (@Eref VarOrder.T (79495%num)) &&
 hit 79493%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78794%num)) (@Eref VarOrder.T (78793%num))) &&
 hit 79494%num (@Eprim_unop VarOrder.T (Uextr 9 9) (@Eref VarOrder.T (79537%num))) &&
 hit 78810%num (@Eref VarOrder.T (79494%num)) &&
 hit 79492%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79493%num)) (@Eref VarOrder.T (78810%num))) &&
 hit 79500%num (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (79537%num))) &&
 hit 78798%num (@Eref VarOrder.T (79500%num)) &&
 hit 79499%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (79537%num))) &&
 hit 78797%num (@Eref VarOrder.T (79499%num)) &&
 hit 79497%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78798%num)) (@Eref VarOrder.T (78797%num))) &&
 hit 79498%num (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (79537%num))) &&
 hit 78796%num (@Eref VarOrder.T (79498%num)) &&
 hit 79491%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79497%num)) (@Eref VarOrder.T (78796%num))) &&
 hit 79490%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79492%num)) (@Eref VarOrder.T (79491%num))) &&
 hit 79506%num (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (79537%num))) &&
 hit 78804%num (@Eref VarOrder.T (79506%num)) &&
 hit 79505%num (@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (79537%num))) &&
 hit 78803%num (@Eref VarOrder.T (79505%num)) &&
 hit 79503%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78804%num)) (@Eref VarOrder.T (78803%num))) &&
 hit 79504%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (79537%num))) &&
 hit 78802%num (@Eref VarOrder.T (79504%num)) &&
 hit 79502%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79503%num)) (@Eref VarOrder.T (78802%num))) &&
 hit 79510%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (79537%num))) &&
 hit 78808%num (@Eref VarOrder.T (79510%num)) &&
 hit 79509%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (79537%num))) &&
 hit 78807%num (@Eref VarOrder.T (79509%num)) &&
 hit 79507%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78808%num)) (@Eref VarOrder.T (78807%num))) &&
 hit 79508%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (79537%num))) &&
 hit 78806%num (@Eref VarOrder.T (79508%num)) &&
 hit 79501%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79507%num)) (@Eref VarOrder.T (78806%num))) &&
 hit 79489%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79502%num)) (@Eref VarOrder.T (79501%num))) &&
 hit 79420%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79490%num)) (@Eref VarOrder.T (79489%num))) &&
 hit 79483%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78794%num)) (@Eref VarOrder.T (78793%num))) &&
 hit 79482%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79483%num)) (@Eref VarOrder.T (78810%num))) &&
 hit 79484%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78798%num)) (@Eref VarOrder.T (78797%num))) &&
 hit 79481%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79484%num)) (@Eref VarOrder.T (78796%num))) &&
 hit 79480%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79482%num)) (@Eref VarOrder.T (79481%num))) &&
 hit 79487%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78804%num)) (@Eref VarOrder.T (78803%num))) &&
 hit 79486%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79487%num)) (@Eref VarOrder.T (78802%num))) &&
 hit 79488%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78808%num)) (@Eref VarOrder.T (78807%num))) &&
 hit 79485%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79488%num)) (@Eref VarOrder.T (78806%num))) &&
 hit 79479%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79486%num)) (@Eref VarOrder.T (79485%num))) &&
 hit 79365%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79480%num)) (@Eref VarOrder.T (79479%num))).
Lemma bound: checked=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp ForwardNodes.ForwardNodes.dictionary.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma actual:
 Store.acc 79420%num s=low 12 (Store.acc 76587%num s) /\
 Store.acc 79365%num s=low 12 (Store.acc 76587%num s).
Proof.
 have [T79537 V79537]:=CSRPortPendingInputs.CSRPortPendingInputs.actual snap.
 have L:=size_low 12 (Store.acc 76587%num s).
 rewrite -V79537 in L |- *.
 move:L. case L0:(Store.acc 79537%num s)=>[|b0 xs];first discriminate.
 case:xs L0=>[|b1 xs] L0;first discriminate.
 case:xs L0=>[|b2 xs] L0;first discriminate.
 case:xs L0=>[|b3 xs] L0;first discriminate.
 case:xs L0=>[|b4 xs] L0;first discriminate.
 case:xs L0=>[|b5 xs] L0;first discriminate.
 case:xs L0=>[|b6 xs] L0;first discriminate.
 case:xs L0=>[|b7 xs] L0;first discriminate.
 case:xs L0=>[|b8 xs] L0;first discriminate.
 case:xs L0=>[|b9 xs] L0;first discriminate.
 case:xs L0=>[|b10 xs] L0;first discriminate.
 case:xs L0=>[|b11 xs] L0;first discriminate.
 case:xs L0=>[|a xs] L0;last discriminate. move=> _.
 have Hits:=bound. unfold checked in Hits.
 have [Tail79365 H79365]:=andP Hits. clear Hits. rename Tail79365 into Hits.
 have [Tail79479 H79479]:=andP Hits. clear Hits. rename Tail79479 into Hits.
 have [Tail79485 H79485]:=andP Hits. clear Hits. rename Tail79485 into Hits.
 have [Tail79488 H79488]:=andP Hits. clear Hits. rename Tail79488 into Hits.
 have [Tail79486 H79486]:=andP Hits. clear Hits. rename Tail79486 into Hits.
 have [Tail79487 H79487]:=andP Hits. clear Hits. rename Tail79487 into Hits.
 have [Tail79480 H79480]:=andP Hits. clear Hits. rename Tail79480 into Hits.
 have [Tail79481 H79481]:=andP Hits. clear Hits. rename Tail79481 into Hits.
 have [Tail79484 H79484]:=andP Hits. clear Hits. rename Tail79484 into Hits.
 have [Tail79482 H79482]:=andP Hits. clear Hits. rename Tail79482 into Hits.
 have [Tail79483 H79483]:=andP Hits. clear Hits. rename Tail79483 into Hits.
 have [Tail79420 H79420]:=andP Hits. clear Hits. rename Tail79420 into Hits.
 have [Tail79489 H79489]:=andP Hits. clear Hits. rename Tail79489 into Hits.
 have [Tail79501 H79501]:=andP Hits. clear Hits. rename Tail79501 into Hits.
 have [Tail78806 H78806]:=andP Hits. clear Hits. rename Tail78806 into Hits.
 have [Tail79508 H79508]:=andP Hits. clear Hits. rename Tail79508 into Hits.
 have [Tail79507 H79507]:=andP Hits. clear Hits. rename Tail79507 into Hits.
 have [Tail78807 H78807]:=andP Hits. clear Hits. rename Tail78807 into Hits.
 have [Tail79509 H79509]:=andP Hits. clear Hits. rename Tail79509 into Hits.
 have [Tail78808 H78808]:=andP Hits. clear Hits. rename Tail78808 into Hits.
 have [Tail79510 H79510]:=andP Hits. clear Hits. rename Tail79510 into Hits.
 have [Tail79502 H79502]:=andP Hits. clear Hits. rename Tail79502 into Hits.
 have [Tail78802 H78802]:=andP Hits. clear Hits. rename Tail78802 into Hits.
 have [Tail79504 H79504]:=andP Hits. clear Hits. rename Tail79504 into Hits.
 have [Tail79503 H79503]:=andP Hits. clear Hits. rename Tail79503 into Hits.
 have [Tail78803 H78803]:=andP Hits. clear Hits. rename Tail78803 into Hits.
 have [Tail79505 H79505]:=andP Hits. clear Hits. rename Tail79505 into Hits.
 have [Tail78804 H78804]:=andP Hits. clear Hits. rename Tail78804 into Hits.
 have [Tail79506 H79506]:=andP Hits. clear Hits. rename Tail79506 into Hits.
 have [Tail79490 H79490]:=andP Hits. clear Hits. rename Tail79490 into Hits.
 have [Tail79491 H79491]:=andP Hits. clear Hits. rename Tail79491 into Hits.
 have [Tail78796 H78796]:=andP Hits. clear Hits. rename Tail78796 into Hits.
 have [Tail79498 H79498]:=andP Hits. clear Hits. rename Tail79498 into Hits.
 have [Tail79497 H79497]:=andP Hits. clear Hits. rename Tail79497 into Hits.
 have [Tail78797 H78797]:=andP Hits. clear Hits. rename Tail78797 into Hits.
 have [Tail79499 H79499]:=andP Hits. clear Hits. rename Tail79499 into Hits.
 have [Tail78798 H78798]:=andP Hits. clear Hits. rename Tail78798 into Hits.
 have [Tail79500 H79500]:=andP Hits. clear Hits. rename Tail79500 into Hits.
 have [Tail79492 H79492]:=andP Hits. clear Hits. rename Tail79492 into Hits.
 have [Tail78810 H78810]:=andP Hits. clear Hits. rename Tail78810 into Hits.
 have [Tail79494 H79494]:=andP Hits. clear Hits. rename Tail79494 into Hits.
 have [Tail79493 H79493]:=andP Hits. clear Hits. rename Tail79493 into Hits.
 have [Tail78793 H78793]:=andP Hits. clear Hits. rename Tail78793 into Hits.
 have [Tail79495 H79495]:=andP Hits. clear Hits. rename Tail79495 into Hits.
 have [Tail78794 H78794]:=andP Hits. clear Hits. rename Tail78794 into Hits.
 rename Hits into H79496.
 have [T79496 V79496]:=read snap _ _ H79496 Logic.eq_refl.
 change (Store.acc 79496%num s=C.fit (Fuint 1) (extract 11 11 (Store.acc 79537%num s))) in V79496. rewrite L0 in V79496.
 change (Store.acc 79496%num s=[::b11]) in V79496.
 have [T78794 V78794]:=read snap _ _ H78794 Logic.eq_refl.
 rewrite T.value_ref in V78794. cbn [E.type_of_fexpr] in T78794, V78794. rewrite T79496 in T78794 V78794.
 rewrite V79496 in V78794.
 change (Store.acc 78794%num s=[::b11]) in V78794.
 have [T79495 V79495]:=read snap _ _ H79495 Logic.eq_refl.
 change (Store.acc 79495%num s=C.fit (Fuint 1) (extract 10 10 (Store.acc 79537%num s))) in V79495. rewrite L0 in V79495.
 change (Store.acc 79495%num s=[::b10]) in V79495.
 have [T78793 V78793]:=read snap _ _ H78793 Logic.eq_refl.
 rewrite T.value_ref in V78793. cbn [E.type_of_fexpr] in T78793, V78793. rewrite T79495 in T78793 V78793.
 rewrite V79495 in V78793.
 change (Store.acc 78793%num s=[::b10]) in V78793.
 have [T79493 V79493]:=read snap _ _ H79493 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79493. cbn [E.type_of_fexpr] in T79493, V79493.
 rewrite T78794 T78793 in T79493 V79493.
 rewrite V78794 in V79493.
 rewrite V78793 in V79493.
 change (Store.acc 79493%num s=[::b10;b11]) in V79493.
 have [T79494 V79494]:=read snap _ _ H79494 Logic.eq_refl.
 change (Store.acc 79494%num s=C.fit (Fuint 1) (extract 9 9 (Store.acc 79537%num s))) in V79494. rewrite L0 in V79494.
 change (Store.acc 79494%num s=[::b9]) in V79494.
 have [T78810 V78810]:=read snap _ _ H78810 Logic.eq_refl.
 rewrite T.value_ref in V78810. cbn [E.type_of_fexpr] in T78810, V78810. rewrite T79494 in T78810 V78810.
 rewrite V79494 in V78810.
 change (Store.acc 78810%num s=[::b9]) in V78810.
 have [T79492 V79492]:=read snap _ _ H79492 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79492. cbn [E.type_of_fexpr] in T79492, V79492.
 rewrite T79493 T78810 in T79492 V79492.
 rewrite V79493 in V79492.
 rewrite V78810 in V79492.
 change (Store.acc 79492%num s=[::b9;b10;b11]) in V79492.
 have [T79500 V79500]:=read snap _ _ H79500 Logic.eq_refl.
 change (Store.acc 79500%num s=C.fit (Fuint 1) (extract 8 8 (Store.acc 79537%num s))) in V79500. rewrite L0 in V79500.
 change (Store.acc 79500%num s=[::b8]) in V79500.
 have [T78798 V78798]:=read snap _ _ H78798 Logic.eq_refl.
 rewrite T.value_ref in V78798. cbn [E.type_of_fexpr] in T78798, V78798. rewrite T79500 in T78798 V78798.
 rewrite V79500 in V78798.
 change (Store.acc 78798%num s=[::b8]) in V78798.
 have [T79499 V79499]:=read snap _ _ H79499 Logic.eq_refl.
 change (Store.acc 79499%num s=C.fit (Fuint 1) (extract 7 7 (Store.acc 79537%num s))) in V79499. rewrite L0 in V79499.
 change (Store.acc 79499%num s=[::b7]) in V79499.
 have [T78797 V78797]:=read snap _ _ H78797 Logic.eq_refl.
 rewrite T.value_ref in V78797. cbn [E.type_of_fexpr] in T78797, V78797. rewrite T79499 in T78797 V78797.
 rewrite V79499 in V78797.
 change (Store.acc 78797%num s=[::b7]) in V78797.
 have [T79497 V79497]:=read snap _ _ H79497 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79497. cbn [E.type_of_fexpr] in T79497, V79497.
 rewrite T78798 T78797 in T79497 V79497.
 rewrite V78798 in V79497.
 rewrite V78797 in V79497.
 change (Store.acc 79497%num s=[::b7;b8]) in V79497.
 have [T79498 V79498]:=read snap _ _ H79498 Logic.eq_refl.
 change (Store.acc 79498%num s=C.fit (Fuint 1) (extract 6 6 (Store.acc 79537%num s))) in V79498. rewrite L0 in V79498.
 change (Store.acc 79498%num s=[::b6]) in V79498.
 have [T78796 V78796]:=read snap _ _ H78796 Logic.eq_refl.
 rewrite T.value_ref in V78796. cbn [E.type_of_fexpr] in T78796, V78796. rewrite T79498 in T78796 V78796.
 rewrite V79498 in V78796.
 change (Store.acc 78796%num s=[::b6]) in V78796.
 have [T79491 V79491]:=read snap _ _ H79491 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79491. cbn [E.type_of_fexpr] in T79491, V79491.
 rewrite T79497 T78796 in T79491 V79491.
 rewrite V79497 in V79491.
 rewrite V78796 in V79491.
 change (Store.acc 79491%num s=[::b6;b7;b8]) in V79491.
 have [T79490 V79490]:=read snap _ _ H79490 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79490. cbn [E.type_of_fexpr] in T79490, V79490.
 rewrite T79492 T79491 in T79490 V79490.
 rewrite V79492 in V79490.
 rewrite V79491 in V79490.
 change (Store.acc 79490%num s=[::b6;b7;b8;b9;b10;b11]) in V79490.
 have [T79506 V79506]:=read snap _ _ H79506 Logic.eq_refl.
 change (Store.acc 79506%num s=C.fit (Fuint 1) (extract 5 5 (Store.acc 79537%num s))) in V79506. rewrite L0 in V79506.
 change (Store.acc 79506%num s=[::b5]) in V79506.
 have [T78804 V78804]:=read snap _ _ H78804 Logic.eq_refl.
 rewrite T.value_ref in V78804. cbn [E.type_of_fexpr] in T78804, V78804. rewrite T79506 in T78804 V78804.
 rewrite V79506 in V78804.
 change (Store.acc 78804%num s=[::b5]) in V78804.
 have [T79505 V79505]:=read snap _ _ H79505 Logic.eq_refl.
 change (Store.acc 79505%num s=C.fit (Fuint 1) (extract 4 4 (Store.acc 79537%num s))) in V79505. rewrite L0 in V79505.
 change (Store.acc 79505%num s=[::b4]) in V79505.
 have [T78803 V78803]:=read snap _ _ H78803 Logic.eq_refl.
 rewrite T.value_ref in V78803. cbn [E.type_of_fexpr] in T78803, V78803. rewrite T79505 in T78803 V78803.
 rewrite V79505 in V78803.
 change (Store.acc 78803%num s=[::b4]) in V78803.
 have [T79503 V79503]:=read snap _ _ H79503 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79503. cbn [E.type_of_fexpr] in T79503, V79503.
 rewrite T78804 T78803 in T79503 V79503.
 rewrite V78804 in V79503.
 rewrite V78803 in V79503.
 change (Store.acc 79503%num s=[::b4;b5]) in V79503.
 have [T79504 V79504]:=read snap _ _ H79504 Logic.eq_refl.
 change (Store.acc 79504%num s=C.fit (Fuint 1) (extract 3 3 (Store.acc 79537%num s))) in V79504. rewrite L0 in V79504.
 change (Store.acc 79504%num s=[::b3]) in V79504.
 have [T78802 V78802]:=read snap _ _ H78802 Logic.eq_refl.
 rewrite T.value_ref in V78802. cbn [E.type_of_fexpr] in T78802, V78802. rewrite T79504 in T78802 V78802.
 rewrite V79504 in V78802.
 change (Store.acc 78802%num s=[::b3]) in V78802.
 have [T79502 V79502]:=read snap _ _ H79502 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79502. cbn [E.type_of_fexpr] in T79502, V79502.
 rewrite T79503 T78802 in T79502 V79502.
 rewrite V79503 in V79502.
 rewrite V78802 in V79502.
 change (Store.acc 79502%num s=[::b3;b4;b5]) in V79502.
 have [T79510 V79510]:=read snap _ _ H79510 Logic.eq_refl.
 change (Store.acc 79510%num s=C.fit (Fuint 1) (extract 2 2 (Store.acc 79537%num s))) in V79510. rewrite L0 in V79510.
 change (Store.acc 79510%num s=[::b2]) in V79510.
 have [T78808 V78808]:=read snap _ _ H78808 Logic.eq_refl.
 rewrite T.value_ref in V78808. cbn [E.type_of_fexpr] in T78808, V78808. rewrite T79510 in T78808 V78808.
 rewrite V79510 in V78808.
 change (Store.acc 78808%num s=[::b2]) in V78808.
 have [T79509 V79509]:=read snap _ _ H79509 Logic.eq_refl.
 change (Store.acc 79509%num s=C.fit (Fuint 1) (extract 1 1 (Store.acc 79537%num s))) in V79509. rewrite L0 in V79509.
 change (Store.acc 79509%num s=[::b1]) in V79509.
 have [T78807 V78807]:=read snap _ _ H78807 Logic.eq_refl.
 rewrite T.value_ref in V78807. cbn [E.type_of_fexpr] in T78807, V78807. rewrite T79509 in T78807 V78807.
 rewrite V79509 in V78807.
 change (Store.acc 78807%num s=[::b1]) in V78807.
 have [T79507 V79507]:=read snap _ _ H79507 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79507. cbn [E.type_of_fexpr] in T79507, V79507.
 rewrite T78808 T78807 in T79507 V79507.
 rewrite V78808 in V79507.
 rewrite V78807 in V79507.
 change (Store.acc 79507%num s=[::b1;b2]) in V79507.
 have [T79508 V79508]:=read snap _ _ H79508 Logic.eq_refl.
 change (Store.acc 79508%num s=C.fit (Fuint 1) (extract 0 0 (Store.acc 79537%num s))) in V79508. rewrite L0 in V79508.
 change (Store.acc 79508%num s=[::b0]) in V79508.
 have [T78806 V78806]:=read snap _ _ H78806 Logic.eq_refl.
 rewrite T.value_ref in V78806. cbn [E.type_of_fexpr] in T78806, V78806. rewrite T79508 in T78806 V78806.
 rewrite V79508 in V78806.
 change (Store.acc 78806%num s=[::b0]) in V78806.
 have [T79501 V79501]:=read snap _ _ H79501 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79501. cbn [E.type_of_fexpr] in T79501, V79501.
 rewrite T79507 T78806 in T79501 V79501.
 rewrite V79507 in V79501.
 rewrite V78806 in V79501.
 change (Store.acc 79501%num s=[::b0;b1;b2]) in V79501.
 have [T79489 V79489]:=read snap _ _ H79489 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79489. cbn [E.type_of_fexpr] in T79489, V79489.
 rewrite T79502 T79501 in T79489 V79489.
 rewrite V79502 in V79489.
 rewrite V79501 in V79489.
 change (Store.acc 79489%num s=[::b0;b1;b2;b3;b4;b5]) in V79489.
 have [T79420 V79420]:=read snap _ _ H79420 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79420. cbn [E.type_of_fexpr] in T79420, V79420.
 rewrite T79490 T79489 in T79420 V79420.
 rewrite V79490 in V79420.
 rewrite V79489 in V79420.
 change (Store.acc 79420%num s=[::b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11]) in V79420.
 have [T79483 V79483]:=read snap _ _ H79483 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79483. cbn [E.type_of_fexpr] in T79483, V79483.
 rewrite T78794 T78793 in T79483 V79483.
 rewrite V78794 in V79483.
 rewrite V78793 in V79483.
 change (Store.acc 79483%num s=[::b10;b11]) in V79483.
 have [T79482 V79482]:=read snap _ _ H79482 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79482. cbn [E.type_of_fexpr] in T79482, V79482.
 rewrite T79483 T78810 in T79482 V79482.
 rewrite V79483 in V79482.
 rewrite V78810 in V79482.
 change (Store.acc 79482%num s=[::b9;b10;b11]) in V79482.
 have [T79484 V79484]:=read snap _ _ H79484 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79484. cbn [E.type_of_fexpr] in T79484, V79484.
 rewrite T78798 T78797 in T79484 V79484.
 rewrite V78798 in V79484.
 rewrite V78797 in V79484.
 change (Store.acc 79484%num s=[::b7;b8]) in V79484.
 have [T79481 V79481]:=read snap _ _ H79481 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79481. cbn [E.type_of_fexpr] in T79481, V79481.
 rewrite T79484 T78796 in T79481 V79481.
 rewrite V79484 in V79481.
 rewrite V78796 in V79481.
 change (Store.acc 79481%num s=[::b6;b7;b8]) in V79481.
 have [T79480 V79480]:=read snap _ _ H79480 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79480. cbn [E.type_of_fexpr] in T79480, V79480.
 rewrite T79482 T79481 in T79480 V79480.
 rewrite V79482 in V79480.
 rewrite V79481 in V79480.
 change (Store.acc 79480%num s=[::b6;b7;b8;b9;b10;b11]) in V79480.
 have [T79487 V79487]:=read snap _ _ H79487 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79487. cbn [E.type_of_fexpr] in T79487, V79487.
 rewrite T78804 T78803 in T79487 V79487.
 rewrite V78804 in V79487.
 rewrite V78803 in V79487.
 change (Store.acc 79487%num s=[::b4;b5]) in V79487.
 have [T79486 V79486]:=read snap _ _ H79486 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79486. cbn [E.type_of_fexpr] in T79486, V79486.
 rewrite T79487 T78802 in T79486 V79486.
 rewrite V79487 in V79486.
 rewrite V78802 in V79486.
 change (Store.acc 79486%num s=[::b3;b4;b5]) in V79486.
 have [T79488 V79488]:=read snap _ _ H79488 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79488. cbn [E.type_of_fexpr] in T79488, V79488.
 rewrite T78808 T78807 in T79488 V79488.
 rewrite V78808 in V79488.
 rewrite V78807 in V79488.
 change (Store.acc 79488%num s=[::b1;b2]) in V79488.
 have [T79485 V79485]:=read snap _ _ H79485 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79485. cbn [E.type_of_fexpr] in T79485, V79485.
 rewrite T79488 T78806 in T79485 V79485.
 rewrite V79488 in V79485.
 rewrite V78806 in V79485.
 change (Store.acc 79485%num s=[::b0;b1;b2]) in V79485.
 have [T79479 V79479]:=read snap _ _ H79479 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79479. cbn [E.type_of_fexpr] in T79479, V79479.
 rewrite T79486 T79485 in T79479 V79479.
 rewrite V79486 in V79479.
 rewrite V79485 in V79479.
 change (Store.acc 79479%num s=[::b0;b1;b2;b3;b4;b5]) in V79479.
 have [T79365 V79365]:=read snap _ _ H79365 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V79365. cbn [E.type_of_fexpr] in T79365, V79365.
 rewrite T79480 T79479 in T79365 V79365.
 rewrite V79480 in V79365.
 rewrite V79479 in V79365.
 change (Store.acc 79365%num s=[::b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11]) in V79365.
 exact (conj V79420 V79365).
Qed.
End Runtime.
Print Assumptions actual.
End CSRPortPendingPack.
