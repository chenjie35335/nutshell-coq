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
Module MemoryPayloadModeMask.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFJointBits
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition cmp k mode n bits:=C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp k) (Fuint 2) (Fuint n) mode bits).
Definition combine k u v:=C.fit (Fuint 1) (LoFirrtl.ebinop_op k (Fuint 1) (Fuint 1) u v).
Definition allow mode flag n target:=combine Bor (combine Band (cmp Beq mode n target) flag) (cmp Blt mode n target).
Definition check s i:=let mode:=Store.acc 76658%num s in
 if is_zero (extract i i (Store.acc 78733%num s)) then
 allow mode (extract 3 3 (Store.acc 79523%num s)) 2 [::true;true]
 else allow mode (extract 1 1 (Store.acc 79523%num s)) 1 [::true].
Definition mask s:=(((check s 0++(check s 1++check s 2))++(check s 3++(check s 4++check s 5)))++((check s 6++(check s 7++check s 8))++(check s 9++(check s 10++check s 11)))).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma comparison x k n word:hit x (bin (Bcomp k) (ref 76658%num) (num n word)) ->size word=n ->
 good te s x 1 (cmp k (Store.acc 76658%num s) n word).
Proof.
 move=> H Len. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /ref /num value_binary value_ref value_literal in V.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in T,V.
 rewrite (CSRPortModeTypes.CSRPortModeTypes.t76658 snap) in T V. rewrite Len subnn zext0 in V.
 split;first exact T. split;first exact V. by rewrite /cmp fit_uint_low size_low.
Qed.
Lemma mergeBor x y z a b:hit x (bin Bor (ref y) (ref z)) ->
 good te s y 1 a ->good te s z 1 b ->good te s x 1 (combine Bor a b).
Proof.
 move=> H [Y [A _]] [Z [B _]]. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /ref value_binary !value_ref in V.
 cbn [bin ref LoFirrtl.type_of_fexpr] in T,V. rewrite Y Z in T V.
 rewrite A B in V. split;first exact T. split;first exact V. by rewrite /combine fit_uint_low size_low.
Qed.
Lemma mergeBand x y z a b:hit x (bin Band (ref y) (ref z)) ->
 good te s y 1 a ->good te s z 1 b ->good te s x 1 (combine Band a b).
Proof.
 move=> H [Y [A _]] [Z [B _]]. have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /bin /ref value_binary !value_ref in V.
 cbn [bin ref LoFirrtl.type_of_fexpr] in T,V. rewrite Y Z in T V.
 rewrite A B in V. split;first exact T. split;first exact V. by rewrite /combine fit_uint_low size_low.
Qed.
Lemma choose x y z w c a b:hit x (gate (ref y) (ref z) (ref w)) ->
 good te s y 1 c ->good te s z 1 a ->good te s w 1 b ->
 good te s x 1 (if is_zero c then b else a).
Proof.
 move=> H [Y [E _]] [Z [A LA]] [W [B LB]].
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ H Logic.eq_refl.
 rewrite /gate /ref value_mux !value_ref in V.
 cbn [gate ref LoFirrtl.type_of_fexpr] in T,V. rewrite Z W in T V.
 rewrite E A B in V. split;first exact T.
 case:(is_zero c) in V *.
 - change (Store.acc x s=C.fit (Fuint 1) (zext 0 b)) in V. rewrite zext0 (fit_at_width _ _ LB) in V. exact (conj V LB).
 change (Store.acc x s=C.fit (Fuint 1) (zext 0 a)) in V. rewrite zext0 (fit_at_width _ _ LA) in V. exact (conj V LA).
Qed.
Theorem actual:Store.acc 78561%num s=mask s.
Proof.
 have H78623:hit 78623%num (@Eprim_unop VarOrder.T (Uextr 11 11) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78623:=raw snap _ _ _ _ H78623.
 have H78631:hit 78631%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78631:=comparison _ _ _ _ H78631 Logic.eq_refl.
 have H78732:hit 78732%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (79523%num))) by vm_compute;reflexivity.
 have V78732:=raw snap _ _ _ _ H78732.
 have H78630:hit 78630%num (@Eref VarOrder.T (78732%num)) by vm_compute;reflexivity.
 have V78630:=alias snap _ _ _ _ H78630 V78732.
 have H78629:hit 78629%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78631%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78629:=mergeBand _ _ _ _ _ H78629 V78631 V78630.
 have H78628:hit 78628%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78628:=comparison _ _ _ _ H78628 Logic.eq_refl.
 have H78622:hit 78622%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78629%num)) (@Eref VarOrder.T (78628%num))) by vm_compute;reflexivity.
 have V78622:=mergeBor _ _ _ _ _ H78622 V78629 V78628.
 have H78627:hit 78627%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78627:=comparison _ _ _ _ H78627 Logic.eq_refl.
 have H78728:hit 78728%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (79523%num))) by vm_compute;reflexivity.
 have V78728:=raw snap _ _ _ _ H78728.
 have H78626:hit 78626%num (@Eref VarOrder.T (78728%num)) by vm_compute;reflexivity.
 have V78626:=alias snap _ _ _ _ H78626 V78728.
 have H78625:hit 78625%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78627%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78625:=mergeBand _ _ _ _ _ H78625 V78627 V78626.
 have H78624:hit 78624%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78624:=comparison _ _ _ _ H78624 Logic.eq_refl.
 have H78621:hit 78621%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78625%num)) (@Eref VarOrder.T (78624%num))) by vm_compute;reflexivity.
 have V78621:=mergeBor _ _ _ _ _ H78621 V78625 V78624.
 have H78573:hit 78573%num (@Emux VarOrder.T (@Eref VarOrder.T (78623%num)) (@Eref VarOrder.T (78622%num)) (@Eref VarOrder.T (78621%num))) by vm_compute;reflexivity.
 have V78573:=choose _ _ _ _ _ _ _ H78573 V78623 V78622 V78621.
 have H78571:hit 78571%num (@Eref VarOrder.T (78573%num)) by vm_compute;reflexivity.
 have V78571:=alias snap _ _ _ _ H78571 V78573.
 have H78634:hit 78634%num (@Eprim_unop VarOrder.T (Uextr 10 10) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78634:=raw snap _ _ _ _ H78634.
 have H78640:hit 78640%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78640:=comparison _ _ _ _ H78640 Logic.eq_refl.
 have H78639:hit 78639%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78640%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78639:=mergeBand _ _ _ _ _ H78639 V78640 V78630.
 have H78638:hit 78638%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78638:=comparison _ _ _ _ H78638 Logic.eq_refl.
 have H78633:hit 78633%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78639%num)) (@Eref VarOrder.T (78638%num))) by vm_compute;reflexivity.
 have V78633:=mergeBor _ _ _ _ _ H78633 V78639 V78638.
 have H78637:hit 78637%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78637:=comparison _ _ _ _ H78637 Logic.eq_refl.
 have H78636:hit 78636%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78637%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78636:=mergeBand _ _ _ _ _ H78636 V78637 V78626.
 have H78635:hit 78635%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78635:=comparison _ _ _ _ H78635 Logic.eq_refl.
 have H78632:hit 78632%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78636%num)) (@Eref VarOrder.T (78635%num))) by vm_compute;reflexivity.
 have V78632:=mergeBor _ _ _ _ _ H78632 V78636 V78635.
 have H78572:hit 78572%num (@Emux VarOrder.T (@Eref VarOrder.T (78634%num)) (@Eref VarOrder.T (78633%num)) (@Eref VarOrder.T (78632%num))) by vm_compute;reflexivity.
 have V78572:=choose _ _ _ _ _ _ _ H78572 V78634 V78633 V78632.
 have H78570:hit 78570%num (@Eref VarOrder.T (78572%num)) by vm_compute;reflexivity.
 have V78570:=alias snap _ _ _ _ H78570 V78572.
 have H78568:hit 78568%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78571%num)) (@Eref VarOrder.T (78570%num))) by vm_compute;reflexivity.
 have V78568:=cat2 snap _ _ _ _ _ _ _ H78568 V78571 V78570.
 have H78643:hit 78643%num (@Eprim_unop VarOrder.T (Uextr 9 9) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78643:=raw snap _ _ _ _ H78643.
 have H78649:hit 78649%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78649:=comparison _ _ _ _ H78649 Logic.eq_refl.
 have H78648:hit 78648%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78649%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78648:=mergeBand _ _ _ _ _ H78648 V78649 V78630.
 have H78647:hit 78647%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78647:=comparison _ _ _ _ H78647 Logic.eq_refl.
 have H78642:hit 78642%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78648%num)) (@Eref VarOrder.T (78647%num))) by vm_compute;reflexivity.
 have V78642:=mergeBor _ _ _ _ _ H78642 V78648 V78647.
 have H78646:hit 78646%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78646:=comparison _ _ _ _ H78646 Logic.eq_refl.
 have H78645:hit 78645%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78646%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78645:=mergeBand _ _ _ _ _ H78645 V78646 V78626.
 have H78644:hit 78644%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78644:=comparison _ _ _ _ H78644 Logic.eq_refl.
 have H78641:hit 78641%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78645%num)) (@Eref VarOrder.T (78644%num))) by vm_compute;reflexivity.
 have V78641:=mergeBor _ _ _ _ _ H78641 V78645 V78644.
 have H78569:hit 78569%num (@Emux VarOrder.T (@Eref VarOrder.T (78643%num)) (@Eref VarOrder.T (78642%num)) (@Eref VarOrder.T (78641%num))) by vm_compute;reflexivity.
 have V78569:=choose _ _ _ _ _ _ _ H78569 V78643 V78642 V78641.
 have H78567:hit 78567%num (@Eref VarOrder.T (78569%num)) by vm_compute;reflexivity.
 have V78567:=alias snap _ _ _ _ H78567 V78569.
 have H78566:hit 78566%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78568%num)) (@Eref VarOrder.T (78567%num))) by vm_compute;reflexivity.
 have V78566:=cat2 snap _ _ _ _ _ _ _ H78566 V78568 V78567.
 have H78652:hit 78652%num (@Eprim_unop VarOrder.T (Uextr 8 8) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78652:=raw snap _ _ _ _ H78652.
 have H78658:hit 78658%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78658:=comparison _ _ _ _ H78658 Logic.eq_refl.
 have H78657:hit 78657%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78658%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78657:=mergeBand _ _ _ _ _ H78657 V78658 V78630.
 have H78656:hit 78656%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78656:=comparison _ _ _ _ H78656 Logic.eq_refl.
 have H78651:hit 78651%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78657%num)) (@Eref VarOrder.T (78656%num))) by vm_compute;reflexivity.
 have V78651:=mergeBor _ _ _ _ _ H78651 V78657 V78656.
 have H78655:hit 78655%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78655:=comparison _ _ _ _ H78655 Logic.eq_refl.
 have H78654:hit 78654%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78655%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78654:=mergeBand _ _ _ _ _ H78654 V78655 V78626.
 have H78653:hit 78653%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78653:=comparison _ _ _ _ H78653 Logic.eq_refl.
 have H78650:hit 78650%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78654%num)) (@Eref VarOrder.T (78653%num))) by vm_compute;reflexivity.
 have V78650:=mergeBor _ _ _ _ _ H78650 V78654 V78653.
 have H78580:hit 78580%num (@Emux VarOrder.T (@Eref VarOrder.T (78652%num)) (@Eref VarOrder.T (78651%num)) (@Eref VarOrder.T (78650%num))) by vm_compute;reflexivity.
 have V78580:=choose _ _ _ _ _ _ _ H78580 V78652 V78651 V78650.
 have H78578:hit 78578%num (@Eref VarOrder.T (78580%num)) by vm_compute;reflexivity.
 have V78578:=alias snap _ _ _ _ H78578 V78580.
 have H78661:hit 78661%num (@Eprim_unop VarOrder.T (Uextr 7 7) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78661:=raw snap _ _ _ _ H78661.
 have H78667:hit 78667%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78667:=comparison _ _ _ _ H78667 Logic.eq_refl.
 have H78666:hit 78666%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78667%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78666:=mergeBand _ _ _ _ _ H78666 V78667 V78630.
 have H78665:hit 78665%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78665:=comparison _ _ _ _ H78665 Logic.eq_refl.
 have H78660:hit 78660%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78666%num)) (@Eref VarOrder.T (78665%num))) by vm_compute;reflexivity.
 have V78660:=mergeBor _ _ _ _ _ H78660 V78666 V78665.
 have H78664:hit 78664%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78664:=comparison _ _ _ _ H78664 Logic.eq_refl.
 have H78663:hit 78663%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78664%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78663:=mergeBand _ _ _ _ _ H78663 V78664 V78626.
 have H78662:hit 78662%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78662:=comparison _ _ _ _ H78662 Logic.eq_refl.
 have H78659:hit 78659%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78663%num)) (@Eref VarOrder.T (78662%num))) by vm_compute;reflexivity.
 have V78659:=mergeBor _ _ _ _ _ H78659 V78663 V78662.
 have H78579:hit 78579%num (@Emux VarOrder.T (@Eref VarOrder.T (78661%num)) (@Eref VarOrder.T (78660%num)) (@Eref VarOrder.T (78659%num))) by vm_compute;reflexivity.
 have V78579:=choose _ _ _ _ _ _ _ H78579 V78661 V78660 V78659.
 have H78577:hit 78577%num (@Eref VarOrder.T (78579%num)) by vm_compute;reflexivity.
 have V78577:=alias snap _ _ _ _ H78577 V78579.
 have H78575:hit 78575%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78578%num)) (@Eref VarOrder.T (78577%num))) by vm_compute;reflexivity.
 have V78575:=cat2 snap _ _ _ _ _ _ _ H78575 V78578 V78577.
 have H78670:hit 78670%num (@Eprim_unop VarOrder.T (Uextr 6 6) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78670:=raw snap _ _ _ _ H78670.
 have H78676:hit 78676%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78676:=comparison _ _ _ _ H78676 Logic.eq_refl.
 have H78675:hit 78675%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78676%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78675:=mergeBand _ _ _ _ _ H78675 V78676 V78630.
 have H78674:hit 78674%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78674:=comparison _ _ _ _ H78674 Logic.eq_refl.
 have H78669:hit 78669%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78675%num)) (@Eref VarOrder.T (78674%num))) by vm_compute;reflexivity.
 have V78669:=mergeBor _ _ _ _ _ H78669 V78675 V78674.
 have H78673:hit 78673%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78673:=comparison _ _ _ _ H78673 Logic.eq_refl.
 have H78672:hit 78672%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78673%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78672:=mergeBand _ _ _ _ _ H78672 V78673 V78626.
 have H78671:hit 78671%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78671:=comparison _ _ _ _ H78671 Logic.eq_refl.
 have H78668:hit 78668%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78672%num)) (@Eref VarOrder.T (78671%num))) by vm_compute;reflexivity.
 have V78668:=mergeBor _ _ _ _ _ H78668 V78672 V78671.
 have H78576:hit 78576%num (@Emux VarOrder.T (@Eref VarOrder.T (78670%num)) (@Eref VarOrder.T (78669%num)) (@Eref VarOrder.T (78668%num))) by vm_compute;reflexivity.
 have V78576:=choose _ _ _ _ _ _ _ H78576 V78670 V78669 V78668.
 have H78574:hit 78574%num (@Eref VarOrder.T (78576%num)) by vm_compute;reflexivity.
 have V78574:=alias snap _ _ _ _ H78574 V78576.
 have H78565:hit 78565%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78575%num)) (@Eref VarOrder.T (78574%num))) by vm_compute;reflexivity.
 have V78565:=cat2 snap _ _ _ _ _ _ _ H78565 V78575 V78574.
 have H78564:hit 78564%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78566%num)) (@Eref VarOrder.T (78565%num))) by vm_compute;reflexivity.
 have V78564:=cat2 snap _ _ _ _ _ _ _ H78564 V78566 V78565.
 have H78679:hit 78679%num (@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78679:=raw snap _ _ _ _ H78679.
 have H78685:hit 78685%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78685:=comparison _ _ _ _ H78685 Logic.eq_refl.
 have H78684:hit 78684%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78685%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78684:=mergeBand _ _ _ _ _ H78684 V78685 V78630.
 have H78683:hit 78683%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78683:=comparison _ _ _ _ H78683 Logic.eq_refl.
 have H78678:hit 78678%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78684%num)) (@Eref VarOrder.T (78683%num))) by vm_compute;reflexivity.
 have V78678:=mergeBor _ _ _ _ _ H78678 V78684 V78683.
 have H78682:hit 78682%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78682:=comparison _ _ _ _ H78682 Logic.eq_refl.
 have H78681:hit 78681%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78682%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78681:=mergeBand _ _ _ _ _ H78681 V78682 V78626.
 have H78680:hit 78680%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78680:=comparison _ _ _ _ H78680 Logic.eq_refl.
 have H78677:hit 78677%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78681%num)) (@Eref VarOrder.T (78680%num))) by vm_compute;reflexivity.
 have V78677:=mergeBor _ _ _ _ _ H78677 V78681 V78680.
 have H78589:hit 78589%num (@Emux VarOrder.T (@Eref VarOrder.T (78679%num)) (@Eref VarOrder.T (78678%num)) (@Eref VarOrder.T (78677%num))) by vm_compute;reflexivity.
 have V78589:=choose _ _ _ _ _ _ _ H78589 V78679 V78678 V78677.
 have H78587:hit 78587%num (@Eref VarOrder.T (78589%num)) by vm_compute;reflexivity.
 have V78587:=alias snap _ _ _ _ H78587 V78589.
 have H78688:hit 78688%num (@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78688:=raw snap _ _ _ _ H78688.
 have H78694:hit 78694%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78694:=comparison _ _ _ _ H78694 Logic.eq_refl.
 have H78693:hit 78693%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78694%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78693:=mergeBand _ _ _ _ _ H78693 V78694 V78630.
 have H78692:hit 78692%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78692:=comparison _ _ _ _ H78692 Logic.eq_refl.
 have H78687:hit 78687%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78693%num)) (@Eref VarOrder.T (78692%num))) by vm_compute;reflexivity.
 have V78687:=mergeBor _ _ _ _ _ H78687 V78693 V78692.
 have H78691:hit 78691%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78691:=comparison _ _ _ _ H78691 Logic.eq_refl.
 have H78690:hit 78690%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78691%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78690:=mergeBand _ _ _ _ _ H78690 V78691 V78626.
 have H78689:hit 78689%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78689:=comparison _ _ _ _ H78689 Logic.eq_refl.
 have H78686:hit 78686%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78690%num)) (@Eref VarOrder.T (78689%num))) by vm_compute;reflexivity.
 have V78686:=mergeBor _ _ _ _ _ H78686 V78690 V78689.
 have H78588:hit 78588%num (@Emux VarOrder.T (@Eref VarOrder.T (78688%num)) (@Eref VarOrder.T (78687%num)) (@Eref VarOrder.T (78686%num))) by vm_compute;reflexivity.
 have V78588:=choose _ _ _ _ _ _ _ H78588 V78688 V78687 V78686.
 have H78586:hit 78586%num (@Eref VarOrder.T (78588%num)) by vm_compute;reflexivity.
 have V78586:=alias snap _ _ _ _ H78586 V78588.
 have H78584:hit 78584%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78587%num)) (@Eref VarOrder.T (78586%num))) by vm_compute;reflexivity.
 have V78584:=cat2 snap _ _ _ _ _ _ _ H78584 V78587 V78586.
 have H78697:hit 78697%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78697:=raw snap _ _ _ _ H78697.
 have H78703:hit 78703%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78703:=comparison _ _ _ _ H78703 Logic.eq_refl.
 have H78702:hit 78702%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78703%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78702:=mergeBand _ _ _ _ _ H78702 V78703 V78630.
 have H78701:hit 78701%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78701:=comparison _ _ _ _ H78701 Logic.eq_refl.
 have H78696:hit 78696%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78702%num)) (@Eref VarOrder.T (78701%num))) by vm_compute;reflexivity.
 have V78696:=mergeBor _ _ _ _ _ H78696 V78702 V78701.
 have H78700:hit 78700%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78700:=comparison _ _ _ _ H78700 Logic.eq_refl.
 have H78699:hit 78699%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78700%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78699:=mergeBand _ _ _ _ _ H78699 V78700 V78626.
 have H78698:hit 78698%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78698:=comparison _ _ _ _ H78698 Logic.eq_refl.
 have H78695:hit 78695%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78699%num)) (@Eref VarOrder.T (78698%num))) by vm_compute;reflexivity.
 have V78695:=mergeBor _ _ _ _ _ H78695 V78699 V78698.
 have H78585:hit 78585%num (@Emux VarOrder.T (@Eref VarOrder.T (78697%num)) (@Eref VarOrder.T (78696%num)) (@Eref VarOrder.T (78695%num))) by vm_compute;reflexivity.
 have V78585:=choose _ _ _ _ _ _ _ H78585 V78697 V78696 V78695.
 have H78583:hit 78583%num (@Eref VarOrder.T (78585%num)) by vm_compute;reflexivity.
 have V78583:=alias snap _ _ _ _ H78583 V78585.
 have H78582:hit 78582%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78584%num)) (@Eref VarOrder.T (78583%num))) by vm_compute;reflexivity.
 have V78582:=cat2 snap _ _ _ _ _ _ _ H78582 V78584 V78583.
 have H78706:hit 78706%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78706:=raw snap _ _ _ _ H78706.
 have H78712:hit 78712%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78712:=comparison _ _ _ _ H78712 Logic.eq_refl.
 have H78711:hit 78711%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78712%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78711:=mergeBand _ _ _ _ _ H78711 V78712 V78630.
 have H78710:hit 78710%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78710:=comparison _ _ _ _ H78710 Logic.eq_refl.
 have H78705:hit 78705%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78711%num)) (@Eref VarOrder.T (78710%num))) by vm_compute;reflexivity.
 have V78705:=mergeBor _ _ _ _ _ H78705 V78711 V78710.
 have H78709:hit 78709%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78709:=comparison _ _ _ _ H78709 Logic.eq_refl.
 have H78708:hit 78708%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78709%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78708:=mergeBand _ _ _ _ _ H78708 V78709 V78626.
 have H78707:hit 78707%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78707:=comparison _ _ _ _ H78707 Logic.eq_refl.
 have H78704:hit 78704%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78708%num)) (@Eref VarOrder.T (78707%num))) by vm_compute;reflexivity.
 have V78704:=mergeBor _ _ _ _ _ H78704 V78708 V78707.
 have H78596:hit 78596%num (@Emux VarOrder.T (@Eref VarOrder.T (78706%num)) (@Eref VarOrder.T (78705%num)) (@Eref VarOrder.T (78704%num))) by vm_compute;reflexivity.
 have V78596:=choose _ _ _ _ _ _ _ H78596 V78706 V78705 V78704.
 have H78594:hit 78594%num (@Eref VarOrder.T (78596%num)) by vm_compute;reflexivity.
 have V78594:=alias snap _ _ _ _ H78594 V78596.
 have H78715:hit 78715%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78715:=raw snap _ _ _ _ H78715.
 have H78721:hit 78721%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78721:=comparison _ _ _ _ H78721 Logic.eq_refl.
 have H78720:hit 78720%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78721%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78720:=mergeBand _ _ _ _ _ H78720 V78721 V78630.
 have H78719:hit 78719%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78719:=comparison _ _ _ _ H78719 Logic.eq_refl.
 have H78714:hit 78714%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78720%num)) (@Eref VarOrder.T (78719%num))) by vm_compute;reflexivity.
 have V78714:=mergeBor _ _ _ _ _ H78714 V78720 V78719.
 have H78718:hit 78718%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78718:=comparison _ _ _ _ H78718 Logic.eq_refl.
 have H78717:hit 78717%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78718%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78717:=mergeBand _ _ _ _ _ H78717 V78718 V78626.
 have H78716:hit 78716%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78716:=comparison _ _ _ _ H78716 Logic.eq_refl.
 have H78713:hit 78713%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78717%num)) (@Eref VarOrder.T (78716%num))) by vm_compute;reflexivity.
 have V78713:=mergeBor _ _ _ _ _ H78713 V78717 V78716.
 have H78595:hit 78595%num (@Emux VarOrder.T (@Eref VarOrder.T (78715%num)) (@Eref VarOrder.T (78714%num)) (@Eref VarOrder.T (78713%num))) by vm_compute;reflexivity.
 have V78595:=choose _ _ _ _ _ _ _ H78595 V78715 V78714 V78713.
 have H78593:hit 78593%num (@Eref VarOrder.T (78595%num)) by vm_compute;reflexivity.
 have V78593:=alias snap _ _ _ _ H78593 V78595.
 have H78591:hit 78591%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78594%num)) (@Eref VarOrder.T (78593%num))) by vm_compute;reflexivity.
 have V78591:=cat2 snap _ _ _ _ _ _ _ H78591 V78594 V78593.
 have H78724:hit 78724%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (78733%num))) by vm_compute;reflexivity.
 have V78724:=raw snap _ _ _ _ H78724.
 have H78731:hit 78731%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78731:=comparison _ _ _ _ H78731 Logic.eq_refl.
 have H78730:hit 78730%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78731%num)) (@Eref VarOrder.T (78630%num))) by vm_compute;reflexivity.
 have V78730:=mergeBand _ _ _ _ _ H78730 V78731 V78630.
 have H78729:hit 78729%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 have V78729:=comparison _ _ _ _ H78729 Logic.eq_refl.
 have H78723:hit 78723%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78730%num)) (@Eref VarOrder.T (78729%num))) by vm_compute;reflexivity.
 have V78723:=mergeBor _ _ _ _ _ H78723 V78730 V78729.
 have H78727:hit 78727%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78727:=comparison _ _ _ _ H78727 Logic.eq_refl.
 have H78726:hit 78726%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (78727%num)) (@Eref VarOrder.T (78626%num))) by vm_compute;reflexivity.
 have V78726:=mergeBand _ _ _ _ _ H78726 V78727 V78626.
 have H78725:hit 78725%num (@Eprim_binop VarOrder.T (Bcomp Blt) (@Eref VarOrder.T (76658%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) by vm_compute;reflexivity.
 have V78725:=comparison _ _ _ _ H78725 Logic.eq_refl.
 have H78722:hit 78722%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78726%num)) (@Eref VarOrder.T (78725%num))) by vm_compute;reflexivity.
 have V78722:=mergeBor _ _ _ _ _ H78722 V78726 V78725.
 have H78592:hit 78592%num (@Emux VarOrder.T (@Eref VarOrder.T (78724%num)) (@Eref VarOrder.T (78723%num)) (@Eref VarOrder.T (78722%num))) by vm_compute;reflexivity.
 have V78592:=choose _ _ _ _ _ _ _ H78592 V78724 V78723 V78722.
 have H78590:hit 78590%num (@Eref VarOrder.T (78592%num)) by vm_compute;reflexivity.
 have V78590:=alias snap _ _ _ _ H78590 V78592.
 have H78581:hit 78581%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78591%num)) (@Eref VarOrder.T (78590%num))) by vm_compute;reflexivity.
 have V78581:=cat2 snap _ _ _ _ _ _ _ H78581 V78591 V78590.
 have H78563:hit 78563%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78582%num)) (@Eref VarOrder.T (78581%num))) by vm_compute;reflexivity.
 have V78563:=cat2 snap _ _ _ _ _ _ _ H78563 V78582 V78581.
 have H78561:hit 78561%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78564%num)) (@Eref VarOrder.T (78563%num))) by vm_compute;reflexivity.
 have V78561:=cat2 snap _ _ _ _ _ _ _ H78561 V78564 V78563.
 exact (proj1 (proj2 V78561)).
Qed.
End Runtime.
Print Assumptions actual.
End MemoryPayloadModeMask.
