From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQMasks CSRPortIRQPolicy.
From NutFixed Require Import CSRPortMisaPath CSRPortIRQClosure.
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortGuardShape CSRPortReserved.
Module CSRPortGuardPaths.
Import CSRPortData.CSRPortData CSRPortGuardWriteCones CSRPortTrapLogic.CSRPortTrapLogic
 CSRPortGuardShape.CSRPortGuardShape CSRPortReserved.CSRPortReserved.
Section Runtime.
Variable mask:bits.
Definition good te s x := TE.vtyp x te=Fuint 64 /\ shape mask (Store.acc x s).
Lemma self te s x : good te s x -> wire te s x (Store.acc x s).
Proof. move=> [T H]. exact (conj T (Logic.eq_sym (CSRPortGuardShape.CSRPortGuardShape.stable mask _ H))). Qed.
Lemma safe te s x d : wire te s x d -> shape mask d -> good te s x.
Proof. move=> [T H] D. split;first exact T. by rewrite H (CSRPortGuardShape.CSRPortGuardShape.stable mask _ D). Qed.
Lemma gate choices phase te s v c x y :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 good te s x -> good te s y -> good te s v.
Proof.
 move=> Eq X Y. have H:=select choices phase te s v c x y _ _ Eq (self _ _ _ X) (self _ _ _ Y).
 refine (safe _ _ _ _ H _). unfold choose. case:(active s c);[exact (proj2 X)|exact (proj2 Y)].
Qed.
End Runtime.
Theorem mtvec choices phase te s :
 equations choices phase te s mtvec_slice -> widths te mtvec_widths ->
 TE.vtyp 11513%num te = Fuint 64 ->
 shape vec_mask (Store.acc 11513%num s) ->
 active s 10430%num=false -> CSRPortGuardMasks.mtvec_effects s ->
 wire te s 19340%num (Store.acc 11513%num s) /\
 wire te s 12063%num (zeros 64) /\ good vec_mask te s 12062%num.
Proof.
 move=> E T Tr Data No Eff.
 have H11513 := self vec_mask te s 11513%num (conj Tr Data).
 destruct T as [T9894 T].
 destruct T as [T9516 T].
 destruct T as [T8150 T].
 destruct T as [T8842 T].
 destruct T as [T76336 T].
 destruct T as [T10539 T].
 destruct T as [T12579 T].
 destruct T as [T41499 T].
 destruct T as [T41505 T].
 destruct T as [T41510 T].
 destruct T as [T41516 T].
 destruct T as [T41522 T].
 destruct T as [T41543 T].
 destruct T as [T11514 T].
 destruct T as [T10384 T].
 destruct T as [T79141 T].
 destruct E as [E76907 E].
 destruct E as [E76336 E].
 destruct E as [E8842 E].
 destruct E as [E8149 E].
 destruct E as [E8150 E].
 destruct E as [E9515 E].
 destruct E as [E9516 E].
 destruct E as [E9894 E].
 destruct E as [E41499 E].
 destruct E as [E41505 E].
 destruct E as [E41510 E].
 destruct E as [E41516 E].
 destruct E as [E41522 E].
 destruct E as [E41543 E].
 destruct E as [E11514 E].
 destruct E as [E19340 E].
 destruct E as [E41525 E].
 destruct E as [E41524 E].
 destruct E as [E41523 E].
 destruct E as [E41517 E].
 destruct E as [E41521 E].
 destruct E as [E41520 E].
 destruct E as [E41519 E].
 destruct E as [E41518 E].
 destruct E as [E41511 E].
 destruct E as [E41515 E].
 destruct E as [E41514 E].
 destruct E as [E41513 E].
 destruct E as [E41512 E].
 destruct E as [E41506 E].
 destruct E as [E41509 E].
 destruct E as [E41508 E].
 destruct E as [E41507 E].
 destruct E as [E41500 E].
 destruct E as [E41504 E].
 destruct E as [E41503 E].
 destruct E as [E41502 E].
 destruct E as [E41501 E].
 destruct E as [E41494 E].
 destruct E as [E41498 E].
 destruct E as [E41497 E].
 destruct E as [E41496 E].
 destruct E as [E41495 E].
 destruct E as [E41493 E].
 destruct E as [E41492 E].
 destruct E as [E13760 E].
 destruct E as [E12579 E].
 destruct E as [E10539 E].
 destruct E as [E10010 E].
 destruct E as [E13478 E].
 destruct E as [E13477 E].
 destruct E as [E12063 E].
 destruct E as [E10384 E].
 destruct E as [E12062 E].
 destruct E as [E79141 E].
 destruct E as [E76680 E].
 have H11514 := connect choices phase te s (11514%num) (11513%num) _ E11514 T11514 H11513.
 have H19340 := alias choices phase te s (19340%num) (11514%num) _ E19340 H11514.
 have G19340:=safe vec_mask _ _ _ _ H19340 Data.
 destruct Eff as [V41499 Eff].
 have G41499:good vec_mask te s 41499%num.
 { split;first exact T41499. rewrite V41499. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G19340)). }
 destruct Eff as [V41505 Eff].
 have G41505:good vec_mask te s 41505%num.
 { split;first exact T41505. rewrite V41505. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G19340)). }
 destruct Eff as [V41510 Eff].
 have G41510:good vec_mask te s 41510%num.
 { split;first exact T41510. rewrite V41510. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G19340)). }
 destruct Eff as [V41516 Eff].
 have G41516:good vec_mask te s 41516%num.
 { split;first exact T41516. rewrite V41516. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G19340)). }
 destruct Eff as [V41522 Eff].
 have G41522:good vec_mask te s 41522%num.
 { split;first exact T41522. rewrite V41522. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G19340)). }
 destruct Eff as [V41543 Eff].
 have G41543:good vec_mask te s 41543%num.
 { split;first exact T41543. rewrite V41543. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G19340)). }
 have G41525:=gate vec_mask choices phase te s 41525%num 41491%num 41543%num 19340%num E41525 G41543 G19340.
 have G41524:=gate vec_mask choices phase te s 41524%num 30706%num 41525%num 19340%num E41524 G41525 G19340.
 have G41523:=gate vec_mask choices phase te s 41523%num 30666%num 41524%num 19340%num E41523 G41524 G19340.
 have G41517:=gate vec_mask choices phase te s 41517%num 30588%num 41523%num 19340%num E41517 G41523 G19340.
 have G41521:=gate vec_mask choices phase te s 41521%num 29316%num 41522%num 41517%num E41521 G41522 G41517.
 have G41520:=gate vec_mask choices phase te s 41520%num 28545%num 41521%num 41517%num E41520 G41521 G41517.
 have G41519:=gate vec_mask choices phase te s 41519%num 28538%num 41520%num 41517%num E41519 G41520 G41517.
 have G41518:=gate vec_mask choices phase te s 41518%num 28500%num 41519%num 41517%num E41518 G41519 G41517.
 have G41511:=gate vec_mask choices phase te s 41511%num 28418%num 41518%num 41517%num E41511 G41518 G41517.
 have G41515:=gate vec_mask choices phase te s 41515%num 27146%num 41516%num 41511%num E41515 G41516 G41511.
 have G41514:=gate vec_mask choices phase te s 41514%num 26375%num 41515%num 41511%num E41514 G41515 G41511.
 have G41513:=gate vec_mask choices phase te s 41513%num 26368%num 41514%num 41511%num E41513 G41514 G41511.
 have G41512:=gate vec_mask choices phase te s 41512%num 26329%num 41513%num 41511%num E41512 G41513 G41511.
 have G41506:=gate vec_mask choices phase te s 41506%num 26247%num 41512%num 41511%num E41506 G41512 G41511.
 have G41509:=gate vec_mask choices phase te s 41509%num 24941%num 41510%num 41506%num E41509 G41510 G41506.
 have G41508:=gate vec_mask choices phase te s 41508%num 24168%num 41509%num 41506%num E41508 G41509 G41506.
 have G41507:=gate vec_mask choices phase te s 41507%num 24129%num 41508%num 41506%num E41507 G41508 G41506.
 have G41500:=gate vec_mask choices phase te s 41500%num 24051%num 41507%num 41506%num E41500 G41507 G41506.
 have G41504:=gate vec_mask choices phase te s 41504%num 22779%num 41505%num 41500%num E41504 G41505 G41500.
 have G41503:=gate vec_mask choices phase te s 41503%num 22008%num 41504%num 41500%num E41503 G41504 G41500.
 have G41502:=gate vec_mask choices phase te s 41502%num 22003%num 41503%num 41500%num E41502 G41503 G41500.
 have G41501:=gate vec_mask choices phase te s 41501%num 21965%num 41502%num 41500%num E41501 G41502 G41500.
 have G41494:=gate vec_mask choices phase te s 41494%num 21887%num 41501%num 41500%num E41494 G41501 G41500.
 have G41498:=gate vec_mask choices phase te s 41498%num 20447%num 41499%num 41494%num E41498 G41499 G41494.
 have G41497:=gate vec_mask choices phase te s 41497%num 19676%num 41498%num 41494%num E41497 G41498 G41494.
 have G41496:=gate vec_mask choices phase te s 41496%num 19670%num 41497%num 41494%num E41496 G41497 G41494.
 have G41495:=gate vec_mask choices phase te s 41495%num 19631%num 41496%num 41494%num E41495 G41496 G41494.
 have G41493:=gate vec_mask choices phase te s 41493%num 19553%num 41495%num 41494%num E41493 G41495 G41494.
 have G41492:=gate vec_mask choices phase te s 41492%num 11610%num 41493%num 19340%num E41492 G41493 G19340.
 have H41492:=self vec_mask _ _ _ G41492.
 have H13760 := alias choices phase te s (13760%num) (41492%num) _ E13760 H41492.
 have H12579 := connect choices phase te s (12579%num) (13760%num) _ E12579 T12579 H13760.
 have H13478 : wire te s (13478%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13478%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13478 Logic.eq_refl.
 have H13477 := alias choices phase te s (13477%num) (13478%num) _ E13477 H13478.
 have H12063 := alias choices phase te s (12063%num) (13477%num) _ E12063 H13477.
 split;first exact H19340. split;first exact H12063.
 exact (safe vec_mask _ _ _ _ (CSRPortMisaPath.CSRPortMisaPath.static choices phase te s 12062%num
  10430%num 10384%num 12579%num _ E12062 T10384 H12579 No) (proj2 G41492)).
Qed.
Print Assumptions mtvec.
Theorem mideleg choices phase te s :
 equations choices phase te s mideleg_slice -> widths te mideleg_widths ->
 TE.vtyp 11517%num te = Fuint 64 ->
 shape irq_mask (Store.acc 11517%num s) ->
 active s 10430%num=false -> CSRPortGuardMasks.mideleg_effects s ->
 wire te s 21020%num (Store.acc 11517%num s) /\
 wire te s 12067%num (zeros 64) /\ good irq_mask te s 12066%num.
Proof.
 move=> E T Tr Data No Eff.
 have H11517 := self irq_mask te s 11517%num (conj Tr Data).
 destruct T as [T9896 T].
 destruct T as [T9520 T].
 destruct T as [T8154 T].
 destruct T as [T8844 T].
 destruct T as [T76338 T].
 destruct T as [T10517 T].
 destruct T as [T12581 T].
 destruct T as [T30720 T].
 destruct T as [T30726 T].
 destruct T as [T30731 T].
 destruct T as [T30737 T].
 destruct T as [T30743 T].
 destruct T as [T30769 T].
 destruct T as [T11518 T].
 destruct T as [T10386 T].
 destruct T as [T79057 T].
 destruct E as [E76909 E].
 destruct E as [E76338 E].
 destruct E as [E8844 E].
 destruct E as [E8153 E].
 destruct E as [E8154 E].
 destruct E as [E9519 E].
 destruct E as [E9520 E].
 destruct E as [E9896 E].
 destruct E as [E30720 E].
 destruct E as [E30726 E].
 destruct E as [E30731 E].
 destruct E as [E30737 E].
 destruct E as [E30743 E].
 destruct E as [E30769 E].
 destruct E as [E11518 E].
 destruct E as [E21020 E].
 destruct E as [E30746 E].
 destruct E as [E30745 E].
 destruct E as [E30744 E].
 destruct E as [E30738 E].
 destruct E as [E30742 E].
 destruct E as [E30741 E].
 destruct E as [E30740 E].
 destruct E as [E30739 E].
 destruct E as [E30732 E].
 destruct E as [E30736 E].
 destruct E as [E30735 E].
 destruct E as [E30734 E].
 destruct E as [E30733 E].
 destruct E as [E30727 E].
 destruct E as [E30730 E].
 destruct E as [E30729 E].
 destruct E as [E30728 E].
 destruct E as [E30721 E].
 destruct E as [E30725 E].
 destruct E as [E30724 E].
 destruct E as [E30723 E].
 destruct E as [E30722 E].
 destruct E as [E30715 E].
 destruct E as [E30719 E].
 destruct E as [E30718 E].
 destruct E as [E30717 E].
 destruct E as [E30716 E].
 destruct E as [E30714 E].
 destruct E as [E30713 E].
 destruct E as [E13762 E].
 destruct E as [E12581 E].
 destruct E as [E10517 E].
 destruct E as [E9994 E].
 destruct E as [E13482 E].
 destruct E as [E13481 E].
 destruct E as [E12067 E].
 destruct E as [E10386 E].
 destruct E as [E12066 E].
 destruct E as [E79057 E].
 destruct E as [E76668 E].
 have H11518 := connect choices phase te s (11518%num) (11517%num) _ E11518 T11518 H11517.
 have H21020 := alias choices phase te s (21020%num) (11518%num) _ E21020 H11518.
 have G21020:=safe irq_mask _ _ _ _ H21020 Data.
 destruct Eff as [V30720 Eff].
 have G30720:good irq_mask te s 30720%num.
 { split;first exact T30720. rewrite V30720. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21020)). }
 destruct Eff as [V30726 Eff].
 have G30726:good irq_mask te s 30726%num.
 { split;first exact T30726. rewrite V30726. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21020)). }
 destruct Eff as [V30731 Eff].
 have G30731:good irq_mask te s 30731%num.
 { split;first exact T30731. rewrite V30731. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21020)). }
 destruct Eff as [V30737 Eff].
 have G30737:good irq_mask te s 30737%num.
 { split;first exact T30737. rewrite V30737. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21020)). }
 destruct Eff as [V30743 Eff].
 have G30743:good irq_mask te s 30743%num.
 { split;first exact T30743. rewrite V30743. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21020)). }
 destruct Eff as [V30769 Eff].
 have G30769:good irq_mask te s 30769%num.
 { split;first exact T30769. rewrite V30769. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21020)). }
 have G30746:=gate irq_mask choices phase te s 30746%num 30712%num 30769%num 21020%num E30746 G30769 G21020.
 have G30745:=gate irq_mask choices phase te s 30745%num 30706%num 30746%num 21020%num E30745 G30746 G21020.
 have G30744:=gate irq_mask choices phase te s 30744%num 30666%num 30745%num 21020%num E30744 G30745 G21020.
 have G30738:=gate irq_mask choices phase te s 30738%num 30588%num 30744%num 21020%num E30738 G30744 G21020.
 have G30742:=gate irq_mask choices phase te s 30742%num 28549%num 30743%num 30738%num E30742 G30743 G30738.
 have G30741:=gate irq_mask choices phase te s 30741%num 28545%num 30742%num 30738%num E30741 G30742 G30738.
 have G30740:=gate irq_mask choices phase te s 30740%num 28538%num 30741%num 30738%num E30740 G30741 G30738.
 have G30739:=gate irq_mask choices phase te s 30739%num 28500%num 30740%num 30738%num E30739 G30740 G30738.
 have G30732:=gate irq_mask choices phase te s 30732%num 28418%num 30739%num 30738%num E30732 G30739 G30738.
 have G30736:=gate irq_mask choices phase te s 30736%num 26379%num 30737%num 30732%num E30736 G30737 G30732.
 have G30735:=gate irq_mask choices phase te s 30735%num 26375%num 30736%num 30732%num E30735 G30736 G30732.
 have G30734:=gate irq_mask choices phase te s 30734%num 26368%num 30735%num 30732%num E30734 G30735 G30732.
 have G30733:=gate irq_mask choices phase te s 30733%num 26329%num 30734%num 30732%num E30733 G30734 G30732.
 have G30727:=gate irq_mask choices phase te s 30727%num 26247%num 30733%num 30732%num E30727 G30733 G30732.
 have G30730:=gate irq_mask choices phase te s 30730%num 24174%num 30731%num 30727%num E30730 G30731 G30727.
 have G30729:=gate irq_mask choices phase te s 30729%num 24168%num 30730%num 30727%num E30729 G30730 G30727.
 have G30728:=gate irq_mask choices phase te s 30728%num 24129%num 30729%num 30727%num E30728 G30729 G30727.
 have G30721:=gate irq_mask choices phase te s 30721%num 24051%num 30728%num 30727%num E30721 G30728 G30727.
 have G30725:=gate irq_mask choices phase te s 30725%num 22012%num 30726%num 30721%num E30725 G30726 G30721.
 have G30724:=gate irq_mask choices phase te s 30724%num 22008%num 30725%num 30721%num E30724 G30725 G30721.
 have G30723:=gate irq_mask choices phase te s 30723%num 22003%num 30724%num 30721%num E30723 G30724 G30721.
 have G30722:=gate irq_mask choices phase te s 30722%num 21965%num 30723%num 30721%num E30722 G30723 G30721.
 have G30715:=gate irq_mask choices phase te s 30715%num 21887%num 30722%num 30721%num E30715 G30722 G30721.
 have G30719:=gate irq_mask choices phase te s 30719%num 19680%num 30720%num 30715%num E30719 G30720 G30715.
 have G30718:=gate irq_mask choices phase te s 30718%num 19676%num 30719%num 30715%num E30718 G30719 G30715.
 have G30717:=gate irq_mask choices phase te s 30717%num 19670%num 30718%num 30715%num E30717 G30718 G30715.
 have G30716:=gate irq_mask choices phase te s 30716%num 19631%num 30717%num 30715%num E30716 G30717 G30715.
 have G30714:=gate irq_mask choices phase te s 30714%num 19553%num 30716%num 30715%num E30714 G30716 G30715.
 have G30713:=gate irq_mask choices phase te s 30713%num 11610%num 30714%num 21020%num E30713 G30714 G21020.
 have H30713:=self irq_mask _ _ _ G30713.
 have H13762 := alias choices phase te s (13762%num) (30713%num) _ E13762 H30713.
 have H12581 := connect choices phase te s (12581%num) (13762%num) _ E12581 T12581 H13762.
 have H13482 : wire te s (13482%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13482%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13482 Logic.eq_refl.
 have H13481 := alias choices phase te s (13481%num) (13482%num) _ E13481 H13482.
 have H12067 := alias choices phase te s (12067%num) (13481%num) _ E12067 H13481.
 split;first exact H21020. split;first exact H12067.
 exact (safe irq_mask _ _ _ _ (CSRPortMisaPath.CSRPortMisaPath.static choices phase te s 12066%num
  10430%num 10386%num 12581%num _ E12066 T10386 H12581 No) (proj2 G30713)).
Qed.
Print Assumptions mideleg.
Theorem medeleg choices phase te s :
 equations choices phase te s medeleg_slice -> widths te medeleg_widths ->
 TE.vtyp 11519%num te = Fuint 64 ->
 shape exc_mask (Store.acc 11519%num s) ->
 active s 10430%num=false -> CSRPortGuardMasks.medeleg_effects s ->
 wire te s 21023%num (Store.acc 11519%num s) /\
 wire te s 12069%num (zeros 64) /\ good exc_mask te s 12068%num.
Proof.
 move=> E T Tr Data No Eff.
 have H11519 := self exc_mask te s 11519%num (conj Tr Data).
 destruct T as [T9897 T].
 destruct T as [T9522 T].
 destruct T as [T8156 T].
 destruct T as [T8845 T].
 destruct T as [T76339 T].
 destruct T as [T10520 T].
 destruct T as [T12582 T].
 destruct T as [T30784 T].
 destruct T as [T30790 T].
 destruct T as [T30795 T].
 destruct T as [T30801 T].
 destruct T as [T30807 T].
 destruct T as [T30828 T].
 destruct T as [T11520 T].
 destruct T as [T10387 T].
 destruct T as [T79195 T].
 destruct E as [E76910 E].
 destruct E as [E76339 E].
 destruct E as [E8845 E].
 destruct E as [E8155 E].
 destruct E as [E8156 E].
 destruct E as [E9521 E].
 destruct E as [E9522 E].
 destruct E as [E9897 E].
 destruct E as [E30784 E].
 destruct E as [E30790 E].
 destruct E as [E30795 E].
 destruct E as [E30801 E].
 destruct E as [E30807 E].
 destruct E as [E30828 E].
 destruct E as [E11520 E].
 destruct E as [E21023 E].
 destruct E as [E30810 E].
 destruct E as [E30809 E].
 destruct E as [E30808 E].
 destruct E as [E30802 E].
 destruct E as [E30806 E].
 destruct E as [E30805 E].
 destruct E as [E30804 E].
 destruct E as [E30803 E].
 destruct E as [E30796 E].
 destruct E as [E30800 E].
 destruct E as [E30799 E].
 destruct E as [E30798 E].
 destruct E as [E30797 E].
 destruct E as [E30791 E].
 destruct E as [E30794 E].
 destruct E as [E30793 E].
 destruct E as [E30792 E].
 destruct E as [E30785 E].
 destruct E as [E30789 E].
 destruct E as [E30788 E].
 destruct E as [E30787 E].
 destruct E as [E30786 E].
 destruct E as [E30779 E].
 destruct E as [E30783 E].
 destruct E as [E30782 E].
 destruct E as [E30781 E].
 destruct E as [E30780 E].
 destruct E as [E30778 E].
 destruct E as [E30777 E].
 destruct E as [E13763 E].
 destruct E as [E12582 E].
 destruct E as [E10520 E].
 destruct E as [E9996 E].
 destruct E as [E13484 E].
 destruct E as [E13483 E].
 destruct E as [E12069 E].
 destruct E as [E10387 E].
 destruct E as [E12068 E].
 destruct E as [E79195 E].
 destruct E as [E76669 E].
 have H11520 := connect choices phase te s (11520%num) (11519%num) _ E11520 T11520 H11519.
 have H21023 := alias choices phase te s (21023%num) (11520%num) _ E21023 H11520.
 have G21023:=safe exc_mask _ _ _ _ H21023 Data.
 destruct Eff as [V30784 Eff].
 have G30784:good exc_mask te s 30784%num.
 { split;first exact T30784. rewrite V30784. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21023)). }
 destruct Eff as [V30790 Eff].
 have G30790:good exc_mask te s 30790%num.
 { split;first exact T30790. rewrite V30790. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21023)). }
 destruct Eff as [V30795 Eff].
 have G30795:good exc_mask te s 30795%num.
 { split;first exact T30795. rewrite V30795. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21023)). }
 destruct Eff as [V30801 Eff].
 have G30801:good exc_mask te s 30801%num.
 { split;first exact T30801. rewrite V30801. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21023)). }
 destruct Eff as [V30807 Eff].
 have G30807:good exc_mask te s 30807%num.
 { split;first exact T30807. rewrite V30807. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21023)). }
 destruct Eff as [V30828 Eff].
 have G30828:good exc_mask te s 30828%num.
 { split;first exact T30828. rewrite V30828. exact (CSRPortGuardShape.CSRPortGuardShape.merged _ _ _ (proj2 G21023)). }
 have G30810:=gate exc_mask choices phase te s 30810%num 30776%num 30828%num 21023%num E30810 G30828 G21023.
 have G30809:=gate exc_mask choices phase te s 30809%num 30706%num 30810%num 21023%num E30809 G30810 G21023.
 have G30808:=gate exc_mask choices phase te s 30808%num 30666%num 30809%num 21023%num E30808 G30809 G21023.
 have G30802:=gate exc_mask choices phase te s 30802%num 30588%num 30808%num 21023%num E30802 G30808 G21023.
 have G30806:=gate exc_mask choices phase te s 30806%num 28553%num 30807%num 30802%num E30806 G30807 G30802.
 have G30805:=gate exc_mask choices phase te s 30805%num 28545%num 30806%num 30802%num E30805 G30806 G30802.
 have G30804:=gate exc_mask choices phase te s 30804%num 28538%num 30805%num 30802%num E30804 G30805 G30802.
 have G30803:=gate exc_mask choices phase te s 30803%num 28500%num 30804%num 30802%num E30803 G30804 G30802.
 have G30796:=gate exc_mask choices phase te s 30796%num 28418%num 30803%num 30802%num E30796 G30803 G30802.
 have G30800:=gate exc_mask choices phase te s 30800%num 26383%num 30801%num 30796%num E30800 G30801 G30796.
 have G30799:=gate exc_mask choices phase te s 30799%num 26375%num 30800%num 30796%num E30799 G30800 G30796.
 have G30798:=gate exc_mask choices phase te s 30798%num 26368%num 30799%num 30796%num E30798 G30799 G30796.
 have G30797:=gate exc_mask choices phase te s 30797%num 26329%num 30798%num 30796%num E30797 G30798 G30796.
 have G30791:=gate exc_mask choices phase te s 30791%num 26247%num 30797%num 30796%num E30791 G30797 G30796.
 have G30794:=gate exc_mask choices phase te s 30794%num 24178%num 30795%num 30791%num E30794 G30795 G30791.
 have G30793:=gate exc_mask choices phase te s 30793%num 24168%num 30794%num 30791%num E30793 G30794 G30791.
 have G30792:=gate exc_mask choices phase te s 30792%num 24129%num 30793%num 30791%num E30792 G30793 G30791.
 have G30785:=gate exc_mask choices phase te s 30785%num 24051%num 30792%num 30791%num E30785 G30792 G30791.
 have G30789:=gate exc_mask choices phase te s 30789%num 22016%num 30790%num 30785%num E30789 G30790 G30785.
 have G30788:=gate exc_mask choices phase te s 30788%num 22008%num 30789%num 30785%num E30788 G30789 G30785.
 have G30787:=gate exc_mask choices phase te s 30787%num 22003%num 30788%num 30785%num E30787 G30788 G30785.
 have G30786:=gate exc_mask choices phase te s 30786%num 21965%num 30787%num 30785%num E30786 G30787 G30785.
 have G30779:=gate exc_mask choices phase te s 30779%num 21887%num 30786%num 30785%num E30779 G30786 G30785.
 have G30783:=gate exc_mask choices phase te s 30783%num 19684%num 30784%num 30779%num E30783 G30784 G30779.
 have G30782:=gate exc_mask choices phase te s 30782%num 19676%num 30783%num 30779%num E30782 G30783 G30779.
 have G30781:=gate exc_mask choices phase te s 30781%num 19670%num 30782%num 30779%num E30781 G30782 G30779.
 have G30780:=gate exc_mask choices phase te s 30780%num 19631%num 30781%num 30779%num E30780 G30781 G30779.
 have G30778:=gate exc_mask choices phase te s 30778%num 19553%num 30780%num 30779%num E30778 G30780 G30779.
 have G30777:=gate exc_mask choices phase te s 30777%num 11610%num 30778%num 21023%num E30777 G30778 G21023.
 have H30777:=self exc_mask _ _ _ G30777.
 have H13763 := alias choices phase te s (13763%num) (30777%num) _ E13763 H30777.
 have H12582 := connect choices phase te s (12582%num) (13763%num) _ E12582 T12582 H13763.
 have H13484 : wire te s (13484%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13484%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13484 Logic.eq_refl.
 have H13483 := alias choices phase te s (13483%num) (13484%num) _ E13483 H13484.
 have H12069 := alias choices phase te s (12069%num) (13483%num) _ E12069 H13483.
 split;first exact H21023. split;first exact H12069.
 exact (safe exc_mask _ _ _ _ (CSRPortMisaPath.CSRPortMisaPath.static choices phase te s 12068%num
  10430%num 10387%num 12582%num _ E12068 T10387 H12582 No) (proj2 G30777)).
Qed.
Print Assumptions medeleg.
End CSRPortGuardPaths.
