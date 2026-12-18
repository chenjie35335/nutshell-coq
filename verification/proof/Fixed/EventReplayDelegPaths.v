From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortWrites CSRPortAdvance CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortTrapEdges CSRPortGuardEdges CSRPortTrapLogic.
Module EventReplayDelegGuardPaths.
Import CSRPortData.CSRPortData CSRPortGuardWriteCones CSRPortGuardEdges.GroupWrites CSRPortTrapLogic.CSRPortTrapLogic.
Lemma mideleg_output choices phase te s :
 equations choices phase te s mideleg_slice -> widths te mideleg_widths ->
 TE.vtyp (76589%num) te = Fuint 64 -> TE.vtyp (76590%num) te = Fuint 64 ->
 TE.vtyp (11517%num) te = Fuint 64 ->
 Store.acc 76589%num s=norm (Store.acc 76589%num s) ->
 Store.acc 76590%num s=norm (Store.acc 76590%num s) ->
 Store.acc 11517%num s=norm (Store.acc 11517%num s) ->
 active s 10430%num=false ->
 Store.acc 9896%num s=Store.acc 76590%num s /\
 Store.acc 10517%num s=norm (resolve (mideleg_write s) (Store.acc (11517%num) s)) /\
 Store.acc 21020%num s=Store.acc 11517%num s /\
 wire te s 12067%num (zeros 64) /\
 wire te s 12066%num (resolve (mideleg_write s) (Store.acc (11517%num) s)) /\
 wire te s 76680%num (choose s 79070%num (Store.acc 79069%num s) (Store.acc 76589%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76577:wire te s 76589%num (Store.acc 76589%num s):=conj Tv V.
 have H76578:wire te s 76590%num (Store.acc 76590%num s):=conj Td D.
 have H11517:wire te s 11517%num (Store.acc 11517%num s):=conj Tr R.
 pose old:=Store.acc 11517%num s.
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
 have H76909 := alias choices phase te s (76921%num) (76590%num) _ E76909 H76578.
 have H76338 := connect choices phase te s (76350%num) (76921%num) _ E76338 T76338 H76909.
 have H8844 := connect choices phase te s (8844%num) (76350%num) _ E8844 T8844 H76338.
 have H8153 := alias choices phase te s (8153%num) (8844%num) _ E8153 H8844.
 have H8154 := connect choices phase te s (8154%num) (8153%num) _ E8154 T8154 H8153.
 have H9519 := alias choices phase te s (9519%num) (8154%num) _ E9519 H8154.
 have H9520 := connect choices phase te s (9520%num) (9519%num) _ E9520 T9520 H9519.
 have H9896 := connect choices phase te s (9896%num) (9520%num) _ E9896 T9896 H9520.
 have H30720 := leaf choices phase te s (30720%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30764%num)) (@Eref VarOrder.T (30763%num))) E30720 T30720.
 have H30726 := leaf choices phase te s (30726%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30760%num)) (@Eref VarOrder.T (30759%num))) E30726 T30726.
 have H30731 := leaf choices phase te s (30731%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30756%num)) (@Eref VarOrder.T (30755%num))) E30731 T30731.
 have H30737 := leaf choices phase te s (30737%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30752%num)) (@Eref VarOrder.T (30751%num))) E30737 T30737.
 have H30743 := leaf choices phase te s (30743%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30748%num)) (@Eref VarOrder.T (30747%num))) E30743 T30743.
 have H30769 := leaf choices phase te s (30769%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30771%num)) (@Eref VarOrder.T (30770%num))) E30769 T30769.
 have H11518 := connect choices phase te s (11518%num) (11517%num) _ E11518 T11518 H11517.
 have H21020 := alias choices phase te s (21020%num) (11518%num) _ E21020 H11518.
 pose e30746 := choose s (30712%num) (Some (Store.acc (30769%num) s)) None.
 have H30746 := branch choices phase te s (30746%num) (30712%num) (30769%num) (21020%num) (Some (Store.acc (30769%num) s)) None old E30746 H30769 H21020.
 pose e30745 := choose s (30706%num) e30746 None.
 have H30745 := branch choices phase te s (30745%num) (30706%num) (30746%num) (21020%num) e30746 None old E30745 H30746 H21020.
 pose e30744 := choose s (30666%num) e30745 None.
 have H30744 := branch choices phase te s (30744%num) (30666%num) (30745%num) (21020%num) e30745 None old E30744 H30745 H21020.
 pose e30738 := choose s (30588%num) e30744 None.
 have H30738 := branch choices phase te s (30738%num) (30588%num) (30744%num) (21020%num) e30744 None old E30738 H30744 H21020.
 pose e30742 := choose s (28549%num) (Some (Store.acc (30743%num) s)) e30738.
 have H30742 := branch choices phase te s (30742%num) (28549%num) (30743%num) (30738%num) (Some (Store.acc (30743%num) s)) e30738 old E30742 H30743 H30738.
 pose e30741 := choose s (28545%num) e30742 e30738.
 have H30741 := branch choices phase te s (30741%num) (28545%num) (30742%num) (30738%num) e30742 e30738 old E30741 H30742 H30738.
 pose e30740 := choose s (28538%num) e30741 e30738.
 have H30740 := branch choices phase te s (30740%num) (28538%num) (30741%num) (30738%num) e30741 e30738 old E30740 H30741 H30738.
 pose e30739 := choose s (28500%num) e30740 e30738.
 have H30739 := branch choices phase te s (30739%num) (28500%num) (30740%num) (30738%num) e30740 e30738 old E30739 H30740 H30738.
 pose e30732 := choose s (28418%num) e30739 e30738.
 have H30732 := branch choices phase te s (30732%num) (28418%num) (30739%num) (30738%num) e30739 e30738 old E30732 H30739 H30738.
 pose e30736 := choose s (26379%num) (Some (Store.acc (30737%num) s)) e30732.
 have H30736 := branch choices phase te s (30736%num) (26379%num) (30737%num) (30732%num) (Some (Store.acc (30737%num) s)) e30732 old E30736 H30737 H30732.
 pose e30735 := choose s (26375%num) e30736 e30732.
 have H30735 := branch choices phase te s (30735%num) (26375%num) (30736%num) (30732%num) e30736 e30732 old E30735 H30736 H30732.
 pose e30734 := choose s (26368%num) e30735 e30732.
 have H30734 := branch choices phase te s (30734%num) (26368%num) (30735%num) (30732%num) e30735 e30732 old E30734 H30735 H30732.
 pose e30733 := choose s (26329%num) e30734 e30732.
 have H30733 := branch choices phase te s (30733%num) (26329%num) (30734%num) (30732%num) e30734 e30732 old E30733 H30734 H30732.
 pose e30727 := choose s (26247%num) e30733 e30732.
 have H30727 := branch choices phase te s (30727%num) (26247%num) (30733%num) (30732%num) e30733 e30732 old E30727 H30733 H30732.
 pose e30730 := choose s (24174%num) (Some (Store.acc (30731%num) s)) e30727.
 have H30730 := branch choices phase te s (30730%num) (24174%num) (30731%num) (30727%num) (Some (Store.acc (30731%num) s)) e30727 old E30730 H30731 H30727.
 pose e30729 := choose s (24168%num) e30730 e30727.
 have H30729 := branch choices phase te s (30729%num) (24168%num) (30730%num) (30727%num) e30730 e30727 old E30729 H30730 H30727.
 pose e30728 := choose s (24129%num) e30729 e30727.
 have H30728 := branch choices phase te s (30728%num) (24129%num) (30729%num) (30727%num) e30729 e30727 old E30728 H30729 H30727.
 pose e30721 := choose s (24051%num) e30728 e30727.
 have H30721 := branch choices phase te s (30721%num) (24051%num) (30728%num) (30727%num) e30728 e30727 old E30721 H30728 H30727.
 pose e30725 := choose s (22012%num) (Some (Store.acc (30726%num) s)) e30721.
 have H30725 := branch choices phase te s (30725%num) (22012%num) (30726%num) (30721%num) (Some (Store.acc (30726%num) s)) e30721 old E30725 H30726 H30721.
 pose e30724 := choose s (22008%num) e30725 e30721.
 have H30724 := branch choices phase te s (30724%num) (22008%num) (30725%num) (30721%num) e30725 e30721 old E30724 H30725 H30721.
 pose e30723 := choose s (22003%num) e30724 e30721.
 have H30723 := branch choices phase te s (30723%num) (22003%num) (30724%num) (30721%num) e30724 e30721 old E30723 H30724 H30721.
 pose e30722 := choose s (21965%num) e30723 e30721.
 have H30722 := branch choices phase te s (30722%num) (21965%num) (30723%num) (30721%num) e30723 e30721 old E30722 H30723 H30721.
 pose e30715 := choose s (21887%num) e30722 e30721.
 have H30715 := branch choices phase te s (30715%num) (21887%num) (30722%num) (30721%num) e30722 e30721 old E30715 H30722 H30721.
 pose e30719 := choose s (19680%num) (Some (Store.acc (30720%num) s)) e30715.
 have H30719 := branch choices phase te s (30719%num) (19680%num) (30720%num) (30715%num) (Some (Store.acc (30720%num) s)) e30715 old E30719 H30720 H30715.
 pose e30718 := choose s (19676%num) e30719 e30715.
 have H30718 := branch choices phase te s (30718%num) (19676%num) (30719%num) (30715%num) e30719 e30715 old E30718 H30719 H30715.
 pose e30717 := choose s (19670%num) e30718 e30715.
 have H30717 := branch choices phase te s (30717%num) (19670%num) (30718%num) (30715%num) e30718 e30715 old E30717 H30718 H30715.
 pose e30716 := choose s (19631%num) e30717 e30715.
 have H30716 := branch choices phase te s (30716%num) (19631%num) (30717%num) (30715%num) e30717 e30715 old E30716 H30717 H30715.
 pose e30714 := choose s (19553%num) e30716 e30715.
 have H30714 := branch choices phase te s (30714%num) (19553%num) (30716%num) (30715%num) e30716 e30715 old E30714 H30716 H30715.
 pose e30713 := choose s (11610%num) e30714 None.
 have H30713 := branch choices phase te s (30713%num) (11610%num) (30714%num) (21020%num) e30714 None old E30713 H30714 H21020.
 change (wire te s (30713%num) (resolve (mideleg_write s) old)) in H30713.
 have H13762 := alias choices phase te s (13762%num) (30713%num) _ E13762 H30713.
 have H12581 := connect choices phase te s (12581%num) (13762%num) _ E12581 T12581 H13762.
 have H10517 := connect choices phase te s (10517%num) (12581%num) _ E10517 T10517 H12581.
 have H13482 : wire te s (13482%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13482%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13482 Logic.eq_refl.
 have H13481 := alias choices phase te s (13481%num) (13482%num) _ E13481 H13482.
 have H12067 := alias choices phase te s (12067%num) (13481%num) _ E12067 H13481.
 have H10386 := connect choices phase te s (10386%num) (9896%num) _ E10386 T10386 H9896.
 have H12066 := select choices phase te s (12066%num) (10430%num) (10386%num) (12581%num) _ _ E12066 H10386 H12581.
 have H79057 := leaf choices phase te s (79069%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79072%num)) (@Eref VarOrder.T (79071%num))) E79057 T79057.
 have H76668 := select choices phase te s (76680%num) (79070%num) (79069%num) (76589%num) _ _ E76668 H79057 H76577.
 split;first exact (Logic.eq_trans (proj2 H9896) (Logic.eq_sym D)).
 split;first exact (proj2 H10517).
 split;first exact (Logic.eq_trans (proj2 H21020) (Logic.eq_sym R)).
 split;first exact H12067. split;last exact H76668.
 destruct H12066 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
Lemma medeleg_output choices phase te s :
 equations choices phase te s medeleg_slice -> widths te medeleg_widths ->
 TE.vtyp (76591%num) te = Fuint 64 -> TE.vtyp (76592%num) te = Fuint 64 ->
 TE.vtyp (11519%num) te = Fuint 64 ->
 Store.acc 76591%num s=norm (Store.acc 76591%num s) ->
 Store.acc 76592%num s=norm (Store.acc 76592%num s) ->
 Store.acc 11519%num s=norm (Store.acc 11519%num s) ->
 active s 10430%num=false ->
 Store.acc 9897%num s=Store.acc 76592%num s /\
 Store.acc 10520%num s=norm (resolve (medeleg_write s) (Store.acc (11519%num) s)) /\
 Store.acc 21023%num s=Store.acc 11519%num s /\
 wire te s 12069%num (zeros 64) /\
 wire te s 12068%num (resolve (medeleg_write s) (Store.acc (11519%num) s)) /\
 wire te s 76681%num (choose s 79208%num (Store.acc 79207%num s) (Store.acc 76591%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76579:wire te s 76591%num (Store.acc 76591%num s):=conj Tv V.
 have H76580:wire te s 76592%num (Store.acc 76592%num s):=conj Td D.
 have H11519:wire te s 11519%num (Store.acc 11519%num s):=conj Tr R.
 pose old:=Store.acc 11519%num s.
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
 have H76910 := alias choices phase te s (76922%num) (76592%num) _ E76910 H76580.
 have H76339 := connect choices phase te s (76351%num) (76922%num) _ E76339 T76339 H76910.
 have H8845 := connect choices phase te s (8845%num) (76351%num) _ E8845 T8845 H76339.
 have H8155 := alias choices phase te s (8155%num) (8845%num) _ E8155 H8845.
 have H8156 := connect choices phase te s (8156%num) (8155%num) _ E8156 T8156 H8155.
 have H9521 := alias choices phase te s (9521%num) (8156%num) _ E9521 H8156.
 have H9522 := connect choices phase te s (9522%num) (9521%num) _ E9522 T9522 H9521.
 have H9897 := connect choices phase te s (9897%num) (9522%num) _ E9897 T9897 H9522.
 have H30784 := leaf choices phase te s (30784%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30824%num)) (@Eref VarOrder.T (30823%num))) E30784 T30784.
 have H30790 := leaf choices phase te s (30790%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30821%num)) (@Eref VarOrder.T (30820%num))) E30790 T30790.
 have H30795 := leaf choices phase te s (30795%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30818%num)) (@Eref VarOrder.T (30817%num))) E30795 T30795.
 have H30801 := leaf choices phase te s (30801%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30815%num)) (@Eref VarOrder.T (30814%num))) E30801 T30801.
 have H30807 := leaf choices phase te s (30807%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30812%num)) (@Eref VarOrder.T (30811%num))) E30807 T30807.
 have H30828 := leaf choices phase te s (30828%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30830%num)) (@Eref VarOrder.T (30829%num))) E30828 T30828.
 have H11520 := connect choices phase te s (11520%num) (11519%num) _ E11520 T11520 H11519.
 have H21023 := alias choices phase te s (21023%num) (11520%num) _ E21023 H11520.
 pose e30810 := choose s (30776%num) (Some (Store.acc (30828%num) s)) None.
 have H30810 := branch choices phase te s (30810%num) (30776%num) (30828%num) (21023%num) (Some (Store.acc (30828%num) s)) None old E30810 H30828 H21023.
 pose e30809 := choose s (30706%num) e30810 None.
 have H30809 := branch choices phase te s (30809%num) (30706%num) (30810%num) (21023%num) e30810 None old E30809 H30810 H21023.
 pose e30808 := choose s (30666%num) e30809 None.
 have H30808 := branch choices phase te s (30808%num) (30666%num) (30809%num) (21023%num) e30809 None old E30808 H30809 H21023.
 pose e30802 := choose s (30588%num) e30808 None.
 have H30802 := branch choices phase te s (30802%num) (30588%num) (30808%num) (21023%num) e30808 None old E30802 H30808 H21023.
 pose e30806 := choose s (28553%num) (Some (Store.acc (30807%num) s)) e30802.
 have H30806 := branch choices phase te s (30806%num) (28553%num) (30807%num) (30802%num) (Some (Store.acc (30807%num) s)) e30802 old E30806 H30807 H30802.
 pose e30805 := choose s (28545%num) e30806 e30802.
 have H30805 := branch choices phase te s (30805%num) (28545%num) (30806%num) (30802%num) e30806 e30802 old E30805 H30806 H30802.
 pose e30804 := choose s (28538%num) e30805 e30802.
 have H30804 := branch choices phase te s (30804%num) (28538%num) (30805%num) (30802%num) e30805 e30802 old E30804 H30805 H30802.
 pose e30803 := choose s (28500%num) e30804 e30802.
 have H30803 := branch choices phase te s (30803%num) (28500%num) (30804%num) (30802%num) e30804 e30802 old E30803 H30804 H30802.
 pose e30796 := choose s (28418%num) e30803 e30802.
 have H30796 := branch choices phase te s (30796%num) (28418%num) (30803%num) (30802%num) e30803 e30802 old E30796 H30803 H30802.
 pose e30800 := choose s (26383%num) (Some (Store.acc (30801%num) s)) e30796.
 have H30800 := branch choices phase te s (30800%num) (26383%num) (30801%num) (30796%num) (Some (Store.acc (30801%num) s)) e30796 old E30800 H30801 H30796.
 pose e30799 := choose s (26375%num) e30800 e30796.
 have H30799 := branch choices phase te s (30799%num) (26375%num) (30800%num) (30796%num) e30800 e30796 old E30799 H30800 H30796.
 pose e30798 := choose s (26368%num) e30799 e30796.
 have H30798 := branch choices phase te s (30798%num) (26368%num) (30799%num) (30796%num) e30799 e30796 old E30798 H30799 H30796.
 pose e30797 := choose s (26329%num) e30798 e30796.
 have H30797 := branch choices phase te s (30797%num) (26329%num) (30798%num) (30796%num) e30798 e30796 old E30797 H30798 H30796.
 pose e30791 := choose s (26247%num) e30797 e30796.
 have H30791 := branch choices phase te s (30791%num) (26247%num) (30797%num) (30796%num) e30797 e30796 old E30791 H30797 H30796.
 pose e30794 := choose s (24178%num) (Some (Store.acc (30795%num) s)) e30791.
 have H30794 := branch choices phase te s (30794%num) (24178%num) (30795%num) (30791%num) (Some (Store.acc (30795%num) s)) e30791 old E30794 H30795 H30791.
 pose e30793 := choose s (24168%num) e30794 e30791.
 have H30793 := branch choices phase te s (30793%num) (24168%num) (30794%num) (30791%num) e30794 e30791 old E30793 H30794 H30791.
 pose e30792 := choose s (24129%num) e30793 e30791.
 have H30792 := branch choices phase te s (30792%num) (24129%num) (30793%num) (30791%num) e30793 e30791 old E30792 H30793 H30791.
 pose e30785 := choose s (24051%num) e30792 e30791.
 have H30785 := branch choices phase te s (30785%num) (24051%num) (30792%num) (30791%num) e30792 e30791 old E30785 H30792 H30791.
 pose e30789 := choose s (22016%num) (Some (Store.acc (30790%num) s)) e30785.
 have H30789 := branch choices phase te s (30789%num) (22016%num) (30790%num) (30785%num) (Some (Store.acc (30790%num) s)) e30785 old E30789 H30790 H30785.
 pose e30788 := choose s (22008%num) e30789 e30785.
 have H30788 := branch choices phase te s (30788%num) (22008%num) (30789%num) (30785%num) e30789 e30785 old E30788 H30789 H30785.
 pose e30787 := choose s (22003%num) e30788 e30785.
 have H30787 := branch choices phase te s (30787%num) (22003%num) (30788%num) (30785%num) e30788 e30785 old E30787 H30788 H30785.
 pose e30786 := choose s (21965%num) e30787 e30785.
 have H30786 := branch choices phase te s (30786%num) (21965%num) (30787%num) (30785%num) e30787 e30785 old E30786 H30787 H30785.
 pose e30779 := choose s (21887%num) e30786 e30785.
 have H30779 := branch choices phase te s (30779%num) (21887%num) (30786%num) (30785%num) e30786 e30785 old E30779 H30786 H30785.
 pose e30783 := choose s (19684%num) (Some (Store.acc (30784%num) s)) e30779.
 have H30783 := branch choices phase te s (30783%num) (19684%num) (30784%num) (30779%num) (Some (Store.acc (30784%num) s)) e30779 old E30783 H30784 H30779.
 pose e30782 := choose s (19676%num) e30783 e30779.
 have H30782 := branch choices phase te s (30782%num) (19676%num) (30783%num) (30779%num) e30783 e30779 old E30782 H30783 H30779.
 pose e30781 := choose s (19670%num) e30782 e30779.
 have H30781 := branch choices phase te s (30781%num) (19670%num) (30782%num) (30779%num) e30782 e30779 old E30781 H30782 H30779.
 pose e30780 := choose s (19631%num) e30781 e30779.
 have H30780 := branch choices phase te s (30780%num) (19631%num) (30781%num) (30779%num) e30781 e30779 old E30780 H30781 H30779.
 pose e30778 := choose s (19553%num) e30780 e30779.
 have H30778 := branch choices phase te s (30778%num) (19553%num) (30780%num) (30779%num) e30780 e30779 old E30778 H30780 H30779.
 pose e30777 := choose s (11610%num) e30778 None.
 have H30777 := branch choices phase te s (30777%num) (11610%num) (30778%num) (21023%num) e30778 None old E30777 H30778 H21023.
 change (wire te s (30777%num) (resolve (medeleg_write s) old)) in H30777.
 have H13763 := alias choices phase te s (13763%num) (30777%num) _ E13763 H30777.
 have H12582 := connect choices phase te s (12582%num) (13763%num) _ E12582 T12582 H13763.
 have H10520 := connect choices phase te s (10520%num) (12582%num) _ E10520 T10520 H12582.
 have H13484 : wire te s (13484%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13484%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13484 Logic.eq_refl.
 have H13483 := alias choices phase te s (13483%num) (13484%num) _ E13483 H13484.
 have H12069 := alias choices phase te s (12069%num) (13483%num) _ E12069 H13483.
 have H10387 := connect choices phase te s (10387%num) (9897%num) _ E10387 T10387 H9897.
 have H12068 := select choices phase te s (12068%num) (10430%num) (10387%num) (12582%num) _ _ E12068 H10387 H12582.
 have H79195 := leaf choices phase te s (79207%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79210%num)) (@Eref VarOrder.T (79209%num))) E79195 T79195.
 have H76669 := select choices phase te s (76681%num) (79208%num) (79207%num) (76591%num) _ _ E76669 H79195 H76579.
 split;first exact (Logic.eq_trans (proj2 H9897) (Logic.eq_sym D)).
 split;first exact (proj2 H10520).
 split;first exact (Logic.eq_trans (proj2 H21023) (Logic.eq_sym R)).
 split;first exact H12069. split;last exact H76669.
 destruct H12068 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
End EventReplayDelegGuardPaths.
Module EventReplayDelegTrapPaths.
Import CSRPortData.CSRPortData CSRPortTrapWriteCones CSRPortTrapEdges.GroupWrites CSRPortTrapLogic.CSRPortTrapLogic.
Lemma mcounteren_output choices phase te s :
 equations choices phase te s mcounteren_slice -> widths te mcounteren_widths ->
 TE.vtyp (76593%num) te = Fuint 64 -> TE.vtyp (76594%num) te = Fuint 64 ->
 TE.vtyp (11511%num) te = Fuint 64 ->
 Store.acc 76593%num s=norm (Store.acc 76593%num s) ->
 Store.acc 76594%num s=norm (Store.acc 76594%num s) ->
 Store.acc 11511%num s=norm (Store.acc 11511%num s) ->
 active s 10430%num=false ->
 Store.acc 9893%num s=Store.acc 76594%num s /\
 Store.acc 10536%num s=norm (resolve (mcounteren_write s) (Store.acc (11511%num) s)) /\
 wire te s 12061%num (zeros 64) /\
 wire te s 12060%num (resolve (mcounteren_write s) (Store.acc (11511%num) s)) /\
 wire te s 76691%num (choose s 79180%num (Store.acc 79179%num s) (Store.acc 76593%num s)).
Proof.
 move=> E T Tv Td Tr V D R Off.
 have H76581:wire te s 76593%num (Store.acc 76593%num s):=conj Tv V.
 have H76582:wire te s 76594%num (Store.acc 76594%num s):=conj Td D.
 have H11511:wire te s 11511%num (Store.acc 11511%num s):=conj Tr R.
 pose old:=Store.acc 11511%num s.
 destruct T as [T9893 T].
 destruct T as [T9514 T].
 destruct T as [T8148 T].
 destruct T as [T8841 T].
 destruct T as [T76335 T].
 destruct T as [T10536 T].
 destruct T as [T12578 T].
 destruct T as [T31564 T].
 destruct T as [T31570 T].
 destruct T as [T31575 T].
 destruct T as [T31581 T].
 destruct T as [T31587 T].
 destruct T as [T31618 T].
 destruct T as [T11512 T].
 destruct T as [T10383 T].
 destruct T as [T79167 T].
 destruct E as [E76906 E].
 destruct E as [E76335 E].
 destruct E as [E8841 E].
 destruct E as [E8147 E].
 destruct E as [E8148 E].
 destruct E as [E9513 E].
 destruct E as [E9514 E].
 destruct E as [E9893 E].
 destruct E as [E31564 E].
 destruct E as [E31570 E].
 destruct E as [E31575 E].
 destruct E as [E31581 E].
 destruct E as [E31587 E].
 destruct E as [E31618 E].
 destruct E as [E11512 E].
 destruct E as [E21064 E].
 destruct E as [E31590 E].
 destruct E as [E31589 E].
 destruct E as [E31588 E].
 destruct E as [E31582 E].
 destruct E as [E31586 E].
 destruct E as [E31585 E].
 destruct E as [E31584 E].
 destruct E as [E31583 E].
 destruct E as [E31576 E].
 destruct E as [E31580 E].
 destruct E as [E31579 E].
 destruct E as [E31578 E].
 destruct E as [E31577 E].
 destruct E as [E31571 E].
 destruct E as [E31574 E].
 destruct E as [E31573 E].
 destruct E as [E31572 E].
 destruct E as [E31565 E].
 destruct E as [E31569 E].
 destruct E as [E31568 E].
 destruct E as [E31567 E].
 destruct E as [E31566 E].
 destruct E as [E31559 E].
 destruct E as [E31563 E].
 destruct E as [E31562 E].
 destruct E as [E31561 E].
 destruct E as [E31560 E].
 destruct E as [E31558 E].
 destruct E as [E31557 E].
 destruct E as [E13759 E].
 destruct E as [E12578 E].
 destruct E as [E10536 E].
 destruct E as [E10008 E].
 destruct E as [E13476 E].
 destruct E as [E13475 E].
 destruct E as [E12061 E].
 destruct E as [E10383 E].
 destruct E as [E12060 E].
 destruct E as [E79167 E].
 destruct E as [E76679 E].
 have H76906 := alias choices phase te s (76918%num) (76594%num) _ E76906 H76582.
 have H76335 := connect choices phase te s (76347%num) (76918%num) _ E76335 T76335 H76906.
 have H8841 := connect choices phase te s (8841%num) (76347%num) _ E8841 T8841 H76335.
 have H8147 := alias choices phase te s (8147%num) (8841%num) _ E8147 H8841.
 have H8148 := connect choices phase te s (8148%num) (8147%num) _ E8148 T8148 H8147.
 have H9513 := alias choices phase te s (9513%num) (8148%num) _ E9513 H8148.
 have H9514 := connect choices phase te s (9514%num) (9513%num) _ E9514 T9514 H9513.
 have H9893 := connect choices phase te s (9893%num) (9514%num) _ E9893 T9893 H9514.
 have H31564 := leaf choices phase te s (31564%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31612%num)) (@Eref VarOrder.T (31611%num))) E31564 T31564.
 have H31570 := leaf choices phase te s (31570%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31607%num)) (@Eref VarOrder.T (31606%num))) E31570 T31570.
 have H31575 := leaf choices phase te s (31575%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31602%num)) (@Eref VarOrder.T (31601%num))) E31575 T31575.
 have H31581 := leaf choices phase te s (31581%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31597%num)) (@Eref VarOrder.T (31596%num))) E31581 T31581.
 have H31587 := leaf choices phase te s (31587%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31592%num)) (@Eref VarOrder.T (31591%num))) E31587 T31587.
 have H31618 := leaf choices phase te s (31618%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31620%num)) (@Eref VarOrder.T (31619%num))) E31618 T31618.
 have H11512 := connect choices phase te s (11512%num) (11511%num) _ E11512 T11512 H11511.
 have H21064 := alias choices phase te s (21064%num) (11512%num) _ E21064 H11512.
 pose e31590 := choose s (31556%num) (Some (Store.acc (31618%num) s)) None.
 have H31590 := branch choices phase te s (31590%num) (31556%num) (31618%num) (21064%num) (Some (Store.acc (31618%num) s)) None old E31590 H31618 H21064.
 pose e31589 := choose s (30706%num) e31590 None.
 have H31589 := branch choices phase te s (31589%num) (30706%num) (31590%num) (21064%num) e31590 None old E31589 H31590 H21064.
 pose e31588 := choose s (30666%num) e31589 None.
 have H31588 := branch choices phase te s (31588%num) (30666%num) (31589%num) (21064%num) e31589 None old E31588 H31589 H21064.
 pose e31582 := choose s (30588%num) e31588 None.
 have H31582 := branch choices phase te s (31582%num) (30588%num) (31588%num) (21064%num) e31588 None old E31582 H31588 H21064.
 pose e31586 := choose s (28619%num) (Some (Store.acc (31587%num) s)) e31582.
 have H31586 := branch choices phase te s (31586%num) (28619%num) (31587%num) (31582%num) (Some (Store.acc (31587%num) s)) e31582 old E31586 H31587 H31582.
 pose e31585 := choose s (28545%num) e31586 e31582.
 have H31585 := branch choices phase te s (31585%num) (28545%num) (31586%num) (31582%num) e31586 e31582 old E31585 H31586 H31582.
 pose e31584 := choose s (28538%num) e31585 e31582.
 have H31584 := branch choices phase te s (31584%num) (28538%num) (31585%num) (31582%num) e31585 e31582 old E31584 H31585 H31582.
 pose e31583 := choose s (28500%num) e31584 e31582.
 have H31583 := branch choices phase te s (31583%num) (28500%num) (31584%num) (31582%num) e31584 e31582 old E31583 H31584 H31582.
 pose e31576 := choose s (28418%num) e31583 e31582.
 have H31576 := branch choices phase te s (31576%num) (28418%num) (31583%num) (31582%num) e31583 e31582 old E31576 H31583 H31582.
 pose e31580 := choose s (26449%num) (Some (Store.acc (31581%num) s)) e31576.
 have H31580 := branch choices phase te s (31580%num) (26449%num) (31581%num) (31576%num) (Some (Store.acc (31581%num) s)) e31576 old E31580 H31581 H31576.
 pose e31579 := choose s (26375%num) e31580 e31576.
 have H31579 := branch choices phase te s (31579%num) (26375%num) (31580%num) (31576%num) e31580 e31576 old E31579 H31580 H31576.
 pose e31578 := choose s (26368%num) e31579 e31576.
 have H31578 := branch choices phase te s (31578%num) (26368%num) (31579%num) (31576%num) e31579 e31576 old E31578 H31579 H31576.
 pose e31577 := choose s (26329%num) e31578 e31576.
 have H31577 := branch choices phase te s (31577%num) (26329%num) (31578%num) (31576%num) e31578 e31576 old E31577 H31578 H31576.
 pose e31571 := choose s (26247%num) e31577 e31576.
 have H31571 := branch choices phase te s (31571%num) (26247%num) (31577%num) (31576%num) e31577 e31576 old E31571 H31577 H31576.
 pose e31574 := choose s (24244%num) (Some (Store.acc (31575%num) s)) e31571.
 have H31574 := branch choices phase te s (31574%num) (24244%num) (31575%num) (31571%num) (Some (Store.acc (31575%num) s)) e31571 old E31574 H31575 H31571.
 pose e31573 := choose s (24168%num) e31574 e31571.
 have H31573 := branch choices phase te s (31573%num) (24168%num) (31574%num) (31571%num) e31574 e31571 old E31573 H31574 H31571.
 pose e31572 := choose s (24129%num) e31573 e31571.
 have H31572 := branch choices phase te s (31572%num) (24129%num) (31573%num) (31571%num) e31573 e31571 old E31572 H31573 H31571.
 pose e31565 := choose s (24051%num) e31572 e31571.
 have H31565 := branch choices phase te s (31565%num) (24051%num) (31572%num) (31571%num) e31572 e31571 old E31565 H31572 H31571.
 pose e31569 := choose s (22082%num) (Some (Store.acc (31570%num) s)) e31565.
 have H31569 := branch choices phase te s (31569%num) (22082%num) (31570%num) (31565%num) (Some (Store.acc (31570%num) s)) e31565 old E31569 H31570 H31565.
 pose e31568 := choose s (22008%num) e31569 e31565.
 have H31568 := branch choices phase te s (31568%num) (22008%num) (31569%num) (31565%num) e31569 e31565 old E31568 H31569 H31565.
 pose e31567 := choose s (22003%num) e31568 e31565.
 have H31567 := branch choices phase te s (31567%num) (22003%num) (31568%num) (31565%num) e31568 e31565 old E31567 H31568 H31565.
 pose e31566 := choose s (21965%num) e31567 e31565.
 have H31566 := branch choices phase te s (31566%num) (21965%num) (31567%num) (31565%num) e31567 e31565 old E31566 H31567 H31565.
 pose e31559 := choose s (21887%num) e31566 e31565.
 have H31559 := branch choices phase te s (31559%num) (21887%num) (31566%num) (31565%num) e31566 e31565 old E31559 H31566 H31565.
 pose e31563 := choose s (19750%num) (Some (Store.acc (31564%num) s)) e31559.
 have H31563 := branch choices phase te s (31563%num) (19750%num) (31564%num) (31559%num) (Some (Store.acc (31564%num) s)) e31559 old E31563 H31564 H31559.
 pose e31562 := choose s (19676%num) e31563 e31559.
 have H31562 := branch choices phase te s (31562%num) (19676%num) (31563%num) (31559%num) e31563 e31559 old E31562 H31563 H31559.
 pose e31561 := choose s (19670%num) e31562 e31559.
 have H31561 := branch choices phase te s (31561%num) (19670%num) (31562%num) (31559%num) e31562 e31559 old E31561 H31562 H31559.
 pose e31560 := choose s (19631%num) e31561 e31559.
 have H31560 := branch choices phase te s (31560%num) (19631%num) (31561%num) (31559%num) e31561 e31559 old E31560 H31561 H31559.
 pose e31558 := choose s (19553%num) e31560 e31559.
 have H31558 := branch choices phase te s (31558%num) (19553%num) (31560%num) (31559%num) e31560 e31559 old E31558 H31560 H31559.
 pose e31557 := choose s (11610%num) e31558 None.
 have H31557 := branch choices phase te s (31557%num) (11610%num) (31558%num) (21064%num) e31558 None old E31557 H31558 H21064.
 change (wire te s (31557%num) (resolve (mcounteren_write s) old)) in H31557.
 have H13759 := alias choices phase te s (13759%num) (31557%num) _ E13759 H31557.
 have H12578 := connect choices phase te s (12578%num) (13759%num) _ E12578 T12578 H13759.
 have H10536 := connect choices phase te s (10536%num) (12578%num) _ E10536 T10536 H12578.
 have H13476 : wire te s (13476%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13476%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13476 Logic.eq_refl.
 have H13475 := alias choices phase te s (13475%num) (13476%num) _ E13475 H13476.
 have H12061 := alias choices phase te s (12061%num) (13475%num) _ E12061 H13475.
 have H10383 := connect choices phase te s (10383%num) (9893%num) _ E10383 T10383 H9893.
 have H12060 := select choices phase te s (12060%num) (10430%num) (10383%num) (12578%num) _ _ E12060 H10383 H12578.
 have H79167 := leaf choices phase te s (79179%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79182%num)) (@Eref VarOrder.T (79181%num))) E79167 T79167.
 have H76679 := select choices phase te s (76691%num) (79180%num) (79179%num) (76593%num) _ _ E76679 H79167 H76581.
 split;first exact (Logic.eq_trans (proj2 H9893) (Logic.eq_sym D)).
 split;first exact (proj2 H10536).
 split;first exact H12061. split;last exact H76679.
 destruct H12060 as [Ty Value]. split;first exact Ty.
 by rewrite Value /choose Off.
Qed.
End EventReplayDelegTrapPaths.
Definition event_deleg_path_audit:=(@EventReplayDelegGuardPaths.mideleg_output,@EventReplayDelegGuardPaths.medeleg_output,@EventReplayDelegTrapPaths.mcounteren_output).
Print Assumptions event_deleg_path_audit.
