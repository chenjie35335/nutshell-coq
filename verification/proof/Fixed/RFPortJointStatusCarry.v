From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require Import CSRPortStatusCones CSRPortStatusPorts CSRPortStatusTrace
 CSRPortTrapMux CSRPortTrapLogic CSRPortPhysical CSRPortStatusPacked CSRPortStatusShape CSRPortStatusMasks
 CSRPortStatusIntent CSRPortALU CSRPortActivity ActualEdgeSnapshot RegisterEdge.
From NutProof Require Import LoExpressionFacts.
Module RFJointStatusPaths.
Import CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortStatusWriteCones CSRPortStatusPorts.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.

(* Both original status checks share these two full 64-bit operands.
   Keep their output and update paths separate even at an idle cycle. *)
Lemma paths choices phase te s :
 equations choices phase te s mstatus_slice -> widths te mstatus_widths ->
 TE.vtyp 76599%num te=Fuint 64 ->TE.vtyp 76600%num te=Fuint 64 ->TE.vtyp 11523%num te=Fuint 64 ->
 Store.acc 76599%num s=norm (Store.acc 76599%num s) ->
 Store.acc 76600%num s=norm (Store.acc 76600%num s) ->
 Store.acc 11523%num s=norm (Store.acc 11523%num s) ->
 active s 10430%num=false ->
 Store.acc 9899%num s=Store.acc 76600%num s /\
 Store.acc 10499%num s=norm (resolve (mstatus_write s) (Store.acc 11523%num s)) /\
 Store.acc 21061%num s=Store.acc 11523%num s /\
 wire te s 12073%num status_reset /\
 wire te s 12072%num (resolve (mstatus_write s) (Store.acc 11523%num s)) /\
 wire te s 76682%num (resolve (mstatus_port s) (Store.acc 76599%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76587:wire te s 76599%num (Store.acc 76599%num s):=conj Tv V.
 have H76588:wire te s 76600%num (Store.acc 76600%num s):=conj Td D.
 have H11523:wire te s 11523%num (Store.acc 11523%num s):=conj Tr R.
 destruct T as [T9899 T].
 destruct T as [T9526 T].
 destruct T as [T8160 T].
 destruct T as [T8847 T].
 destruct T as [T76341 T].
 destruct T as [T10499 T].
 destruct T as [T12584 T].
 destruct T as [T41712 T].
 destruct T as [T41719 T].
 destruct T as [T41720 T].
 destruct T as [T41727 T].
 destruct T as [T41728 T].
 destruct T as [T41734 T].
 destruct T as [T41735 T].
 destruct T as [T41742 T].
 destruct T as [T41743 T].
 destruct T as [T41750 T].
 destruct T as [T41751 T].
 destruct T as [T41757 T].
 destruct T as [T43401 T].
 destruct T as [T45130 T].
 destruct T as [T11524 T].
 destruct T as [T45356 T].
 destruct T as [T10389 T].
 destruct T as [T77882 T].
 destruct T as [T78020 T].
 destruct T as [T78121 T].
 destruct T as [T78223 T].
 destruct T as [T79092 T].
 destruct T as [T79148 T].
 destruct E as [E76912 E].
 destruct E as [E76341 E].
 destruct E as [E8847 E].
 destruct E as [E8159 E].
 destruct E as [E8160 E].
 destruct E as [E9525 E].
 destruct E as [E9526 E].
 destruct E as [E9899 E].
 destruct E as [E41712 E].
 destruct E as [E41719 E].
 destruct E as [E41720 E].
 destruct E as [E41727 E].
 destruct E as [E41728 E].
 destruct E as [E41734 E].
 destruct E as [E41735 E].
 destruct E as [E41742 E].
 destruct E as [E41743 E].
 destruct E as [E41750 E].
 destruct E as [E41751 E].
 destruct E as [E41757 E].
 destruct E as [E43401 E].
 destruct E as [E45130 E].
 destruct E as [E11524 E].
 destruct E as [E21061 E].
 destruct E as [E45356 E].
 destruct E as [E45348 E].
 destruct E as [E45120 E].
 destruct E as [E45121 E].
 destruct E as [E41752 E].
 destruct E as [E41756 E].
 destruct E as [E41755 E].
 destruct E as [E41754 E].
 destruct E as [E41753 E].
 destruct E as [E41744 E].
 destruct E as [E41749 E].
 destruct E as [E41748 E].
 destruct E as [E41747 E].
 destruct E as [E41746 E].
 destruct E as [E41745 E].
 destruct E as [E41736 E].
 destruct E as [E41741 E].
 destruct E as [E41740 E].
 destruct E as [E41739 E].
 destruct E as [E41738 E].
 destruct E as [E41737 E].
 destruct E as [E41729 E].
 destruct E as [E41733 E].
 destruct E as [E41732 E].
 destruct E as [E41731 E].
 destruct E as [E41730 E].
 destruct E as [E41721 E].
 destruct E as [E41726 E].
 destruct E as [E41725 E].
 destruct E as [E41724 E].
 destruct E as [E41723 E].
 destruct E as [E41722 E].
 destruct E as [E41713 E].
 destruct E as [E41718 E].
 destruct E as [E41717 E].
 destruct E as [E41716 E].
 destruct E as [E41715 E].
 destruct E as [E41714 E].
 destruct E as [E19335 E].
 destruct E as [E41711 E].
 destruct E as [E41710 E].
 destruct E as [E13765 E].
 destruct E as [E12584 E].
 destruct E as [E10499 E].
 destruct E as [E10014 E].
 destruct E as [E13489 E].
 destruct E as [E13488 E].
 destruct E as [E12073 E].
 destruct E as [E10389 E].
 destruct E as [E12072 E].
 destruct E as [E77882 E].
 destruct E as [E78020 E].
 destruct E as [E78121 E].
 destruct E as [E78223 E].
 destruct E as [E79092 E].
 destruct E as [E79148 E].
 destruct E as [E79091 E].
 destruct E as [E78222 E].
 destruct E as [E78120 E].
 destruct E as [E78019 E].
 destruct E as [E77881 E].
 destruct E as [E76670 E].
 have H76912 := alias choices phase te s (76924%num) (76600%num) _ E76912 H76588.
 have H76341 := connect choices phase te s (76353%num) (76924%num) _ E76341 T76341 H76912.
 have H8847 := connect choices phase te s (8847%num) (76353%num) _ E8847 T8847 H76341.
 have H8159 := alias choices phase te s (8159%num) (8847%num) _ E8159 H8847.
 have H8160 := connect choices phase te s (8160%num) (8159%num) _ E8160 T8160 H8159.
 have H9525 := alias choices phase te s (9525%num) (8160%num) _ E9525 H8160.
 have H9526 := connect choices phase te s (9526%num) (9525%num) _ E9526 T9526 H9525.
 have H9899 := connect choices phase te s (9899%num) (9526%num) _ E9899 T9899 H9526.
 have H41712 := leaf choices phase te s (41712%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43278%num)) (@Eref VarOrder.T (43277%num))) E41712 T41712.
 have H41719 := leaf choices phase te s (41719%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43140%num)) (@Eref VarOrder.T (43139%num))) E41719 T41719.
 have H41720 := leaf choices phase te s (41720%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43002%num)) (@Eref VarOrder.T (43001%num))) E41720 T41720.
 have H41727 := leaf choices phase te s (41727%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42864%num)) (@Eref VarOrder.T (42863%num))) E41727 T41727.
 have H41728 := leaf choices phase te s (41728%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42726%num)) (@Eref VarOrder.T (42725%num))) E41728 T41728.
 have H41734 := leaf choices phase te s (41734%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42588%num)) (@Eref VarOrder.T (42587%num))) E41734 T41734.
 have H41735 := leaf choices phase te s (41735%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42450%num)) (@Eref VarOrder.T (42449%num))) E41735 T41735.
 have H41742 := leaf choices phase te s (41742%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42312%num)) (@Eref VarOrder.T (42311%num))) E41742 T41742.
 have H41743 := leaf choices phase te s (41743%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42174%num)) (@Eref VarOrder.T (42173%num))) E41743 T41743.
 have H41750 := leaf choices phase te s (41750%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (42036%num)) (@Eref VarOrder.T (42035%num))) E41750 T41750.
 have H41751 := leaf choices phase te s (41751%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41898%num)) (@Eref VarOrder.T (41897%num))) E41751 T41751.
 have H41757 := leaf choices phase te s (41757%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41759%num)) (@Eref VarOrder.T (41758%num))) E41757 T41757.
 have H43401 := leaf choices phase te s (43401%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43403%num)) (@Eref VarOrder.T (43402%num))) E43401 T43401.
 have H45130 := leaf choices phase te s (45130%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (45211%num)) (@Eref VarOrder.T (45210%num))) E45130 T45130.
 have H11524 := connect choices phase te s (11524%num) (11523%num) _ E11524 T11524 H11523.
 have H21061 := alias choices phase te s (21061%num) (11524%num) _ E21061 H11524.
 have H45356 := leaf choices phase te s (45356%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (50283%num)) (@Eref VarOrder.T (50282%num))) E45356 T45356.
 pose e45348 := choose s (45354%num) None (Some (Store.acc (45356%num) s)).
 have H45348 := branch choices phase te s (45348%num) (45354%num) (21061%num) (45356%num) None (Some (Store.acc (45356%num) s)) (Store.acc (11523%num) s) E45348 H21061 H45356.
 pose e45120 := choose s (45344%num) e45348 None.
 have H45120 := branch choices phase te s (45120%num) (45344%num) (45348%num) (21061%num) e45348 None (Store.acc (11523%num) s) E45120 H45348 H21061.
 pose e45121 := choose s (45128%num) (Some (Store.acc (45130%num) s)) e45120.
 have H45121 := branch choices phase te s (45121%num) (45128%num) (45130%num) (45120%num) (Some (Store.acc (45130%num) s)) e45120 (Store.acc (11523%num) s) E45121 H45130 H45120.
 pose e41752 := choose s (45115%num) e45121 e45120.
 have H41752 := branch choices phase te s (41752%num) (45115%num) (45121%num) (45120%num) e45121 e45120 (Store.acc (11523%num) s) E41752 H45121 H45120.
 pose e41756 := choose s (41709%num) (Some (Store.acc (43401%num) s)) e41752.
 have H41756 := branch choices phase te s (41756%num) (41709%num) (43401%num) (41752%num) (Some (Store.acc (43401%num) s)) e41752 (Store.acc (11523%num) s) E41756 H43401 H41752.
 pose e41755 := choose s (31552%num) (Some (Store.acc (41757%num) s)) e41756.
 have H41755 := branch choices phase te s (41755%num) (31552%num) (41757%num) (41756%num) (Some (Store.acc (41757%num) s)) e41756 (Store.acc (11523%num) s) E41755 H41757 H41756.
 pose e41754 := choose s (30706%num) e41755 e41752.
 have H41754 := branch choices phase te s (41754%num) (30706%num) (41755%num) (41752%num) e41755 e41752 (Store.acc (11523%num) s) E41754 H41755 H41752.
 pose e41753 := choose s (30666%num) e41754 e41752.
 have H41753 := branch choices phase te s (41753%num) (30666%num) (41754%num) (41752%num) e41754 e41752 (Store.acc (11523%num) s) E41753 H41754 H41752.
 pose e41744 := choose s (30588%num) e41753 e41752.
 have H41744 := branch choices phase te s (41744%num) (30588%num) (41753%num) (41752%num) e41753 e41752 (Store.acc (11523%num) s) E41744 H41753 H41752.
 pose e41749 := choose s (29329%num) (Some (Store.acc (41751%num) s)) e41744.
 have H41749 := branch choices phase te s (41749%num) (29329%num) (41751%num) (41744%num) (Some (Store.acc (41751%num) s)) e41744 (Store.acc (11523%num) s) E41749 H41751 H41744.
 pose e41748 := choose s (28615%num) (Some (Store.acc (41750%num) s)) e41749.
 have H41748 := branch choices phase te s (41748%num) (28615%num) (41750%num) (41749%num) (Some (Store.acc (41750%num) s)) e41749 (Store.acc (11523%num) s) E41748 H41750 H41749.
 pose e41747 := choose s (28545%num) e41748 e41744.
 have H41747 := branch choices phase te s (41747%num) (28545%num) (41748%num) (41744%num) e41748 e41744 (Store.acc (11523%num) s) E41747 H41748 H41744.
 pose e41746 := choose s (28538%num) e41747 e41744.
 have H41746 := branch choices phase te s (41746%num) (28538%num) (41747%num) (41744%num) e41747 e41744 (Store.acc (11523%num) s) E41746 H41747 H41744.
 pose e41745 := choose s (28500%num) e41746 e41744.
 have H41745 := branch choices phase te s (41745%num) (28500%num) (41746%num) (41744%num) e41746 e41744 (Store.acc (11523%num) s) E41745 H41746 H41744.
 pose e41736 := choose s (28418%num) e41745 e41744.
 have H41736 := branch choices phase te s (41736%num) (28418%num) (41745%num) (41744%num) e41745 e41744 (Store.acc (11523%num) s) E41736 H41745 H41744.
 pose e41741 := choose s (27159%num) (Some (Store.acc (41743%num) s)) e41736.
 have H41741 := branch choices phase te s (41741%num) (27159%num) (41743%num) (41736%num) (Some (Store.acc (41743%num) s)) e41736 (Store.acc (11523%num) s) E41741 H41743 H41736.
 pose e41740 := choose s (26445%num) (Some (Store.acc (41742%num) s)) e41741.
 have H41740 := branch choices phase te s (41740%num) (26445%num) (41742%num) (41741%num) (Some (Store.acc (41742%num) s)) e41741 (Store.acc (11523%num) s) E41740 H41742 H41741.
 pose e41739 := choose s (26375%num) e41740 e41736.
 have H41739 := branch choices phase te s (41739%num) (26375%num) (41740%num) (41736%num) e41740 e41736 (Store.acc (11523%num) s) E41739 H41740 H41736.
 pose e41738 := choose s (26368%num) e41739 e41736.
 have H41738 := branch choices phase te s (41738%num) (26368%num) (41739%num) (41736%num) e41739 e41736 (Store.acc (11523%num) s) E41738 H41739 H41736.
 pose e41737 := choose s (26329%num) e41738 e41736.
 have H41737 := branch choices phase te s (41737%num) (26329%num) (41738%num) (41736%num) e41738 e41736 (Store.acc (11523%num) s) E41737 H41738 H41736.
 pose e41729 := choose s (26247%num) e41737 e41736.
 have H41729 := branch choices phase te s (41729%num) (26247%num) (41737%num) (41736%num) e41737 e41736 (Store.acc (11523%num) s) E41729 H41737 H41736.
 pose e41733 := choose s (24954%num) (Some (Store.acc (41735%num) s)) e41729.
 have H41733 := branch choices phase te s (41733%num) (24954%num) (41735%num) (41729%num) (Some (Store.acc (41735%num) s)) e41729 (Store.acc (11523%num) s) E41733 H41735 H41729.
 pose e41732 := choose s (24240%num) (Some (Store.acc (41734%num) s)) e41733.
 have H41732 := branch choices phase te s (41732%num) (24240%num) (41734%num) (41733%num) (Some (Store.acc (41734%num) s)) e41733 (Store.acc (11523%num) s) E41732 H41734 H41733.
 pose e41731 := choose s (24168%num) e41732 e41729.
 have H41731 := branch choices phase te s (41731%num) (24168%num) (41732%num) (41729%num) e41732 e41729 (Store.acc (11523%num) s) E41731 H41732 H41729.
 pose e41730 := choose s (24129%num) e41731 e41729.
 have H41730 := branch choices phase te s (41730%num) (24129%num) (41731%num) (41729%num) e41731 e41729 (Store.acc (11523%num) s) E41730 H41731 H41729.
 pose e41721 := choose s (24051%num) e41730 e41729.
 have H41721 := branch choices phase te s (41721%num) (24051%num) (41730%num) (41729%num) e41730 e41729 (Store.acc (11523%num) s) E41721 H41730 H41729.
 pose e41726 := choose s (22792%num) (Some (Store.acc (41728%num) s)) e41721.
 have H41726 := branch choices phase te s (41726%num) (22792%num) (41728%num) (41721%num) (Some (Store.acc (41728%num) s)) e41721 (Store.acc (11523%num) s) E41726 H41728 H41721.
 pose e41725 := choose s (22078%num) (Some (Store.acc (41727%num) s)) e41726.
 have H41725 := branch choices phase te s (41725%num) (22078%num) (41727%num) (41726%num) (Some (Store.acc (41727%num) s)) e41726 (Store.acc (11523%num) s) E41725 H41727 H41726.
 pose e41724 := choose s (22008%num) e41725 e41721.
 have H41724 := branch choices phase te s (41724%num) (22008%num) (41725%num) (41721%num) e41725 e41721 (Store.acc (11523%num) s) E41724 H41725 H41721.
 pose e41723 := choose s (22003%num) e41724 e41721.
 have H41723 := branch choices phase te s (41723%num) (22003%num) (41724%num) (41721%num) e41724 e41721 (Store.acc (11523%num) s) E41723 H41724 H41721.
 pose e41722 := choose s (21965%num) e41723 e41721.
 have H41722 := branch choices phase te s (41722%num) (21965%num) (41723%num) (41721%num) e41723 e41721 (Store.acc (11523%num) s) E41722 H41723 H41721.
 pose e41713 := choose s (21887%num) e41722 e41721.
 have H41713 := branch choices phase te s (41713%num) (21887%num) (41722%num) (41721%num) e41722 e41721 (Store.acc (11523%num) s) E41713 H41722 H41721.
 pose e41718 := choose s (20460%num) (Some (Store.acc (41720%num) s)) e41713.
 have H41718 := branch choices phase te s (41718%num) (20460%num) (41720%num) (41713%num) (Some (Store.acc (41720%num) s)) e41713 (Store.acc (11523%num) s) E41718 H41720 H41713.
 pose e41717 := choose s (19746%num) (Some (Store.acc (41719%num) s)) e41718.
 have H41717 := branch choices phase te s (41717%num) (19746%num) (41719%num) (41718%num) (Some (Store.acc (41719%num) s)) e41718 (Store.acc (11523%num) s) E41717 H41719 H41718.
 pose e41716 := choose s (19676%num) e41717 e41713.
 have H41716 := branch choices phase te s (41716%num) (19676%num) (41717%num) (41713%num) e41717 e41713 (Store.acc (11523%num) s) E41716 H41717 H41713.
 pose e41715 := choose s (19670%num) e41716 e41713.
 have H41715 := branch choices phase te s (41715%num) (19670%num) (41716%num) (41713%num) e41716 e41713 (Store.acc (11523%num) s) E41715 H41716 H41713.
 pose e41714 := choose s (19631%num) e41715 e41713.
 have H41714 := branch choices phase te s (41714%num) (19631%num) (41715%num) (41713%num) e41715 e41713 (Store.acc (11523%num) s) E41714 H41715 H41713.
 pose e19335 := choose s (19553%num) e41714 e41713.
 have H19335 := branch choices phase te s (19335%num) (19553%num) (41714%num) (41713%num) e41714 e41713 (Store.acc (11523%num) s) E19335 H41714 H41713.
 pose e41711 := choose s (19315%num) (Some (Store.acc (41712%num) s)) e19335.
 have H41711 := branch choices phase te s (41711%num) (19315%num) (41712%num) (19335%num) (Some (Store.acc (41712%num) s)) e19335 (Store.acc (11523%num) s) E41711 H41712 H19335.
 pose e41710 := choose s (11610%num) e41711 None.
 have H41710 := branch choices phase te s (41710%num) (11610%num) (41711%num) (21061%num) e41711 None (Store.acc (11523%num) s) E41710 H41711 H21061.
 change (wire te s (41710%num) (resolve (mstatus_write s) (Store.acc (11523%num) s))) in H41710.
 have H13765 := alias choices phase te s (13765%num) (41710%num) _ E13765 H41710.
 have H12584 := connect choices phase te s (12584%num) (13765%num) _ E12584 T12584 H13765.
 have H10499 := connect choices phase te s (10499%num) (12584%num) _ E10499 T10499 H12584.
 have H13489 : wire te s (13489%num) status_reset := CSRZero.CSRZero.node choices phase [::] te s (13489%num) _ E13489 Logic.eq_refl.
 have H13488 := alias choices phase te s (13488%num) (13489%num) _ E13488 H13489.
 have H12073 := alias choices phase te s (12073%num) (13488%num) _ E12073 H13488.
 have H10389 := connect choices phase te s (10389%num) (9899%num) _ E10389 T10389 H9899.
 have H12072 := select choices phase te s (12072%num) (10430%num) (10389%num) (12584%num) _ _ E12072 H10389 H12584.
 have H77882 := leaf choices phase te s (77894%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (77911%num)) (@Eref VarOrder.T (77910%num))) E77882 T77882.
 have H78020 := leaf choices phase te s (78032%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78036%num)) (@Eref VarOrder.T (78035%num))) E78020 T78020.
 have H78121 := leaf choices phase te s (78133%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78137%num)) (@Eref VarOrder.T (78136%num))) E78121 T78121.
 have H78223 := leaf choices phase te s (78235%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78240%num)) (@Eref VarOrder.T (78239%num))) E78223 T78223.
 have H79092 := leaf choices phase te s (79104%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79107%num)) (@Eref VarOrder.T (79106%num))) E79092 T79092.
 have H79148 := leaf choices phase te s (79160%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (79163%num)) (@Eref VarOrder.T (79162%num))) E79148 T79148.
 have H79091 := select choices phase te s (79103%num) (79161%num) (79160%num) (76599%num) _ _ E79091 H79148 H76587.
 have H78222 := select choices phase te s (78234%num) (79105%num) (79104%num) (79103%num) _ _ E78222 H79092 H79091.
 have H78120 := select choices phase te s (78132%num) (78233%num) (78235%num) (78234%num) _ _ E78120 H78223 H78222.
 have H78019 := select choices phase te s (78031%num) (78131%num) (78133%num) (78132%num) _ _ E78019 H78121 H78120.
 have H77881 := select choices phase te s (77893%num) (78033%num) (78032%num) (78031%num) _ _ E77881 H78020 H78019.
 have H76670 := select choices phase te s (76682%num) (77895%num) (77894%num) (77893%num) _ _ E76670 H77882 H77881.

 split;first exact (Logic.eq_trans (proj2 H9899) (Logic.eq_sym D)).
 split;first exact (proj2 H10499).
 split;first exact (Logic.eq_trans (proj2 H21061) (Logic.eq_sym R)).
 split;first exact H12073. split.
 - destruct H12072 as [Ty Value]. split;first exact Ty. by rewrite Value /choose NoSync.
 unfold mstatus_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76670.
Qed.
End RFJointStatusPaths.
Module RFJointStatusCarry.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortStatusPorts CSRPortStatusBindings CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition execute x old:=if reset x then status_reset else norm (resolve (mstatus_port x) old).
Definition report x old:=norm (resolve (mstatus_write x) old).
Definition retire x old:=if active x 10444%num then status_reset else report x old.
Fixpoint core (xs:seq Store.t):=if xs is x::older then execute x (core older) else zeros 64.
Fixpoint spec (xs:seq Store.t):=if xs is x::older then retire x (spec older) else zeros 64.
Definition visible (xs:seq Store.t):=if xs is x::older then report x (spec older) else zeros 64.
Lemma core_norm xs:core xs=norm (core xs).
Proof.
 case:xs=>[|x older];first reflexivity. cbn [core]. rewrite /execute. case:(reset x);first reflexivity.
 exact (Logic.eq_sym (twice _)).
Qed.
Lemma spec_norm xs:spec xs=norm (spec xs).
Proof.
 case:xs=>[|x older];first reflexivity. cbn [spec]. rewrite /retire. case:(active x 10444%num);first reflexivity.
 exact (Logic.eq_sym (twice _)).
Qed.
Definition held xs st:=
 Store.acc 76599%num (C.next_registers st)=core xs /\
 Store.acc 76600%num (C.next_registers st)=core (behead xs) /\
 Store.acc 11523%num (C.next_registers st)=spec xs.
Definition ports xs x:=
 Store.acc 9899%num x=core (behead (behead xs)) /\
 Store.acc 10499%num x=visible xs /\
 Store.acc 21061%num x=spec (behead xs).
Lemma input_view {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortStatusWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortStatusWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).

Lemma carry old:C.state_at [::] prev=Some old ->
 Store.acc 76599%num x=Store.acc 76599%num (C.next_registers old) /\
 Store.acc 76600%num x=Store.acc 76600%num (C.next_registers old) /\
 Store.acc 11523%num x=Store.acc 11523%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76599%num ltac:(by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mstatus_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76600%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mstatus_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11523%num ltac:(do 4 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mstatus_spec_binding Curr)).
Qed.
Lemma step old past:C.state_at [::] prev=Some old ->held past old ->
 held (x::past) (view_state v) /\ ports (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76599%num x=norm (Store.acc 76599%num x) by rewrite D0;apply core_norm.
 have LW:Store.acc 76600%num x=norm (Store.acc 76600%num x) by rewrite L0;apply core_norm.
 have RW:Store.acc 11523%num x=norm (Store.acc 11523%num x) by rewrite R1;apply spec_norm.
 have [_ [W [_ E1]]]:=input_view v Eval.
 have [Types Ws]:=CSRPortStatusTrace.widths_cat te CSRPortStatusWriteCertificate.reg_widths _ W.
 have [_ W1]:=CSRPortStatusTrace.widths_cat te CSRPortStatusWriteCones.sstatus_widths _ Ws.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   RFJointStatusPaths.paths choices phase _ _ E1 W1
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) DW LW RW No.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mstatus_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mstatus_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mstatus_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (CSRPortTrapMux.CSRPortTrapMux.status_mux te x 76682%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12073%num 12072%num _ _ Boot RefPort).
 change (Store.acc 76600%num (C.next_registers (view_state v))=norm (Store.acc 76599%num x)) in NextL.
 split;last first.
 { split;first exact (Logic.eq_trans Left L0). split;last exact (Logic.eq_trans Before R1).
   rewrite Right R1. reflexivity. }
 split.
 - change (Store.acc 76599%num (C.next_registers (view_state v))=execute x (core past)).
   rewrite Dut D0 /execute. case:(reset x);reflexivity.
 split;first exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11523%num (C.next_registers (view_state v))=retire x (spec past)).
 rewrite Ref R1 /retire /report. by case:(active x 10444%num).
Qed.
End Edge.
Theorem history choices init initial xs final stores:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs final stores ->
 exists state, C.state_at [::] final=Some state /\ held stores state /\
  (stores<>[::] -> ports stores (C.current_values state)).
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - have [next [Here [s [i [env [Open [_ [_ Fin]]]]]]]]:=
     RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Init.
   exists next. split;first exact Here. split;last exact (fun N => False_rect _ (N Logic.eq_refl)).
   change (C.next_registers next = i) in Fin. unfold held. rewrite Fin.
   exact (proj2 (CSRPortStatusStep.mstatus_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have Step:=step v Eval old prior Before Hold.
 exists (view_state v). exact (conj (view_root v) (conj (proj1 Step) (fun _=>proj2 Step))).
Qed.


Lemma sized choices init start xs states stores:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states stores ->CSRPortStatusShape.sized states.
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - exact (CSRPortStatusShape.evaluation _ _ _ _ true _ Init Logic.I).
 exact (CSRPortStatusShape.evaluation _ _ _ _ false _ Eval IH).
Qed.
Lemma actual choices init start xs states x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (x::past) ->
 ports (x::past) x /\ read x 76599%num=core past.
Proof.
 move=> Init Log.
 have [p [prev [j [v [Before [X [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [st [Root [_ P]]]:=history _ _ _ _ _ _ Init Log.
 have [old [Last [[D _] _]]]:=history _ _ _ _ _ _ Init Before.
 have L:=proj1 (carry v Eval old Last). rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 rewrite X. rewrite X in P. split;first exact (P ltac:(discriminate)).
 rewrite /read L D. exact (Logic.eq_sym (core_norm _)).
Qed.
Definition silent x:=active x 77895%num=false /\ active x 78033%num=false /\
 active x 78131%num=false /\ active x 78233%num=false /\ is_zero (Store.acc 79019%num x)=true.
Lemma idle_core choices init start xs states x past:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (x::past) ->reset x=false ->silent x ->
 core (x::past)=core past.
Proof.
 move=> Init Log Clear [Trap [U [S0 [M Off]]]].
 have [p [prev [j [v [_ [X [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Size:=sized _ _ _ _ _ _ Init Log.
 have Shape:=CSRPortStatusLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortStatusShape.sized (view_root v) in Size.
 rewrite /CSRPortStatusLocal.good (view_root v) in Shape.
 have [Ops Body]:=Shape.
 have D:=proj1 (CSRPortStatusInstructions.status_projection _ Ops (Body (proj1 Size))).
 fold (lane_store v) in D. rewrite -X in D.
 have Empty:CSRPortStatusInstructions.status_issue x=None.
 { unfold CSRPortStatusInstructions.status_issue,choose.
   by rewrite Clear Trap U S0 M !(CSRPortActivity.CSRPortActivity.disabled _ _ Off). }
 rewrite Empty /issue Clear in D.
 have NoneHere:mstatus_port x=None:=Logic.eq_sym D.
 cbn [core]. rewrite /execute Clear NoneHere. exact (Logic.eq_sym (core_norm _)).
Qed.
Lemma idle_report x past:active x 11610%num=false ->visible (x::past)=spec past.
Proof.
 move=> Off. have Empty:mstatus_write x=None.
 { unfold mstatus_write,choose. rewrite Off. reflexivity. }
 cbn [visible]. rewrite /report Empty. exact (Logic.eq_sym (spec_norm _)).
Qed.
Lemma visible_norm xs:visible xs=norm (visible xs).
Proof. case:xs=>[|x past];first reflexivity. exact (Logic.eq_sym (twice _)). Qed.
End RFJointStatusCarry.
Module RFJointStatusObservation.
Import CheckerRows.CheckerRows RFJointStatusCarry LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition line (b:bool):=if b then CSR_sstatus else CSR_mstatus.
Lemma membership b:List.In (line b) rows.
Proof. destruct b;unfold rows;cbn [List.In];repeat first [left;reflexivity|right]. Qed.
Lemma width a:a=norm a ->size a=64.
Proof. move=> E. rewrite E /norm fit_uint_low size_low. reflexivity. Qed.
Theorem at_row choices inputs result start x past st b:
 generated_lo_run choices inputs=Some result ->ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) (x::past) ->
 C.state_at [::] (C.final_state result)=Some st ->
 enabled (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) st ->
 (property (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) <->
 core (behead past)=visible (x::past)).
Proof.
 move=> Run Init Log Root On.
 have [s [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst st.
 have [here [Here [_ Value]]]:=history _ _ _ _ _ _ Init Log.
 rewrite (S.root Snap) in Here. have Eq:=Some_inj Here. subst here.
 have [L [W _]]:=Value ltac:(discriminate).
 have Left:Store.acc (lhs (line b)) (C.current_values s)=core (behead past) by destruct b;exact L.
 have Right:Store.acc (rhs (line b)) (C.current_values s)=visible (x::past) by destruct b;exact W.
 have Size:CheckerRows.CheckerRows.width (line b)=64 by destruct b.
 have LW:size (Store.acc (lhs (line b)) (C.current_values s))=CheckerRows.CheckerRows.width (line b)
    by rewrite Left Size;exact (width _ (core_norm _)).
 have RW:size (Store.acc (rhs (line b)) (C.current_values s))=CheckerRows.CheckerRows.width (line b)
    by rewrite Right Size;exact (width _ (visible_norm _)).
 refine (iff_trans (CheckerRowsExact.CheckerRowsExact.property_iff Snap _ (membership b) LW RW) _).
 rewrite Left Right. split;[exact (fun H=>H On)|exact (fun H _=>H)].
Qed.
End RFJointStatusObservation.
Definition status_carry_audit:=
 (@RFJointStatusPaths.paths,
  @RFJointStatusCarry.carry,
  @RFJointStatusCarry.step,
  @RFJointStatusCarry.history,
  @RFJointStatusCarry.actual,
  @RFJointStatusCarry.idle_core,
  @RFJointStatusCarry.idle_report,
  @RFJointStatusObservation.at_row).
Print Assumptions status_carry_audit.
