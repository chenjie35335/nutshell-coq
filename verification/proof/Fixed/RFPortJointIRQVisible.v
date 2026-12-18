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
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortCSRVisible.
From NutFixed Require Import CSRPortIRQPorts CSRPortIRQTrace CSRPortIRQCones CSRPortIRQMasks
 CSRPortIRQIntent CSRPortIRQPolicy CSRPortStatusPolicy CSRPortReserved CSRPortArithmetic
 CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

(* Independent read and update paths taken from the two certified
   physical chains in CSRPortIRQPorts. Preserve all machine bits
   including those invisible through the supervisor alias. *)
Module RFJointIRQPaths.
Import CSRPortIRQWriteCones CSRPortIRQPorts.CSRPortIRQPorts
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 LoCircuit.LoCircuit.type_env TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma sie_output choices phase te s :
 equations choices phase te s sie_slice -> widths te sie_widths ->
 TE.vtyp 76585%num te=Fuint 64 -> TE.vtyp 76586%num te=Fuint 64 ->
 TE.vtyp 11515%num te=Fuint 64 ->
 Store.acc 76585%num s=norm (Store.acc 76585%num s) ->
 Store.acc 76586%num s=norm (Store.acc 76586%num s) ->
 Store.acc 11515%num s=norm (Store.acc 11515%num s) ->
 active s 10430%num=false ->
 Store.acc 9895%num s=Store.acc 76586%num s /\
 Store.acc 10496%num s=norm (resolve (sie_write s) (Store.acc 11515%num s)) /\
 Store.acc 21058%num s=Store.acc 11515%num s /\
 wire te s 12065%num (zeros 64) /\
 wire te s 12064%num (resolve (sie_write s) (Store.acc 11515%num s)) /\
 wire te s 76687%num (resolve (sie_port s) (Store.acc 76585%num s)).
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76573:wire te s 76585%num (Store.acc 76585%num s):=conj Tv V.
 have H76574:wire te s 76586%num (Store.acc 76586%num s):=conj Td D.
 have H11515:wire te s 11515%num (Store.acc 11515%num s):=conj Tr R.
 destruct T as [T9895 T].
 destruct T as [T9518 T].
 destruct T as [T8152 T].
 destruct T as [T8843 T].
 destruct T as [T76337 T].
 destruct T as [T10496 T].
 destruct T as [T12580 T].
 destruct T as [T41558 T].
 destruct T as [T41559 T].
 destruct T as [T41566 T].
 destruct T as [T41567 T].
 destruct T as [T41573 T].
 destruct T as [T41574 T].
 destruct T as [T41581 T].
 destruct T as [T41582 T].
 destruct T as [T41589 T].
 destruct T as [T41590 T].
 destruct T as [T41595 T].
 destruct T as [T41642 T].
 destruct T as [T11516 T].
 destruct T as [T10385 T].
 destruct T as [T79134 T].
 destruct T as [T79161 T].
 destruct E as [E76908 E].
 destruct E as [E76337 E].
 destruct E as [E8843 E].
 destruct E as [E8151 E].
 destruct E as [E8152 E].
 destruct E as [E9517 E].
 destruct E as [E9518 E].
 destruct E as [E9895 E].
 destruct E as [E41558 E].
 destruct E as [E41559 E].
 destruct E as [E41566 E].
 destruct E as [E41567 E].
 destruct E as [E41573 E].
 destruct E as [E41574 E].
 destruct E as [E41581 E].
 destruct E as [E41582 E].
 destruct E as [E41589 E].
 destruct E as [E41590 E].
 destruct E as [E41595 E].
 destruct E as [E41642 E].
 destruct E as [E11516 E].
 destruct E as [E21058 E].
 destruct E as [E41594 E].
 destruct E as [E41593 E].
 destruct E as [E41592 E].
 destruct E as [E41591 E].
 destruct E as [E41583 E].
 destruct E as [E41588 E].
 destruct E as [E41587 E].
 destruct E as [E41586 E].
 destruct E as [E41585 E].
 destruct E as [E41584 E].
 destruct E as [E41575 E].
 destruct E as [E41580 E].
 destruct E as [E41579 E].
 destruct E as [E41578 E].
 destruct E as [E41577 E].
 destruct E as [E41576 E].
 destruct E as [E41568 E].
 destruct E as [E41572 E].
 destruct E as [E41571 E].
 destruct E as [E41570 E].
 destruct E as [E41569 E].
 destruct E as [E41560 E].
 destruct E as [E41565 E].
 destruct E as [E41564 E].
 destruct E as [E41563 E].
 destruct E as [E41562 E].
 destruct E as [E41561 E].
 destruct E as [E41552 E].
 destruct E as [E41557 E].
 destruct E as [E41556 E].
 destruct E as [E41555 E].
 destruct E as [E41554 E].
 destruct E as [E41553 E].
 destruct E as [E41551 E].
 destruct E as [E41550 E].
 destruct E as [E13761 E].
 destruct E as [E12580 E].
 destruct E as [E10496 E].
 destruct E as [E9980 E].
 destruct E as [E13480 E].
 destruct E as [E13479 E].
 destruct E as [E12065 E].
 destruct E as [E10385 E].
 destruct E as [E12064 E].
 destruct E as [E79134 E].
 destruct E as [E79161 E].
 destruct E as [E79133 E].
 destruct E as [E76675 E].
 destruct E as [E10004 E].
 have H76908 := alias choices phase te s (76920%num) (76586%num) _ E76908 H76574.
 have H76337 := connect choices phase te s (76349%num) (76920%num) _ E76337 T76337 H76908.
 have H8843 := connect choices phase te s (8843%num) (76349%num) _ E8843 T8843 H76337.
 have H8151 := alias choices phase te s (8151%num) (8843%num) _ E8151 H8843.
 have H8152 := connect choices phase te s (8152%num) (8151%num) _ E8152 T8152 H8151.
 have H9517 := alias choices phase te s (9517%num) (8152%num) _ E9517 H8152.
 have H9518 := connect choices phase te s (9518%num) (9517%num) _ E9518 T9518 H9517.
 have H9895 := connect choices phase te s (9895%num) (9518%num) _ E9895 T9895 H9518.
 have H41558 := leaf choices phase te s (41558%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41638%num)) (@Eref VarOrder.T (41637%num))) E41558 T41558.
 have H41559 := leaf choices phase te s (41559%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41633%num)) (@Eref VarOrder.T (41632%num))) E41559 T41559.
 have H41566 := leaf choices phase te s (41566%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41630%num)) (@Eref VarOrder.T (41629%num))) E41566 T41566.
 have H41567 := leaf choices phase te s (41567%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41625%num)) (@Eref VarOrder.T (41624%num))) E41567 T41567.
 have H41573 := leaf choices phase te s (41573%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41622%num)) (@Eref VarOrder.T (41621%num))) E41573 T41573.
 have H41574 := leaf choices phase te s (41574%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41617%num)) (@Eref VarOrder.T (41616%num))) E41574 T41574.
 have H41581 := leaf choices phase te s (41581%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41614%num)) (@Eref VarOrder.T (41613%num))) E41581 T41581.
 have H41582 := leaf choices phase te s (41582%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41609%num)) (@Eref VarOrder.T (41608%num))) E41582 T41582.
 have H41589 := leaf choices phase te s (41589%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41606%num)) (@Eref VarOrder.T (41605%num))) E41589 T41589.
 have H41590 := leaf choices phase te s (41590%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41601%num)) (@Eref VarOrder.T (41600%num))) E41590 T41590.
 have H41595 := leaf choices phase te s (41595%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41597%num)) (@Eref VarOrder.T (41596%num))) E41595 T41595.
 have H41642 := leaf choices phase te s (41642%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41644%num)) (@Eref VarOrder.T (41643%num))) E41642 T41642.
 have H11516 := connect choices phase te s (11516%num) (11515%num) _ E11516 T11516 H11515.
 have H21058 := alias choices phase te s (21058%num) (11516%num) _ E21058 H11516.
 pose e41594 := choose s (41549%num) (Some (Store.acc (41642%num) s)) None.
 have H41594 := branch choices phase te s (41594%num) (41549%num) (41642%num) (21058%num) (Some (Store.acc (41642%num) s)) None (Store.acc (11515%num) s) E41594 H41642 H21058.
 pose e41593 := choose s (31548%num) (Some (Store.acc (41595%num) s)) e41594.
 have H41593 := branch choices phase te s (41593%num) (31548%num) (41595%num) (41594%num) (Some (Store.acc (41595%num) s)) e41594 (Store.acc (11515%num) s) E41593 H41595 H41594.
 pose e41592 := choose s (30706%num) e41593 None.
 have H41592 := branch choices phase te s (41592%num) (30706%num) (41593%num) (21058%num) e41593 None (Store.acc (11515%num) s) E41592 H41593 H21058.
 pose e41591 := choose s (30666%num) e41592 None.
 have H41591 := branch choices phase te s (41591%num) (30666%num) (41592%num) (21058%num) e41592 None (Store.acc (11515%num) s) E41591 H41592 H21058.
 pose e41583 := choose s (30588%num) e41591 None.
 have H41583 := branch choices phase te s (41583%num) (30588%num) (41591%num) (21058%num) e41591 None (Store.acc (11515%num) s) E41583 H41591 H21058.
 pose e41588 := choose s (29320%num) (Some (Store.acc (41590%num) s)) e41583.
 have H41588 := branch choices phase te s (41588%num) (29320%num) (41590%num) (41583%num) (Some (Store.acc (41590%num) s)) e41583 (Store.acc (11515%num) s) E41588 H41590 H41583.
 pose e41587 := choose s (28611%num) (Some (Store.acc (41589%num) s)) e41588.
 have H41587 := branch choices phase te s (41587%num) (28611%num) (41589%num) (41588%num) (Some (Store.acc (41589%num) s)) e41588 (Store.acc (11515%num) s) E41587 H41589 H41588.
 pose e41586 := choose s (28545%num) e41587 e41583.
 have H41586 := branch choices phase te s (41586%num) (28545%num) (41587%num) (41583%num) e41587 e41583 (Store.acc (11515%num) s) E41586 H41587 H41583.
 pose e41585 := choose s (28538%num) e41586 e41583.
 have H41585 := branch choices phase te s (41585%num) (28538%num) (41586%num) (41583%num) e41586 e41583 (Store.acc (11515%num) s) E41585 H41586 H41583.
 pose e41584 := choose s (28500%num) e41585 e41583.
 have H41584 := branch choices phase te s (41584%num) (28500%num) (41585%num) (41583%num) e41585 e41583 (Store.acc (11515%num) s) E41584 H41585 H41583.
 pose e41575 := choose s (28418%num) e41584 e41583.
 have H41575 := branch choices phase te s (41575%num) (28418%num) (41584%num) (41583%num) e41584 e41583 (Store.acc (11515%num) s) E41575 H41584 H41583.
 pose e41580 := choose s (27150%num) (Some (Store.acc (41582%num) s)) e41575.
 have H41580 := branch choices phase te s (41580%num) (27150%num) (41582%num) (41575%num) (Some (Store.acc (41582%num) s)) e41575 (Store.acc (11515%num) s) E41580 H41582 H41575.
 pose e41579 := choose s (26441%num) (Some (Store.acc (41581%num) s)) e41580.
 have H41579 := branch choices phase te s (41579%num) (26441%num) (41581%num) (41580%num) (Some (Store.acc (41581%num) s)) e41580 (Store.acc (11515%num) s) E41579 H41581 H41580.
 pose e41578 := choose s (26375%num) e41579 e41575.
 have H41578 := branch choices phase te s (41578%num) (26375%num) (41579%num) (41575%num) e41579 e41575 (Store.acc (11515%num) s) E41578 H41579 H41575.
 pose e41577 := choose s (26368%num) e41578 e41575.
 have H41577 := branch choices phase te s (41577%num) (26368%num) (41578%num) (41575%num) e41578 e41575 (Store.acc (11515%num) s) E41577 H41578 H41575.
 pose e41576 := choose s (26329%num) e41577 e41575.
 have H41576 := branch choices phase te s (41576%num) (26329%num) (41577%num) (41575%num) e41577 e41575 (Store.acc (11515%num) s) E41576 H41577 H41575.
 pose e41568 := choose s (26247%num) e41576 e41575.
 have H41568 := branch choices phase te s (41568%num) (26247%num) (41576%num) (41575%num) e41576 e41575 (Store.acc (11515%num) s) E41568 H41576 H41575.
 pose e41572 := choose s (24945%num) (Some (Store.acc (41574%num) s)) e41568.
 have H41572 := branch choices phase te s (41572%num) (24945%num) (41574%num) (41568%num) (Some (Store.acc (41574%num) s)) e41568 (Store.acc (11515%num) s) E41572 H41574 H41568.
 pose e41571 := choose s (24236%num) (Some (Store.acc (41573%num) s)) e41572.
 have H41571 := branch choices phase te s (41571%num) (24236%num) (41573%num) (41572%num) (Some (Store.acc (41573%num) s)) e41572 (Store.acc (11515%num) s) E41571 H41573 H41572.
 pose e41570 := choose s (24168%num) e41571 e41568.
 have H41570 := branch choices phase te s (41570%num) (24168%num) (41571%num) (41568%num) e41571 e41568 (Store.acc (11515%num) s) E41570 H41571 H41568.
 pose e41569 := choose s (24129%num) e41570 e41568.
 have H41569 := branch choices phase te s (41569%num) (24129%num) (41570%num) (41568%num) e41570 e41568 (Store.acc (11515%num) s) E41569 H41570 H41568.
 pose e41560 := choose s (24051%num) e41569 e41568.
 have H41560 := branch choices phase te s (41560%num) (24051%num) (41569%num) (41568%num) e41569 e41568 (Store.acc (11515%num) s) E41560 H41569 H41568.
 pose e41565 := choose s (22783%num) (Some (Store.acc (41567%num) s)) e41560.
 have H41565 := branch choices phase te s (41565%num) (22783%num) (41567%num) (41560%num) (Some (Store.acc (41567%num) s)) e41560 (Store.acc (11515%num) s) E41565 H41567 H41560.
 pose e41564 := choose s (22074%num) (Some (Store.acc (41566%num) s)) e41565.
 have H41564 := branch choices phase te s (41564%num) (22074%num) (41566%num) (41565%num) (Some (Store.acc (41566%num) s)) e41565 (Store.acc (11515%num) s) E41564 H41566 H41565.
 pose e41563 := choose s (22008%num) e41564 e41560.
 have H41563 := branch choices phase te s (41563%num) (22008%num) (41564%num) (41560%num) e41564 e41560 (Store.acc (11515%num) s) E41563 H41564 H41560.
 pose e41562 := choose s (22003%num) e41563 e41560.
 have H41562 := branch choices phase te s (41562%num) (22003%num) (41563%num) (41560%num) e41563 e41560 (Store.acc (11515%num) s) E41562 H41563 H41560.
 pose e41561 := choose s (21965%num) e41562 e41560.
 have H41561 := branch choices phase te s (41561%num) (21965%num) (41562%num) (41560%num) e41562 e41560 (Store.acc (11515%num) s) E41561 H41562 H41560.
 pose e41552 := choose s (21887%num) e41561 e41560.
 have H41552 := branch choices phase te s (41552%num) (21887%num) (41561%num) (41560%num) e41561 e41560 (Store.acc (11515%num) s) E41552 H41561 H41560.
 pose e41557 := choose s (20451%num) (Some (Store.acc (41559%num) s)) e41552.
 have H41557 := branch choices phase te s (41557%num) (20451%num) (41559%num) (41552%num) (Some (Store.acc (41559%num) s)) e41552 (Store.acc (11515%num) s) E41557 H41559 H41552.
 pose e41556 := choose s (19742%num) (Some (Store.acc (41558%num) s)) e41557.
 have H41556 := branch choices phase te s (41556%num) (19742%num) (41558%num) (41557%num) (Some (Store.acc (41558%num) s)) e41557 (Store.acc (11515%num) s) E41556 H41558 H41557.
 pose e41555 := choose s (19676%num) e41556 e41552.
 have H41555 := branch choices phase te s (41555%num) (19676%num) (41556%num) (41552%num) e41556 e41552 (Store.acc (11515%num) s) E41555 H41556 H41552.
 pose e41554 := choose s (19670%num) e41555 e41552.
 have H41554 := branch choices phase te s (41554%num) (19670%num) (41555%num) (41552%num) e41555 e41552 (Store.acc (11515%num) s) E41554 H41555 H41552.
 pose e41553 := choose s (19631%num) e41554 e41552.
 have H41553 := branch choices phase te s (41553%num) (19631%num) (41554%num) (41552%num) e41554 e41552 (Store.acc (11515%num) s) E41553 H41554 H41552.
 pose e41551 := choose s (19553%num) e41553 e41552.
 have H41551 := branch choices phase te s (41551%num) (19553%num) (41553%num) (41552%num) e41553 e41552 (Store.acc (11515%num) s) E41551 H41553 H41552.
 pose e41550 := choose s (11610%num) e41551 None.
 have H41550 := branch choices phase te s (41550%num) (11610%num) (41551%num) (21058%num) e41551 None (Store.acc (11515%num) s) E41550 H41551 H21058.
 change (wire te s (41550%num) (resolve (sie_write s) (Store.acc (11515%num) s))) in H41550.
 have H13761 := alias choices phase te s (13761%num) (41550%num) _ E13761 H41550.
 have H12580 := connect choices phase te s (12580%num) (13761%num) _ E12580 T12580 H13761.
 have H10496 := connect choices phase te s (10496%num) (12580%num) _ E10496 T10496 H12580.
 have H13480 : wire te s (13480%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13480%num) _ E13480 Logic.eq_refl.
 have H13479 := alias choices phase te s (13479%num) (13480%num) _ E13479 H13480.
 have H12065 := alias choices phase te s (12065%num) (13479%num) _ E12065 H13479.
 have H10385 := connect choices phase te s (10385%num) (9895%num) _ E10385 T10385 H9895.
 have H12064 := select choices phase te s (12064%num) (10430%num) (10385%num) (12580%num) _ _ E12064 H10385 H12580.
 have H79134 := leaf choices phase te s (79146%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79149%num)) (@Eref VarOrder.T (79148%num))) E79134 T79134.
 have H79161 := leaf choices phase te s (79173%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79176%num)) (@Eref VarOrder.T (79175%num))) E79161 T79161.
 have H79133 := select choices phase te s (79145%num) (79174%num) (79173%num) (76585%num) _ _ E79133 H79161 H76573.
 have H76675 := select choices phase te s (76687%num) (79147%num) (79146%num) (79145%num) _ _ E76675 H79134 H79133.
 split;first exact (Logic.eq_trans (proj2 H9895) (Logic.eq_sym D)).
 split;first exact (proj2 H10496).
 split;first exact (Logic.eq_trans (proj2 H21058) (Logic.eq_sym R)).
 split;first exact H12065. split.
 - destruct H12064 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 unfold sie_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76675.
Qed.
Lemma sip_output choices phase te s :
 equations choices phase te s sip_slice -> widths te sip_widths ->
 TE.vtyp 76587%num te=Fuint 64 -> TE.vtyp 76588%num te=Fuint 64 ->
 TE.vtyp 11499%num te=Fuint 64 ->
 Store.acc 76587%num s=norm (Store.acc 76587%num s) ->
 Store.acc 76588%num s=norm (Store.acc 76588%num s) ->
 Store.acc 11499%num s=norm (Store.acc 11499%num s) ->
 active s 10430%num=false ->
 Store.acc 9887%num s=Store.acc 76588%num s /\
 Store.acc 10493%num s=norm (resolve (sip_write s) (Store.acc 11499%num s)) /\
 Store.acc 21032%num s=Store.acc 11499%num s /\
 wire te s 12049%num (zeros 64) /\
 wire te s 12048%num (resolve (sip_write s) (Store.acc 11499%num s)) /\
 wire te s 76685%num (resolve (sip_port s) (Store.acc 76587%num s)) /\ TE.vtyp 76686%num te=Fuint 12 /\ Store.acc 76686%num s=zeros 12.
Proof.
 move=> E T Tv Td Tr V D R NoSync.
 have H76575:wire te s 76587%num (Store.acc 76587%num s):=conj Tv V.
 have H76576:wire te s 76588%num (Store.acc 76588%num s):=conj Td D.
 have H11499:wire te s 11499%num (Store.acc 11499%num s):=conj Tr R.
 destruct T as [T9887 T].
 destruct T as [T9502 T].
 destruct T as [T8136 T].
 destruct T as [T8835 T].
 destruct T as [T76329 T].
 destruct T as [T10493 T].
 destruct T as [T12570 T].
 destruct T as [T41243 T].
 destruct T as [T41244 T].
 destruct T as [T41251 T].
 destruct T as [T41252 T].
 destruct T as [T41258 T].
 destruct T as [T41259 T].
 destruct T as [T41266 T].
 destruct T as [T41267 T].
 destruct T as [T41274 T].
 destruct T as [T41275 T].
 destruct T as [T41280 T].
 destruct T as [T41327 T].
 destruct T as [T11500 T].
 destruct T as [T10377 T].
 destruct T as [T78904 T].
 destruct T as [T78912 T].
 destruct E as [E76900 E].
 destruct E as [E76329 E].
 destruct E as [E8835 E].
 destruct E as [E8135 E].
 destruct E as [E8136 E].
 destruct E as [E9501 E].
 destruct E as [E9502 E].
 destruct E as [E9887 E].
 destruct E as [E41243 E].
 destruct E as [E41244 E].
 destruct E as [E41251 E].
 destruct E as [E41252 E].
 destruct E as [E41258 E].
 destruct E as [E41259 E].
 destruct E as [E41266 E].
 destruct E as [E41267 E].
 destruct E as [E41274 E].
 destruct E as [E41275 E].
 destruct E as [E41280 E].
 destruct E as [E41327 E].
 destruct E as [E11500 E].
 destruct E as [E21032 E].
 destruct E as [E41279 E].
 destruct E as [E41278 E].
 destruct E as [E41277 E].
 destruct E as [E41276 E].
 destruct E as [E41268 E].
 destruct E as [E41273 E].
 destruct E as [E41272 E].
 destruct E as [E41271 E].
 destruct E as [E41270 E].
 destruct E as [E41269 E].
 destruct E as [E41260 E].
 destruct E as [E41265 E].
 destruct E as [E41264 E].
 destruct E as [E41263 E].
 destruct E as [E41262 E].
 destruct E as [E41261 E].
 destruct E as [E41253 E].
 destruct E as [E41257 E].
 destruct E as [E41256 E].
 destruct E as [E41255 E].
 destruct E as [E41254 E].
 destruct E as [E41245 E].
 destruct E as [E41250 E].
 destruct E as [E41249 E].
 destruct E as [E41248 E].
 destruct E as [E41247 E].
 destruct E as [E41246 E].
 destruct E as [E41237 E].
 destruct E as [E41242 E].
 destruct E as [E41241 E].
 destruct E as [E41240 E].
 destruct E as [E41239 E].
 destruct E as [E41238 E].
 destruct E as [E41236 E].
 destruct E as [E41235 E].
 destruct E as [E13753 E].
 destruct E as [E12570 E].
 destruct E as [E10493 E].
 destruct E as [E9978 E].
 destruct E as [E13464 E].
 destruct E as [E13463 E].
 destruct E as [E12049 E].
 destruct E as [E10377 E].
 destruct E as [E12048 E].
 destruct E as [E78904 E].
 destruct E as [E78912 E].
 destruct E as [E78903 E].
 destruct E as [E76673 E].
 destruct E as [E10006 E].
 destruct E as [E79568 E].
 destruct E as [E79567 E].
 destruct E as [E79566 E].
 destruct E as [E79565 E].
 destruct E as [E79564 E].
 destruct E as [E79572 E].
 destruct E as [E79571 E].
 destruct E as [E79570 E].
 destruct E as [E79569 E].
 destruct E as [E79563 E].
 destruct E as [E79562 E].
 destruct E as [E79578 E].
 destruct E as [E79577 E].
 destruct E as [E79576 E].
 destruct E as [E79575 E].
 destruct E as [E79574 E].
 destruct E as [E79582 E].
 destruct E as [E79581 E].
 destruct E as [E79580 E].
 destruct E as [E79579 E].
 destruct E as [E79573 E].
 destruct E as [E79561 E].
 destruct E as [E76674 E].
 have H76900 := alias choices phase te s (76912%num) (76588%num) _ E76900 H76576.
 have H76329 := connect choices phase te s (76341%num) (76912%num) _ E76329 T76329 H76900.
 have H8835 := connect choices phase te s (8835%num) (76341%num) _ E8835 T8835 H76329.
 have H8135 := alias choices phase te s (8135%num) (8835%num) _ E8135 H8835.
 have H8136 := connect choices phase te s (8136%num) (8135%num) _ E8136 T8136 H8135.
 have H9501 := alias choices phase te s (9501%num) (8136%num) _ E9501 H8136.
 have H9502 := connect choices phase te s (9502%num) (9501%num) _ E9502 T9502 H9501.
 have H9887 := connect choices phase te s (9887%num) (9502%num) _ E9887 T9887 H9502.
 have H41243 := leaf choices phase te s (41243%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41323%num)) (@Eref VarOrder.T (41322%num))) E41243 T41243.
 have H41244 := leaf choices phase te s (41244%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41318%num)) (@Eref VarOrder.T (41317%num))) E41244 T41244.
 have H41251 := leaf choices phase te s (41251%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41315%num)) (@Eref VarOrder.T (41314%num))) E41251 T41251.
 have H41252 := leaf choices phase te s (41252%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41310%num)) (@Eref VarOrder.T (41309%num))) E41252 T41252.
 have H41258 := leaf choices phase te s (41258%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41307%num)) (@Eref VarOrder.T (41306%num))) E41258 T41258.
 have H41259 := leaf choices phase te s (41259%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41302%num)) (@Eref VarOrder.T (41301%num))) E41259 T41259.
 have H41266 := leaf choices phase te s (41266%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41299%num)) (@Eref VarOrder.T (41298%num))) E41266 T41266.
 have H41267 := leaf choices phase te s (41267%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41294%num)) (@Eref VarOrder.T (41293%num))) E41267 T41267.
 have H41274 := leaf choices phase te s (41274%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41291%num)) (@Eref VarOrder.T (41290%num))) E41274 T41274.
 have H41275 := leaf choices phase te s (41275%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41286%num)) (@Eref VarOrder.T (41285%num))) E41275 T41275.
 have H41280 := leaf choices phase te s (41280%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41282%num)) (@Eref VarOrder.T (41281%num))) E41280 T41280.
 have H41327 := leaf choices phase te s (41327%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41329%num)) (@Eref VarOrder.T (41328%num))) E41327 T41327.
 have H11500 := connect choices phase te s (11500%num) (11499%num) _ E11500 T11500 H11499.
 have H21032 := alias choices phase te s (21032%num) (11500%num) _ E21032 H11500.
 pose e41279 := choose s (41234%num) (Some (Store.acc (41327%num) s)) None.
 have H41279 := branch choices phase te s (41279%num) (41234%num) (41327%num) (21032%num) (Some (Store.acc (41327%num) s)) None (Store.acc (11499%num) s) E41279 H41327 H21032.
 pose e41278 := choose s (30976%num) (Some (Store.acc (41280%num) s)) e41279.
 have H41278 := branch choices phase te s (41278%num) (30976%num) (41280%num) (41279%num) (Some (Store.acc (41280%num) s)) e41279 (Store.acc (11499%num) s) E41278 H41280 H41279.
 pose e41277 := choose s (30706%num) e41278 None.
 have H41277 := branch choices phase te s (41277%num) (30706%num) (41278%num) (21032%num) e41278 None (Store.acc (11499%num) s) E41277 H41278 H21032.
 pose e41276 := choose s (30666%num) e41277 None.
 have H41276 := branch choices phase te s (41276%num) (30666%num) (41277%num) (21032%num) e41277 None (Store.acc (11499%num) s) E41276 H41277 H21032.
 pose e41268 := choose s (30588%num) e41276 None.
 have H41268 := branch choices phase te s (41268%num) (30588%num) (41276%num) (21032%num) e41276 None (Store.acc (11499%num) s) E41268 H41276 H21032.
 pose e41273 := choose s (29296%num) (Some (Store.acc (41275%num) s)) e41268.
 have H41273 := branch choices phase te s (41273%num) (29296%num) (41275%num) (41268%num) (Some (Store.acc (41275%num) s)) e41268 (Store.acc (11499%num) s) E41273 H41275 H41268.
 pose e41272 := choose s (28567%num) (Some (Store.acc (41274%num) s)) e41273.
 have H41272 := branch choices phase te s (41272%num) (28567%num) (41274%num) (41273%num) (Some (Store.acc (41274%num) s)) e41273 (Store.acc (11499%num) s) E41272 H41274 H41273.
 pose e41271 := choose s (28545%num) e41272 e41268.
 have H41271 := branch choices phase te s (41271%num) (28545%num) (41272%num) (41268%num) e41272 e41268 (Store.acc (11499%num) s) E41271 H41272 H41268.
 pose e41270 := choose s (28538%num) e41271 e41268.
 have H41270 := branch choices phase te s (41270%num) (28538%num) (41271%num) (41268%num) e41271 e41268 (Store.acc (11499%num) s) E41270 H41271 H41268.
 pose e41269 := choose s (28500%num) e41270 e41268.
 have H41269 := branch choices phase te s (41269%num) (28500%num) (41270%num) (41268%num) e41270 e41268 (Store.acc (11499%num) s) E41269 H41270 H41268.
 pose e41260 := choose s (28418%num) e41269 e41268.
 have H41260 := branch choices phase te s (41260%num) (28418%num) (41269%num) (41268%num) e41269 e41268 (Store.acc (11499%num) s) E41260 H41269 H41268.
 pose e41265 := choose s (27126%num) (Some (Store.acc (41267%num) s)) e41260.
 have H41265 := branch choices phase te s (41265%num) (27126%num) (41267%num) (41260%num) (Some (Store.acc (41267%num) s)) e41260 (Store.acc (11499%num) s) E41265 H41267 H41260.
 pose e41264 := choose s (26397%num) (Some (Store.acc (41266%num) s)) e41265.
 have H41264 := branch choices phase te s (41264%num) (26397%num) (41266%num) (41265%num) (Some (Store.acc (41266%num) s)) e41265 (Store.acc (11499%num) s) E41264 H41266 H41265.
 pose e41263 := choose s (26375%num) e41264 e41260.
 have H41263 := branch choices phase te s (41263%num) (26375%num) (41264%num) (41260%num) e41264 e41260 (Store.acc (11499%num) s) E41263 H41264 H41260.
 pose e41262 := choose s (26368%num) e41263 e41260.
 have H41262 := branch choices phase te s (41262%num) (26368%num) (41263%num) (41260%num) e41263 e41260 (Store.acc (11499%num) s) E41262 H41263 H41260.
 pose e41261 := choose s (26329%num) e41262 e41260.
 have H41261 := branch choices phase te s (41261%num) (26329%num) (41262%num) (41260%num) e41262 e41260 (Store.acc (11499%num) s) E41261 H41262 H41260.
 pose e41253 := choose s (26247%num) e41261 e41260.
 have H41253 := branch choices phase te s (41253%num) (26247%num) (41261%num) (41260%num) e41261 e41260 (Store.acc (11499%num) s) E41253 H41261 H41260.
 pose e41257 := choose s (24921%num) (Some (Store.acc (41259%num) s)) e41253.
 have H41257 := branch choices phase te s (41257%num) (24921%num) (41259%num) (41253%num) (Some (Store.acc (41259%num) s)) e41253 (Store.acc (11499%num) s) E41257 H41259 H41253.
 pose e41256 := choose s (24192%num) (Some (Store.acc (41258%num) s)) e41257.
 have H41256 := branch choices phase te s (41256%num) (24192%num) (41258%num) (41257%num) (Some (Store.acc (41258%num) s)) e41257 (Store.acc (11499%num) s) E41256 H41258 H41257.
 pose e41255 := choose s (24168%num) e41256 e41253.
 have H41255 := branch choices phase te s (41255%num) (24168%num) (41256%num) (41253%num) e41256 e41253 (Store.acc (11499%num) s) E41255 H41256 H41253.
 pose e41254 := choose s (24129%num) e41255 e41253.
 have H41254 := branch choices phase te s (41254%num) (24129%num) (41255%num) (41253%num) e41255 e41253 (Store.acc (11499%num) s) E41254 H41255 H41253.
 pose e41245 := choose s (24051%num) e41254 e41253.
 have H41245 := branch choices phase te s (41245%num) (24051%num) (41254%num) (41253%num) e41254 e41253 (Store.acc (11499%num) s) E41245 H41254 H41253.
 pose e41250 := choose s (22759%num) (Some (Store.acc (41252%num) s)) e41245.
 have H41250 := branch choices phase te s (41250%num) (22759%num) (41252%num) (41245%num) (Some (Store.acc (41252%num) s)) e41245 (Store.acc (11499%num) s) E41250 H41252 H41245.
 pose e41249 := choose s (22030%num) (Some (Store.acc (41251%num) s)) e41250.
 have H41249 := branch choices phase te s (41249%num) (22030%num) (41251%num) (41250%num) (Some (Store.acc (41251%num) s)) e41250 (Store.acc (11499%num) s) E41249 H41251 H41250.
 pose e41248 := choose s (22008%num) e41249 e41245.
 have H41248 := branch choices phase te s (41248%num) (22008%num) (41249%num) (41245%num) e41249 e41245 (Store.acc (11499%num) s) E41248 H41249 H41245.
 pose e41247 := choose s (22003%num) e41248 e41245.
 have H41247 := branch choices phase te s (41247%num) (22003%num) (41248%num) (41245%num) e41248 e41245 (Store.acc (11499%num) s) E41247 H41248 H41245.
 pose e41246 := choose s (21965%num) e41247 e41245.
 have H41246 := branch choices phase te s (41246%num) (21965%num) (41247%num) (41245%num) e41247 e41245 (Store.acc (11499%num) s) E41246 H41247 H41245.
 pose e41237 := choose s (21887%num) e41246 e41245.
 have H41237 := branch choices phase te s (41237%num) (21887%num) (41246%num) (41245%num) e41246 e41245 (Store.acc (11499%num) s) E41237 H41246 H41245.
 pose e41242 := choose s (20427%num) (Some (Store.acc (41244%num) s)) e41237.
 have H41242 := branch choices phase te s (41242%num) (20427%num) (41244%num) (41237%num) (Some (Store.acc (41244%num) s)) e41237 (Store.acc (11499%num) s) E41242 H41244 H41237.
 pose e41241 := choose s (19698%num) (Some (Store.acc (41243%num) s)) e41242.
 have H41241 := branch choices phase te s (41241%num) (19698%num) (41243%num) (41242%num) (Some (Store.acc (41243%num) s)) e41242 (Store.acc (11499%num) s) E41241 H41243 H41242.
 pose e41240 := choose s (19676%num) e41241 e41237.
 have H41240 := branch choices phase te s (41240%num) (19676%num) (41241%num) (41237%num) e41241 e41237 (Store.acc (11499%num) s) E41240 H41241 H41237.
 pose e41239 := choose s (19670%num) e41240 e41237.
 have H41239 := branch choices phase te s (41239%num) (19670%num) (41240%num) (41237%num) e41240 e41237 (Store.acc (11499%num) s) E41239 H41240 H41237.
 pose e41238 := choose s (19631%num) e41239 e41237.
 have H41238 := branch choices phase te s (41238%num) (19631%num) (41239%num) (41237%num) e41239 e41237 (Store.acc (11499%num) s) E41238 H41239 H41237.
 pose e41236 := choose s (19553%num) e41238 e41237.
 have H41236 := branch choices phase te s (41236%num) (19553%num) (41238%num) (41237%num) e41238 e41237 (Store.acc (11499%num) s) E41236 H41238 H41237.
 pose e41235 := choose s (11610%num) e41236 None.
 have H41235 := branch choices phase te s (41235%num) (11610%num) (41236%num) (21032%num) e41236 None (Store.acc (11499%num) s) E41235 H41236 H21032.
 change (wire te s (41235%num) (resolve (sip_write s) (Store.acc (11499%num) s))) in H41235.
 have H13753 := alias choices phase te s (13753%num) (41235%num) _ E13753 H41235.
 have H12570 := connect choices phase te s (12570%num) (13753%num) _ E12570 T12570 H13753.
 have H10493 := connect choices phase te s (10493%num) (12570%num) _ E10493 T10493 H12570.
 have H13464 : wire te s (13464%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13464%num) _ E13464 Logic.eq_refl.
 have H13463 := alias choices phase te s (13463%num) (13464%num) _ E13463 H13464.
 have H12049 := alias choices phase te s (12049%num) (13463%num) _ E12049 H13463.
 have H10377 := connect choices phase te s (10377%num) (9887%num) _ E10377 T10377 H9887.
 have H12048 := select choices phase te s (12048%num) (10430%num) (10377%num) (12570%num) _ _ E12048 H10377 H12570.
 have H78904 := leaf choices phase te s (78916%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78919%num)) (@Eref VarOrder.T (78918%num))) E78904 T78904.
 have H78912 := leaf choices phase te s (78924%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78927%num)) (@Eref VarOrder.T (78926%num))) E78912 T78912.
 have H78903 := select choices phase te s (78915%num) (78925%num) (78924%num) (76587%num) _ _ E78903 H78912 H76575.
 have H76673 := select choices phase te s (76685%num) (78917%num) (78916%num) (78915%num) _ _ E76673 H78904 H78903.
 have [CT79568 CV79568] := CSRZero.CSRZero.node choices phase [::] te s (79580%num) _ E79568 Logic.eq_refl.
 change (TE.vtyp (79580%num) te = Fuint 1) in CT79568.
 change ((Store.acc (79580%num) s) = [::false]) in CV79568.
 have [CT79567 CV79567] := CSRZero.CSRZero.node choices phase [::] te s (79579%num) _ E79567 Logic.eq_refl.
 change (TE.vtyp (79579%num) te = Fuint 1) in CT79567.
 change ((Store.acc (79579%num) s) = [::false]) in CV79567.
 have [CT79566 CV79566] := CSRZero.CSRZero.node choices phase [::] te s (79578%num) _ E79566 Logic.eq_refl.
 rewrite value_binary in CV79566. cbn [LoFirrtl.type_of_fexpr] in CT79566,CV79566.
 rewrite CT79568 CT79567 in CT79566,CV79566.
 rewrite !value_ref CV79568 CV79567 in CV79566.
 change (TE.vtyp (79578%num) te = Fuint 2) in CT79566.
 change ((Store.acc (79578%num) s) = [::false;false]) in CV79566.
 have [CT79565 CV79565] := CSRZero.CSRZero.node choices phase [::] te s (79577%num) _ E79565 Logic.eq_refl.
 change (TE.vtyp (79577%num) te = Fuint 1) in CT79565.
 change ((Store.acc (79577%num) s) = [::false]) in CV79565.
 have [CT79564 CV79564] := CSRZero.CSRZero.node choices phase [::] te s (79576%num) _ E79564 Logic.eq_refl.
 rewrite value_binary in CV79564. cbn [LoFirrtl.type_of_fexpr] in CT79564,CV79564.
 rewrite CT79566 CT79565 in CT79564,CV79564.
 rewrite !value_ref CV79566 CV79565 in CV79564.
 change (TE.vtyp (79576%num) te = Fuint 3) in CT79564.
 change ((Store.acc (79576%num) s) = [::false;false;false]) in CV79564.
 have [CT79572 CV79572] := CSRZero.CSRZero.node choices phase [::] te s (79584%num) _ E79572 Logic.eq_refl.
 change (TE.vtyp (79584%num) te = Fuint 1) in CT79572.
 change ((Store.acc (79584%num) s) = [::false]) in CV79572.
 have [CT79571 CV79571] := CSRZero.CSRZero.node choices phase [::] te s (79583%num) _ E79571 Logic.eq_refl.
 change (TE.vtyp (79583%num) te = Fuint 1) in CT79571.
 change ((Store.acc (79583%num) s) = [::false]) in CV79571.
 have [CT79570 CV79570] := CSRZero.CSRZero.node choices phase [::] te s (79582%num) _ E79570 Logic.eq_refl.
 rewrite value_binary in CV79570. cbn [LoFirrtl.type_of_fexpr] in CT79570,CV79570.
 rewrite CT79572 CT79571 in CT79570,CV79570.
 rewrite !value_ref CV79572 CV79571 in CV79570.
 change (TE.vtyp (79582%num) te = Fuint 2) in CT79570.
 change ((Store.acc (79582%num) s) = [::false;false]) in CV79570.
 have [CT79569 CV79569] := CSRZero.CSRZero.node choices phase [::] te s (79581%num) _ E79569 Logic.eq_refl.
 change (TE.vtyp (79581%num) te = Fuint 1) in CT79569.
 change ((Store.acc (79581%num) s) = [::false]) in CV79569.
 have [CT79563 CV79563] := CSRZero.CSRZero.node choices phase [::] te s (79575%num) _ E79563 Logic.eq_refl.
 rewrite value_binary in CV79563. cbn [LoFirrtl.type_of_fexpr] in CT79563,CV79563.
 rewrite CT79570 CT79569 in CT79563,CV79563.
 rewrite !value_ref CV79570 CV79569 in CV79563.
 change (TE.vtyp (79575%num) te = Fuint 3) in CT79563.
 change ((Store.acc (79575%num) s) = [::false;false;false]) in CV79563.
 have [CT79562 CV79562] := CSRZero.CSRZero.node choices phase [::] te s (79574%num) _ E79562 Logic.eq_refl.
 rewrite value_binary in CV79562. cbn [LoFirrtl.type_of_fexpr] in CT79562,CV79562.
 rewrite CT79564 CT79563 in CT79562,CV79562.
 rewrite !value_ref CV79564 CV79563 in CV79562.
 change (TE.vtyp (79574%num) te = Fuint 6) in CT79562.
 change ((Store.acc (79574%num) s) = [::false;false;false;false;false;false]) in CV79562.
 have [CT79578 CV79578] := CSRZero.CSRZero.node choices phase [::] te s (79590%num) _ E79578 Logic.eq_refl.
 change (TE.vtyp (79590%num) te = Fuint 1) in CT79578.
 change ((Store.acc (79590%num) s) = [::false]) in CV79578.
 have [CT79577 CV79577] := CSRZero.CSRZero.node choices phase [::] te s (79589%num) _ E79577 Logic.eq_refl.
 change (TE.vtyp (79589%num) te = Fuint 1) in CT79577.
 change ((Store.acc (79589%num) s) = [::false]) in CV79577.
 have [CT79576 CV79576] := CSRZero.CSRZero.node choices phase [::] te s (79588%num) _ E79576 Logic.eq_refl.
 rewrite value_binary in CV79576. cbn [LoFirrtl.type_of_fexpr] in CT79576,CV79576.
 rewrite CT79578 CT79577 in CT79576,CV79576.
 rewrite !value_ref CV79578 CV79577 in CV79576.
 change (TE.vtyp (79588%num) te = Fuint 2) in CT79576.
 change ((Store.acc (79588%num) s) = [::false;false]) in CV79576.
 have [CT79575 CV79575] := CSRZero.CSRZero.node choices phase [::] te s (79587%num) _ E79575 Logic.eq_refl.
 change (TE.vtyp (79587%num) te = Fuint 1) in CT79575.
 change ((Store.acc (79587%num) s) = [::false]) in CV79575.
 have [CT79574 CV79574] := CSRZero.CSRZero.node choices phase [::] te s (79586%num) _ E79574 Logic.eq_refl.
 rewrite value_binary in CV79574. cbn [LoFirrtl.type_of_fexpr] in CT79574,CV79574.
 rewrite CT79576 CT79575 in CT79574,CV79574.
 rewrite !value_ref CV79576 CV79575 in CV79574.
 change (TE.vtyp (79586%num) te = Fuint 3) in CT79574.
 change ((Store.acc (79586%num) s) = [::false;false;false]) in CV79574.
 have [CT79582 CV79582] := CSRZero.CSRZero.node choices phase [::] te s (79594%num) _ E79582 Logic.eq_refl.
 change (TE.vtyp (79594%num) te = Fuint 1) in CT79582.
 change ((Store.acc (79594%num) s) = [::false]) in CV79582.
 have [CT79581 CV79581] := CSRZero.CSRZero.node choices phase [::] te s (79593%num) _ E79581 Logic.eq_refl.
 change (TE.vtyp (79593%num) te = Fuint 1) in CT79581.
 change ((Store.acc (79593%num) s) = [::false]) in CV79581.
 have [CT79580 CV79580] := CSRZero.CSRZero.node choices phase [::] te s (79592%num) _ E79580 Logic.eq_refl.
 rewrite value_binary in CV79580. cbn [LoFirrtl.type_of_fexpr] in CT79580,CV79580.
 rewrite CT79582 CT79581 in CT79580,CV79580.
 rewrite !value_ref CV79582 CV79581 in CV79580.
 change (TE.vtyp (79592%num) te = Fuint 2) in CT79580.
 change ((Store.acc (79592%num) s) = [::false;false]) in CV79580.
 have [CT79579 CV79579] := CSRZero.CSRZero.node choices phase [::] te s (79591%num) _ E79579 Logic.eq_refl.
 change (TE.vtyp (79591%num) te = Fuint 1) in CT79579.
 change ((Store.acc (79591%num) s) = [::false]) in CV79579.
 have [CT79573 CV79573] := CSRZero.CSRZero.node choices phase [::] te s (79585%num) _ E79573 Logic.eq_refl.
 rewrite value_binary in CV79573. cbn [LoFirrtl.type_of_fexpr] in CT79573,CV79573.
 rewrite CT79580 CT79579 in CT79573,CV79573.
 rewrite !value_ref CV79580 CV79579 in CV79573.
 change (TE.vtyp (79585%num) te = Fuint 3) in CT79573.
 change ((Store.acc (79585%num) s) = [::false;false;false]) in CV79573.
 have [CT79561 CV79561] := CSRZero.CSRZero.node choices phase [::] te s (79573%num) _ E79561 Logic.eq_refl.
 rewrite value_binary in CV79561. cbn [LoFirrtl.type_of_fexpr] in CT79561,CV79561.
 rewrite CT79574 CT79573 in CT79561,CV79561.
 rewrite !value_ref CV79574 CV79573 in CV79561.
 change (TE.vtyp (79573%num) te = Fuint 6) in CT79561.
 change ((Store.acc (79573%num) s) = [::false;false;false;false;false;false]) in CV79561.
 have [CT76674 CV76674] := CSRZero.CSRZero.node choices phase [::] te s (76686%num) _ E76674 Logic.eq_refl.
 rewrite value_binary in CV76674. cbn [LoFirrtl.type_of_fexpr] in CT76674,CV76674.
 rewrite CT79562 CT79561 in CT76674,CV76674.
 rewrite !value_ref CV79562 CV79561 in CV76674.
 change (TE.vtyp (76686%num) te = Fuint 12) in CT76674.
 change ((Store.acc (76686%num) s) = [::false;false;false;false;false;false;false;false;false;false;false;false]) in CV76674.
 split;first exact (Logic.eq_trans (proj2 H9887) (Logic.eq_sym D)).
 split;first exact (proj2 H10493).
 split;first exact (Logic.eq_trans (proj2 H21032) (Logic.eq_sym R)).
 split;first exact H12049. split.
 - destruct H12048 as [Ty Value]. split;first exact Ty.
   by rewrite Value /choose NoSync.
 split;last exact (conj CT76674 CV76674).
 unfold sip_port. rewrite !CSRPortTrapLogic.CSRPortTrapLogic.distribute. exact H76673.
Qed.
End RFJointIRQPaths.
Module RFJointIRQLedger.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortIRQBindings CSRPortIRQPorts.CSRPortIRQPorts CSRPortIRQTrace.CSRPortIRQTrace
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.

Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU
 CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions.
Definition dut (b:bool) := if b then 76587%num else 76585%num.
Definition delay (b:bool) := if b then 76588%num else 76586%num.
Definition physical (b:bool) := if b then 11499%num else 11515%num.
Definition left_wire (b:bool) := if b then 9887%num else 9895%num.
Definition right_wire (b:bool) := if b then 10493%num else 10496%num.
Definition issued (b:bool) := if b then sip_issue else sie_issue.
Definition reported (b:bool) := if b then sip_reference else sie_reference.
Section Replay.
Variable b:bool.
Definition run_op (act:bits -> command -> bits) op prior :=
 norm (resolve (option_map (act prior) op) prior).
Definition execute x prior :=
 if reset x then zeros 64 else run_op candidate (issued b x) prior.
Definition report x prior := run_op reference (reported b x) prior.
Definition retire x prior :=
 if active x 10444%num then zeros 64 else report x prior.
Fixpoint core (xs:seq Store.t):bits:=
 if xs is x::tail then execute x (core tail) else zeros 64.
Fixpoint spec (xs:seq Store.t):bits:=
 if xs is x::tail then retire x (spec tail) else zeros 64.
Definition visible (xs:seq Store.t) :=
 if xs is x::tail then report x (spec tail) else zeros 64.
Lemma core_size xs: size (core xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 cbn [core]. unfold execute. case:(reset x);first reflexivity.
 by rewrite /run_op /norm fit_uint_low size_low.
Qed.
Lemma spec_size xs: size (spec xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 cbn [spec]. unfold retire. case:(active x 10444%num);first reflexivity.
 by rewrite /report /run_op /norm fit_uint_low size_low.
Qed.
Lemma visible_size xs:size (visible xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 by rewrite /visible /report /run_op /norm fit_uint_low size_low.
Qed.
Lemma canon word:size word=64 -> word=norm word.
Proof. by move=> W;rewrite /norm fit_at_width. Qed.
Definition held (xs:seq Store.t) (a:C.module_state):=
 Store.acc (dut b) (C.next_registers a)=core xs /\
 Store.acc (delay b) (C.next_registers a)=core (behead xs) /\
 Store.acc (physical b) (C.next_registers a)=spec xs.
Definition ports (xs:seq Store.t) (s:Store.t):=
 Store.acc (left_wire b) s=core (behead (behead xs)) /\
 Store.acc (right_wire b) s=visible xs.
End Replay.
Lemma input_view {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortIRQWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortIRQWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma sie_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76585%num x=Store.acc 76585%num (C.next_registers old) /\
 Store.acc 76586%num x=Store.acc 76586%num (C.next_registers old) /\
 Store.acc 11515%num x=Store.acc 11515%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76585%num ltac:(do 4 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sie_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76586%num ltac:(do 5 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sie_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11515%num ltac:(do 10 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sie_spec_binding Curr)).
Qed.
Lemma sie_step old past :
 C.state_at [::] prev=Some old -> held false past old ->
 held false (x::past) (view_state v) /\ ports false (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=sie_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76585%num x=norm (Store.acc 76585%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76586%num x=norm (Store.acc 76586%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11515%num x=norm (Store.acc 11515%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [_ [_ [E2 E3]]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [_ Rest]:=widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have [_ Last]:=widths_cat te CSRPortIRQWriteCones.misa_widths _ Rest.
 have [W2 W3]:=widths_cat te CSRPortIRQWriteCones.sie_widths _ Last.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   RFJointIRQPaths.sie_output choices phase _ _ E2 W2
    (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))))) DW LW RW No.
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good (view_root v) in Good.
 have [Ops [_ [_ [En Pd]]]]:=Good.
 have [IX IY]:=sie_projection x Ops En.
 change (option_map (candidate (Store.acc 76585%num x)) (sie_issue x)=issue x sie_port) in IX.
 change (option_map (reference (Store.acc 21058%num x)) (sie_reference x)=sie_write x) in IY.
 rewrite Before R1 in IY. rewrite D0 in IX.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sie_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sie_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sie_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (full_zero_mux te x 76687%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12065%num 12064%num _ _ Boot RefPort).
 change (Store.acc 76586%num (C.next_registers (view_state v))=norm (Store.acc 76585%num x)) in NextL.
 have Read:Store.acc 10496%num x=report false x (spec false past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76585%num (C.next_registers (view_state v))=execute false x (core false past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   by case:(reset x).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11515%num (C.next_registers (view_state v))=retire false x (spec false past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma sip_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76587%num x=Store.acc 76587%num (C.next_registers old) /\
 Store.acc 76588%num x=Store.acc 76588%num (C.next_registers old) /\
 Store.acc 11499%num x=Store.acc 11499%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (input_view v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76587%num ltac:(do 6 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sip_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76588%num ltac:(do 7 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sip_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11499%num ltac:(do 11 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sip_spec_binding Curr)).
Qed.
Lemma sip_step old past :
 C.state_at [::] prev=Some old -> held true past old ->
 held true (x::past) (view_state v) /\ ports true (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=sip_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76587%num x=norm (Store.acc 76587%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76588%num x=norm (Store.acc 76588%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11499%num x=norm (Store.acc 11499%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [_ [_ [E2 E3]]]]]:=input_view v Eval.
 have [Types Ws]:=widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [_ Rest]:=widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have [_ Last]:=widths_cat te CSRPortIRQWriteCones.misa_widths _ Rest.
 have [W2 W3]:=widths_cat te CSRPortIRQWriteCones.sie_widths _ Last.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort [DutPort [WidthZero ValueZero]]]]]]]:=
   RFJointIRQPaths.sip_output choices phase _ _ E3 W3
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))))) DW LW RW No.
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good (view_root v) in Good.
 have [Ops [_ [_ [En Pd]]]]:=Good.
 have [IX IY]:=sip_projection x Ops Pd.
 change (option_map (candidate (Store.acc 76587%num x)) (sip_issue x)=issue x sip_port) in IX.
 change (option_map (reference (Store.acc 21032%num x)) (sip_reference x)=sip_write x) in IY.
 rewrite Before R1 in IY. rewrite D0 in IX.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sip_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sip_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    sip_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (narrow_mux te x 76686%num 76685%num _ WidthZero ValueZero DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12049%num 12048%num _ _ Boot RefPort).
 change (Store.acc 76588%num (C.next_registers (view_state v))=norm (Store.acc 76587%num x)) in NextL.
 have Read:Store.acc 10493%num x=report true x (spec true past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76587%num (C.next_registers (view_state v))=execute true x (core true past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   by case:(reset x).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11499%num (C.next_registers (view_state v))=retire true x (spec true past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.

Theorem history b choices init initial xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs final stores ->
 exists state, C.state_at [::] final=Some state /\ held b stores state /\
  (stores<>[::] -> ports b stores (C.current_values state)).
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - have [next [Here [s [i [env [Open [_ [_ Fin]]]]]]]]:=
     RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Init.
   exists next. split;first exact Here. split;last exact (fun N => False_rect _ (N Logic.eq_refl)).
   change (C.next_registers next = i) in Fin. unfold held. rewrite Fin.
   case:b.
   + exact (proj2 (CSRPortIRQStep.sip_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   exact (proj2 (CSRPortIRQStep.sie_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exists (view_state v). split;first exact (view_root v).
 have Step:held b (lane_store v::prior) (view_state v) /\ ports b (lane_store v::prior) (lane_store v).
 { case:b Hold.
   - exact (sip_step v Eval old prior Before).
   exact (sie_step v Eval old prior Before). }
 exact (conj (proj1 Step) (fun _ => proj2 Step)).
Qed.
Local Notation nth_low_inside := CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Local Notation nth_or_bits := CSRPortStatusPolicy.CSRPortStatusPolicy.nth_or_bits.
Lemma join a m d k i : i<64 ->
 nth false (union (inter a m) (inter d k)) i=
    (nth false a i && nth false m i) || (nth false d i && nth false k i).
Proof.
 move=> B.
 have L:i<size (inter a m) by rewrite /inter CSRPortArithmetic.CSRPortArithmetic.width.
 rewrite /union /norm fit_uint_low (nth_low_inside _ _ _ B) (nth_or_bits _ _ _ L).
 rewrite /inter /norm !fit_uint_low !(nth_low_inside _ _ _ B).
 exact (f_equal2 orb (CSRVisible.bit_and a m i) (CSRVisible.bit_and d k i)).
Qed.

(* For a command with an OR of two masked sources, evaluate the bit
   supplied by the new data. A clear is a writer, not an absent command. *)
Definition select_bit i source mask keep :=
 if nth false source i && nth false mask i then Some true
 else if nth false keep i then None else Some false.
Definition update_bit (op:option bool) old:=if op is Some b then b else old.
Definition local_bit i cmd :=
 match cmd with Access k req =>
  match k with
  | Supervisor => select_bit i (data req) irq_mask irq_keep
  | MachinePending => select_bit i (data req) pending_mask pending_keep
  | _ => Some (nth false (data req) i)
  end
 end.
Definition checked_bit i cmd :=
 match cmd with Access k req =>
  let m:=match k with Misa=>zeros 64 | Supervisor=>irq_mask | _=>machine_mask end in
  match k with Satp => Some (nth false (data req) i)
  | _ => select_bit i (data req) m (invert m) end
 end.
Lemma mix m k a old i : i<64 ->
 nth false (direct m k old a) i=update_bit (select_bit i a m k) (nth false old i).
Proof.
 move=> B. rewrite /direct (join _ _ _ _ _ B) /select_bit.
 by case:(nth false a i && nth false m i); case:(nth false k i); case:(nth false old i).
Qed.
Lemma overlay m a old i : i<64 ->
 nth false (merge m old a) i=update_bit (select_bit i a m (invert m)) (nth false old i).
Proof.
 move=> B. rewrite /merge (join _ _ _ _ _ B) /select_bit.
 by case:(nth false a i && nth false m i); case:(nth false (invert m) i); case:(nth false old i).
Qed.
Definition pulse (f:command->option bool) (cmd:option command) :=
 if cmd is Some c then f c else None.
Lemma from_dut q old i : i<64 ->
 nth false (run_op candidate q old) i=update_bit (pulse (local_bit i) q) (nth false old i).
Proof.
 move=> B. rewrite /run_op /norm fit_uint_low (nth_low_inside _ _ _ B).
 case:q=>[[kind op]|];last reflexivity.
 case:kind;try reflexivity.
 - exact (mix irq_mask irq_keep (data op) old i B).
 exact (mix pending_mask pending_keep (data op) old i B).
Qed.
Lemma from_spec q old i : i<64 ->
 nth false (run_op reference q old) i=update_bit (pulse (checked_bit i) q) (nth false old i).
Proof.
 move=> B. rewrite /run_op /norm fit_uint_low (nth_low_inside _ _ _ B).
 case:q=>[[kind op]|];last reflexivity.
 case:kind;try reflexivity.
 - exact (overlay (zeros 64) (data op) old i B).
 - exact (overlay irq_mask (data op) old i B).
 - exact (overlay machine_mask (data op) old i B).
 exact (overlay machine_mask (data op) old i B).
Qed.

Definition dport b i s:=
 if reset s then Some false else pulse (local_bit i) (issued b s).
Definition rport b i (entry:bool*Store.t) :=
 if entry.1 && active entry.2 10444%num then Some false else pulse (checked_bit i) (reported b entry.2).
Definition tagged (past:seq Store.t):=List.map (pair true) past.
Definition samples_at_output (xs:seq Store.t):=
 if xs is y::past then (false,y)::tagged past else [::].
Lemma reset_zero i : nth false (zeros 64) i=false.
Proof. by rewrite /zeros nth_nseq; case:(i<64). Qed.
Lemma dut_bit b xs i : i<64 ->
 nth false (core b xs) i=LatestVisibleWrite.latest (dport b i) (fun a=>a) false xs.
Proof.
 move=> B. elim:xs=>[|x xs IH];first exact (reset_zero i).
 cbn [core LatestVisibleWrite.latest]. rewrite /execute /dport.
 case:(reset x); first exact (reset_zero i).
 rewrite (from_dut _ _ _ B) IH. reflexivity.
Qed.
Lemma ref_bit b xs i : i<64 ->
 nth false (spec b xs) i=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (tagged xs).
Proof.
 move=> B. elim:xs=>[|x xs IH];first exact (reset_zero i).
 change (nth false (retire b x (spec b xs)) i=
   LatestVisibleWrite.latest (rport b i) (fun a=>a) false ((true,x)::tagged xs)).
 have Head:rport b i (true,x)=(if active x 10444%num then Some false else pulse (checked_bit i) (reported b x)) by reflexivity.
 rewrite /retire. cbn [LatestVisibleWrite.latest]. rewrite Head.
 case:(active x 10444%num);first exact (reset_zero i).
 rewrite /report (from_spec _ _ _ B) IH. reflexivity.
Qed.
Lemma ref_output b xs i : i<64 ->
 nth false (visible b xs) i=LatestVisibleWrite.latest (rport b i) (fun a=>a) false (samples_at_output xs).
Proof.
 move=> B. case:xs=>[|x xs];first exact (reset_zero i).
 rewrite /visible /report (from_spec _ _ _ B) (ref_bit _ _ _ B). reflexivity.
Qed.
Definition preserved b stores:=forall i,i<64 ->
 LatestBoolSources.LatestBoolSources.source_agreement
   (dport b i) (rport b i) false false (behead (behead stores)) (samples_at_output stores).
Lemma whole b stores:preserved b stores <-> core b (behead (behead stores))=visible b stores.
Proof.
 split.
 - move=> Bits. apply (@eq_from_nth _ false);first by rewrite core_size visible_size.
   move=> i. rewrite core_size. move=> Bound.
   rewrite (dut_bit _ _ _ Bound) (ref_output _ _ _ Bound).
   exact (proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) (Bits i Bound)).
 move=> Eq i Bound. apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 by rewrite -(dut_bit _ _ _ Bound) -(ref_output _ _ _ Bound) Eq.
Qed.
Definition line (b supervisor:bool):=
 if b then (if supervisor then CSR_sip else CSR_mip) else (if supervisor then CSR_sie else CSR_mie).
Lemma observed b sup: List.In (line b sup) rows.
Proof. case:b;case:sup;[do 15 right|do 29 right|do 16 right|do 28 right]; by left. Qed.
Lemma selectors b sup:
 enable (line b sup)=CSRPortResetFacts.CSRPortResetFacts.common_enable
 (if b then (if sup then 9979%num else 10007%num) else (if sup then 9981%num else 10005%num)) /\
 lhs (line b sup)=left_wire b /\ rhs (line b sup)=right_wire b /\ CheckerRows.CheckerRows.width (line b sup)=64.
Proof. case:b;case:sup;by repeat split. Qed.
Section Terminal.
Context {choices:F.invalid_choices} {inputs:seq (VarOrder.T*seq bits)} {result:C.execution}.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variable state:C.module_state.
Variable te:TE.env.
Hypothesis Snap:S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Variables b sup:bool.
Lemma ready past:
 RFObservation.logged choices initial (samples inputs) (C.final_state result) past ->
 CheckerRows.CheckerRows.enabled (line b sup) choices (R.observation_phase inputs) state ->
 ports b past (C.current_values state).
Proof.
 move=> Log On.
 have Gate:=proj1 (selectors b sup).
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit _ _
   choices (R.observation_phase inputs) state Gate On.
 have Active:is_zero (Store.acc 8990%num (C.current_values state))=false.
 { case D:(is_zero (Store.acc 8990%num (C.current_values state)));last reflexivity.
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted Snap D) in Commit. }
 have [q [older Shape]]:=CSRPortPCResolved77.CSRPortPCResolved77.live _ _ _ _ _ _ _
    Init Log (S.root Snap) Active.
 have [st [Root [_ Raw]]]:=history b _ _ _ _ _ _ Init Log.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst st.
 exact (Raw ltac:(by rewrite Shape)).
Qed.
Lemma local_iff stores :
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (CheckerRows.CheckerRows.property (line b sup) choices (R.observation_phase inputs) (C.final_state result) <->
  (CheckerRows.CheckerRows.enabled (line b sup) choices (R.observation_phase inputs) state -> preserved b stores)).
Proof.
 move=> Log. split.
 - move=> Check On. have [D R0]:=ready stores Log On.
   have [I [J K]]:=proj2 (selectors b sup).
   have L:size (Store.acc (lhs (line b sup)) (C.current_values state))=CheckerRows.CheckerRows.width (line b sup).
   { by rewrite I K D core_size. }
   have W:size (Store.acc (rhs (line b sup)) (C.current_values state))=CheckerRows.CheckerRows.width (line b sup).
   { by rewrite J K R0 visible_size. }
   have Eq:=CheckerRowsExact.CheckerRowsExact.operands_necessary Snap (line b sup) (observed b sup) L W Check On.
   have Raw:Store.acc (left_wire b) (C.current_values state)=Store.acc (right_wire b) (C.current_values state).
   { by rewrite I J in Eq. }
   exact (proj2 (whole b stores) (Logic.eq_trans (Logic.eq_sym D) (Logic.eq_trans Raw R0))).
 move=> Consistent. apply (CheckerRows.CheckerRows.from_operands Snap (line b sup) (observed b sup)).
 move=> On. have [D R0]:=ready stores Log On.
 have Eq:=Logic.eq_trans D (Logic.eq_trans (proj1 (whole b stores) (Consistent On)) (Logic.eq_sym R0)).
 have [I [J _]]:=proj2 (selectors b sup). by rewrite I J.
Qed.
End Terminal.
Definition scope b sup choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b sup) choices (R.observation_phase inputs) state ->
 preserved b stores.
Theorem run_iff b sup choices inputs result :
 generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b sup) choices (R.observation_phase inputs) (C.final_state result) <->
  scope b sup choices inputs result).
Proof.
 move=> Run. have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores state Init Log Root.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
   exact (proj1 (local_iff initial Init st te Snap b sup stores Log) Check).
 move=> Policy.
 have [state [stores [Here [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff start Init st te Snap b sup stores Log) (Policy start stores st Init Log (S.root Snap))).
Qed.
Theorem sip_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_66_21 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope true true choices inputs result).
Proof. exact (run_iff true true choices inputs result). Qed.
Theorem sie_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_65_22 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope false true choices inputs result).
Proof. exact (run_iff false true choices inputs result). Qed.
Theorem mie_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_53_34 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope false false choices inputs result).
Proof. exact (run_iff false false choices inputs result). Qed.
Theorem mip_iff choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_52_35 choices (R.observation_phase inputs) (C.final_state result)
  <-> scope true false choices inputs result).
Proof. exact (run_iff true false choices inputs result). Qed.
End RFJointIRQLedger.
Definition irq_visible_audit :=
 (@RFJointIRQPaths.sie_output,
  @RFJointIRQPaths.sip_output,
  @RFJointIRQLedger.sie_step,
  @RFJointIRQLedger.sip_step,
  @RFJointIRQLedger.history,
  @RFJointIRQLedger.from_dut,
  @RFJointIRQLedger.from_spec,
  @RFJointIRQLedger.dut_bit,
  @RFJointIRQLedger.ref_bit,
  @RFJointIRQLedger.ref_output,
  @RFJointIRQLedger.whole,
  @RFJointIRQLedger.local_iff,
  @RFJointIRQLedger.run_iff,
  @RFJointIRQLedger.sip_iff,
  @RFJointIRQLedger.sie_iff,
  @RFJointIRQLedger.mie_iff,
  @RFJointIRQLedger.mip_iff).
Print Assumptions irq_visible_audit.
