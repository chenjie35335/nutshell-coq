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
Module CSRPortIRQPaths.
Import CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQClosure.CSRPortIRQClosure.
Import CSRPortData.CSRPortData CSRPortIRQWriteCones CSRPortIRQPorts.CSRPortIRQPorts.
Definition good te s x := TE.vtyp x te=Fuint 64 /\ machine (Store.acc x s).
Lemma self te s x : good te s x -> wire te s x (Store.acc x s).
Proof. move=> [T H]. exact (conj T (Logic.eq_sym (stable _ H))). Qed.
Lemma safe te s x d : wire te s x d -> machine d -> good te s x.
Proof. move=> [T H] D. split;first exact T. by rewrite H (stable _ D). Qed.
Lemma gate choices phase te s v c x y :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 good te s x -> good te s y -> good te s v.
Proof.
 move=> Eq X Y. have H:=select choices phase te s v c x y _ _ Eq (self _ _ _ X) (self _ _ _ Y).
 refine (safe _ _ _ _ H _). unfold choose. case:(active s c);[exact (proj2 X)|exact (proj2 Y)].
Qed.
Theorem sie choices phase te s :
 equations choices phase te s sie_slice -> widths te sie_widths ->
 TE.vtyp 11515%num te = Fuint 64 ->
 machine (Store.acc 11515%num s) ->
 active s 10430%num=false -> CSRPortIRQMasks.CSRPortIRQMasks.sie_effects s ->
 wire te s 21058%num (Store.acc 11515%num s) /\
 wire te s 12065%num (zeros 64) /\ good te s 12064%num.
Proof.
 move=> E T Tr Data No Eff.
 have H11515 := self te s 11515%num (conj Tr Data).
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
 have H11516 := connect choices phase te s (11516%num) (11515%num) _ E11516 T11516 H11515.
 have H21058 := alias choices phase te s (21058%num) (11516%num) _ E21058 H11516.
 have G21058:=safe _ _ _ _ H21058 Data.
 destruct Eff as [V41558 Eff].
 have G41558:good te s 41558%num.
 { split;first exact T41558. rewrite V41558. exact (merged _ _ _ (proj2 G21058) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41559 Eff].
 have G41559:good te s 41559%num.
 { split;first exact T41559. rewrite V41559. exact (merged _ _ _ (proj2 G21058) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41566 Eff].
 have G41566:good te s 41566%num.
 { split;first exact T41566. rewrite V41566. exact (merged _ _ _ (proj2 G21058) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41567 Eff].
 have G41567:good te s 41567%num.
 { split;first exact T41567. rewrite V41567. exact (merged _ _ _ (proj2 G21058) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41573 Eff].
 have G41573:good te s 41573%num.
 { split;first exact T41573. rewrite V41573. exact (merged _ _ _ (proj2 G21058) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41574 Eff].
 have G41574:good te s 41574%num.
 { split;first exact T41574. rewrite V41574. exact (merged _ _ _ (proj2 G21058) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41581 Eff].
 have G41581:good te s 41581%num.
 { split;first exact T41581. rewrite V41581. exact (merged _ _ _ (proj2 G21058) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41582 Eff].
 have G41582:good te s 41582%num.
 { split;first exact T41582. rewrite V41582. exact (merged _ _ _ (proj2 G21058) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41589 Eff].
 have G41589:good te s 41589%num.
 { split;first exact T41589. rewrite V41589. exact (merged _ _ _ (proj2 G21058) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41590 Eff].
 have G41590:good te s 41590%num.
 { split;first exact T41590. rewrite V41590. exact (merged _ _ _ (proj2 G21058) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41595 Eff].
 have G41595:good te s 41595%num.
 { split;first exact T41595. rewrite V41595. exact (merged _ _ _ (proj2 G21058) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41642 Eff].
 have G41642:good te s 41642%num.
 { split;first exact T41642. rewrite V41642. exact (merged _ _ _ (proj2 G21058) (or_introl Logic.eq_refl)). }
 have G41594:=gate choices phase te s 41594%num 41549%num 41642%num 21058%num E41594 G41642 G21058.
 have G41593:=gate choices phase te s 41593%num 31548%num 41595%num 41594%num E41593 G41595 G41594.
 have G41592:=gate choices phase te s 41592%num 30706%num 41593%num 21058%num E41592 G41593 G21058.
 have G41591:=gate choices phase te s 41591%num 30666%num 41592%num 21058%num E41591 G41592 G21058.
 have G41583:=gate choices phase te s 41583%num 30588%num 41591%num 21058%num E41583 G41591 G21058.
 have G41588:=gate choices phase te s 41588%num 29320%num 41590%num 41583%num E41588 G41590 G41583.
 have G41587:=gate choices phase te s 41587%num 28611%num 41589%num 41588%num E41587 G41589 G41588.
 have G41586:=gate choices phase te s 41586%num 28545%num 41587%num 41583%num E41586 G41587 G41583.
 have G41585:=gate choices phase te s 41585%num 28538%num 41586%num 41583%num E41585 G41586 G41583.
 have G41584:=gate choices phase te s 41584%num 28500%num 41585%num 41583%num E41584 G41585 G41583.
 have G41575:=gate choices phase te s 41575%num 28418%num 41584%num 41583%num E41575 G41584 G41583.
 have G41580:=gate choices phase te s 41580%num 27150%num 41582%num 41575%num E41580 G41582 G41575.
 have G41579:=gate choices phase te s 41579%num 26441%num 41581%num 41580%num E41579 G41581 G41580.
 have G41578:=gate choices phase te s 41578%num 26375%num 41579%num 41575%num E41578 G41579 G41575.
 have G41577:=gate choices phase te s 41577%num 26368%num 41578%num 41575%num E41577 G41578 G41575.
 have G41576:=gate choices phase te s 41576%num 26329%num 41577%num 41575%num E41576 G41577 G41575.
 have G41568:=gate choices phase te s 41568%num 26247%num 41576%num 41575%num E41568 G41576 G41575.
 have G41572:=gate choices phase te s 41572%num 24945%num 41574%num 41568%num E41572 G41574 G41568.
 have G41571:=gate choices phase te s 41571%num 24236%num 41573%num 41572%num E41571 G41573 G41572.
 have G41570:=gate choices phase te s 41570%num 24168%num 41571%num 41568%num E41570 G41571 G41568.
 have G41569:=gate choices phase te s 41569%num 24129%num 41570%num 41568%num E41569 G41570 G41568.
 have G41560:=gate choices phase te s 41560%num 24051%num 41569%num 41568%num E41560 G41569 G41568.
 have G41565:=gate choices phase te s 41565%num 22783%num 41567%num 41560%num E41565 G41567 G41560.
 have G41564:=gate choices phase te s 41564%num 22074%num 41566%num 41565%num E41564 G41566 G41565.
 have G41563:=gate choices phase te s 41563%num 22008%num 41564%num 41560%num E41563 G41564 G41560.
 have G41562:=gate choices phase te s 41562%num 22003%num 41563%num 41560%num E41562 G41563 G41560.
 have G41561:=gate choices phase te s 41561%num 21965%num 41562%num 41560%num E41561 G41562 G41560.
 have G41552:=gate choices phase te s 41552%num 21887%num 41561%num 41560%num E41552 G41561 G41560.
 have G41557:=gate choices phase te s 41557%num 20451%num 41559%num 41552%num E41557 G41559 G41552.
 have G41556:=gate choices phase te s 41556%num 19742%num 41558%num 41557%num E41556 G41558 G41557.
 have G41555:=gate choices phase te s 41555%num 19676%num 41556%num 41552%num E41555 G41556 G41552.
 have G41554:=gate choices phase te s 41554%num 19670%num 41555%num 41552%num E41554 G41555 G41552.
 have G41553:=gate choices phase te s 41553%num 19631%num 41554%num 41552%num E41553 G41554 G41552.
 have G41551:=gate choices phase te s 41551%num 19553%num 41553%num 41552%num E41551 G41553 G41552.
 have G41550:=gate choices phase te s 41550%num 11610%num 41551%num 21058%num E41550 G41551 G21058.
 have H41550:=self _ _ _ G41550.
 have H13761 := alias choices phase te s (13761%num) (41550%num) _ E13761 H41550.
 have H12580 := connect choices phase te s (12580%num) (13761%num) _ E12580 T12580 H13761.
 have H10496 := connect choices phase te s (10496%num) (12580%num) _ E10496 T10496 H12580.
 have H13480 : wire te s (13480%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13480%num) _ E13480 Logic.eq_refl.
 have H13479 := alias choices phase te s (13479%num) (13480%num) _ E13479 H13480.
 have H12065 := alias choices phase te s (12065%num) (13479%num) _ E12065 H13479.
 split;first exact H21058. split;first exact H12065.
 exact (safe _ _ _ _ (CSRPortMisaPath.CSRPortMisaPath.static choices phase te s 12064%num
  10430%num 10385%num 12580%num _ E12064 T10385 H12580 No) (proj2 G41550)).
Qed.
Print Assumptions sie.
Theorem sip choices phase te s :
 equations choices phase te s sip_slice -> widths te sip_widths ->
 TE.vtyp 11499%num te = Fuint 64 ->
 machine (Store.acc 11499%num s) ->
 active s 10430%num=false -> CSRPortIRQMasks.CSRPortIRQMasks.sip_effects s ->
 wire te s 21032%num (Store.acc 11499%num s) /\
 wire te s 12049%num (zeros 64) /\ good te s 12048%num.
Proof.
 move=> E T Tr Data No Eff.
 have H11499 := self te s 11499%num (conj Tr Data).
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
 have H11500 := connect choices phase te s (11500%num) (11499%num) _ E11500 T11500 H11499.
 have H21032 := alias choices phase te s (21032%num) (11500%num) _ E21032 H11500.
 have G21032:=safe _ _ _ _ H21032 Data.
 destruct Eff as [V41243 Eff].
 have G41243:good te s 41243%num.
 { split;first exact T41243. rewrite V41243. exact (merged _ _ _ (proj2 G21032) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41244 Eff].
 have G41244:good te s 41244%num.
 { split;first exact T41244. rewrite V41244. exact (merged _ _ _ (proj2 G21032) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41251 Eff].
 have G41251:good te s 41251%num.
 { split;first exact T41251. rewrite V41251. exact (merged _ _ _ (proj2 G21032) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41252 Eff].
 have G41252:good te s 41252%num.
 { split;first exact T41252. rewrite V41252. exact (merged _ _ _ (proj2 G21032) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41258 Eff].
 have G41258:good te s 41258%num.
 { split;first exact T41258. rewrite V41258. exact (merged _ _ _ (proj2 G21032) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41259 Eff].
 have G41259:good te s 41259%num.
 { split;first exact T41259. rewrite V41259. exact (merged _ _ _ (proj2 G21032) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41266 Eff].
 have G41266:good te s 41266%num.
 { split;first exact T41266. rewrite V41266. exact (merged _ _ _ (proj2 G21032) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41267 Eff].
 have G41267:good te s 41267%num.
 { split;first exact T41267. rewrite V41267. exact (merged _ _ _ (proj2 G21032) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41274 Eff].
 have G41274:good te s 41274%num.
 { split;first exact T41274. rewrite V41274. exact (merged _ _ _ (proj2 G21032) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41275 Eff].
 have G41275:good te s 41275%num.
 { split;first exact T41275. rewrite V41275. exact (merged _ _ _ (proj2 G21032) (or_introl Logic.eq_refl)). }
 destruct Eff as [V41280 Eff].
 have G41280:good te s 41280%num.
 { split;first exact T41280. rewrite V41280. exact (merged _ _ _ (proj2 G21032) (or_intror Logic.eq_refl)). }
 destruct Eff as [V41327 Eff].
 have G41327:good te s 41327%num.
 { split;first exact T41327. rewrite V41327. exact (merged _ _ _ (proj2 G21032) (or_introl Logic.eq_refl)). }
 have G41279:=gate choices phase te s 41279%num 41234%num 41327%num 21032%num E41279 G41327 G21032.
 have G41278:=gate choices phase te s 41278%num 30976%num 41280%num 41279%num E41278 G41280 G41279.
 have G41277:=gate choices phase te s 41277%num 30706%num 41278%num 21032%num E41277 G41278 G21032.
 have G41276:=gate choices phase te s 41276%num 30666%num 41277%num 21032%num E41276 G41277 G21032.
 have G41268:=gate choices phase te s 41268%num 30588%num 41276%num 21032%num E41268 G41276 G21032.
 have G41273:=gate choices phase te s 41273%num 29296%num 41275%num 41268%num E41273 G41275 G41268.
 have G41272:=gate choices phase te s 41272%num 28567%num 41274%num 41273%num E41272 G41274 G41273.
 have G41271:=gate choices phase te s 41271%num 28545%num 41272%num 41268%num E41271 G41272 G41268.
 have G41270:=gate choices phase te s 41270%num 28538%num 41271%num 41268%num E41270 G41271 G41268.
 have G41269:=gate choices phase te s 41269%num 28500%num 41270%num 41268%num E41269 G41270 G41268.
 have G41260:=gate choices phase te s 41260%num 28418%num 41269%num 41268%num E41260 G41269 G41268.
 have G41265:=gate choices phase te s 41265%num 27126%num 41267%num 41260%num E41265 G41267 G41260.
 have G41264:=gate choices phase te s 41264%num 26397%num 41266%num 41265%num E41264 G41266 G41265.
 have G41263:=gate choices phase te s 41263%num 26375%num 41264%num 41260%num E41263 G41264 G41260.
 have G41262:=gate choices phase te s 41262%num 26368%num 41263%num 41260%num E41262 G41263 G41260.
 have G41261:=gate choices phase te s 41261%num 26329%num 41262%num 41260%num E41261 G41262 G41260.
 have G41253:=gate choices phase te s 41253%num 26247%num 41261%num 41260%num E41253 G41261 G41260.
 have G41257:=gate choices phase te s 41257%num 24921%num 41259%num 41253%num E41257 G41259 G41253.
 have G41256:=gate choices phase te s 41256%num 24192%num 41258%num 41257%num E41256 G41258 G41257.
 have G41255:=gate choices phase te s 41255%num 24168%num 41256%num 41253%num E41255 G41256 G41253.
 have G41254:=gate choices phase te s 41254%num 24129%num 41255%num 41253%num E41254 G41255 G41253.
 have G41245:=gate choices phase te s 41245%num 24051%num 41254%num 41253%num E41245 G41254 G41253.
 have G41250:=gate choices phase te s 41250%num 22759%num 41252%num 41245%num E41250 G41252 G41245.
 have G41249:=gate choices phase te s 41249%num 22030%num 41251%num 41250%num E41249 G41251 G41250.
 have G41248:=gate choices phase te s 41248%num 22008%num 41249%num 41245%num E41248 G41249 G41245.
 have G41247:=gate choices phase te s 41247%num 22003%num 41248%num 41245%num E41247 G41248 G41245.
 have G41246:=gate choices phase te s 41246%num 21965%num 41247%num 41245%num E41246 G41247 G41245.
 have G41237:=gate choices phase te s 41237%num 21887%num 41246%num 41245%num E41237 G41246 G41245.
 have G41242:=gate choices phase te s 41242%num 20427%num 41244%num 41237%num E41242 G41244 G41237.
 have G41241:=gate choices phase te s 41241%num 19698%num 41243%num 41242%num E41241 G41243 G41242.
 have G41240:=gate choices phase te s 41240%num 19676%num 41241%num 41237%num E41240 G41241 G41237.
 have G41239:=gate choices phase te s 41239%num 19670%num 41240%num 41237%num E41239 G41240 G41237.
 have G41238:=gate choices phase te s 41238%num 19631%num 41239%num 41237%num E41238 G41239 G41237.
 have G41236:=gate choices phase te s 41236%num 19553%num 41238%num 41237%num E41236 G41238 G41237.
 have G41235:=gate choices phase te s 41235%num 11610%num 41236%num 21032%num E41235 G41236 G21032.
 have H41235:=self _ _ _ G41235.
 have H13753 := alias choices phase te s (13753%num) (41235%num) _ E13753 H41235.
 have H12570 := connect choices phase te s (12570%num) (13753%num) _ E12570 T12570 H13753.
 have H10493 := connect choices phase te s (10493%num) (12570%num) _ E10493 T10493 H12570.
 have H13464 : wire te s (13464%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13464%num) _ E13464 Logic.eq_refl.
 have H13463 := alias choices phase te s (13463%num) (13464%num) _ E13463 H13464.
 have H12049 := alias choices phase te s (12049%num) (13463%num) _ E12049 H13463.
 split;first exact H21032. split;first exact H12049.
 exact (safe _ _ _ _ (CSRPortMisaPath.CSRPortMisaPath.static choices phase te s 12048%num
  10430%num 10377%num 12570%num _ E12048 T10377 H12570 No) (proj2 G41235)).
Qed.
Print Assumptions sip.
End CSRPortIRQPaths.
