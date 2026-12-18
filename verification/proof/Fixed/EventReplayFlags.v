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
From NutFixed Require Import EventReplaySelectors EventPortSources EventPortVector.
Module EventReplayFlags.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFJointBits
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone EventReplaySelectors.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition instruction_alignment (s:Store.t):=
 let q70272:=false in
 let q70294:=choose s 65265%num q70272 true in
 let q70292:=choose s 65191%num q70294 q70272 in
 let q70293:=choose s 65116%num q70292 true in
 let q70289:=choose s 65038%num q70293 q70292 in
 let q70291:=choose s 65032%num q70289 true in
 let q70290:=choose s 65028%num q70291 q70289 in
 let q70286:=choose s 65014%num q70290 q70289 in
 let q70288:=choose s 65008%num q70286 true in
 let q70287:=choose s 65004%num q70288 q70286 in
 let q70283:=choose s 64988%num q70287 q70286 in
 let q70285:=choose s 64982%num q70283 true in
 let q70284:=choose s 64978%num q70285 q70283 in
 let q70280:=choose s 64962%num q70284 q70283 in
 let q70282:=choose s 64956%num q70280 true in
 let q70281:=choose s 64952%num q70282 q70280 in
 let q70277:=choose s 64936%num q70281 q70280 in
 let q70279:=choose s 64930%num q70277 true in
 let q70278:=choose s 64926%num q70279 q70277 in
 let q70274:=choose s 64910%num q70278 q70277 in
 let q70276:=choose s 64904%num q70274 true in
 let q70275:=choose s 64900%num q70276 q70274 in
 let q70273:=choose s 64884%num q70275 q70274 in
 let q70271:=choose s 11610%num q70273 q70272 in
 let q70270:=q70271 in q70270.
Definition illegal (s:Store.t):=
 let q65839:=false in
 let q65872:=choose s 45354%num true q65839 in
 let q65870:=choose s 45344%num q65872 q65839 in
 let q65871:=choose s 45128%num q65870 true in
 let q65866:=choose s 45115%num q65871 q65870 in
 let q65868:=choose s 50277%num true q65866 in
 let q65869:=choose s 30706%num q65868 true in
 let q65867:=choose s 30666%num q65869 q65868 in
 let q65861:=choose s 30588%num q65867 q65866 in
 let q65863:=choose s 50272%num true q65861 in
 let q65865:=choose s 28545%num q65863 true in
 let q65864:=choose s 28538%num q65865 q65863 in
 let q65862:=choose s 28500%num q65864 q65863 in
 let q65856:=choose s 28418%num q65862 q65861 in
 let q65858:=choose s 50266%num true q65856 in
 let q65860:=choose s 26375%num q65858 true in
 let q65859:=choose s 26368%num q65860 q65858 in
 let q65857:=choose s 26329%num q65859 q65858 in
 let q65852:=choose s 26247%num q65857 q65856 in
 let q65854:=choose s 50260%num true q65852 in
 let q65855:=choose s 24168%num q65854 true in
 let q65853:=choose s 24129%num q65855 q65854 in
 let q65847:=choose s 24051%num q65853 q65852 in
 let q65849:=choose s 50255%num true q65847 in
 let q65851:=choose s 22008%num q65849 true in
 let q65850:=choose s 22003%num q65851 q65849 in
 let q65848:=choose s 21965%num q65850 q65849 in
 let q65842:=choose s 21887%num q65848 q65847 in
 let q65844:=choose s 50249%num true q65842 in
 let q65846:=choose s 19676%num q65844 true in
 let q65845:=choose s 19670%num q65846 q65844 in
 let q65843:=choose s 19631%num q65845 q65844 in
 let q65841:=choose s 19553%num q65843 q65842 in
 let q65840:=choose s 50243%num true q65841 in
 let q65838:=choose s 11610%num q65840 q65839 in
 let q65837:=q65838 in q65837.
Definition breakpoint (s:Store.t):=
 let q65824:=false in
 let q65826:=choose s 59878%num true q65824 in
 let q65825:=choose s 53958%num true q65826 in
 let q65823:=choose s 11610%num q65825 q65824 in
 let q65822:=q65823 in q65822.
Definition load_alignment (s:Store.t):=
 let q70651:=false in
 let q70673:=choose s 64879%num true q70651 in
 let q70671:=choose s 64497%num q70673 q70651 in
 let q70672:=choose s 64492%num true q70671 in
 let q70669:=choose s 64094%num q70672 q70671 in
 let q70670:=choose s 64089%num true q70669 in
 let q70667:=choose s 63691%num q70670 q70669 in
 let q70668:=choose s 63686%num true q70667 in
 let q70665:=choose s 63291%num q70668 q70667 in
 let q70666:=choose s 63286%num true q70665 in
 let q70663:=choose s 62891%num q70666 q70665 in
 let q70664:=choose s 59874%num true q70663 in
 let q70661:=choose s 59479%num q70664 q70663 in
 let q70662:=choose s 59474%num true q70661 in
 let q70659:=choose s 59078%num q70662 q70661 in
 let q70660:=choose s 57708%num true q70659 in
 let q70657:=choose s 57309%num q70660 q70659 in
 let q70658:=choose s 57036%num true q70657 in
 let q70655:=choose s 56615%num q70658 q70657 in
 let q70656:=choose s 53952%num true q70655 in
 let q70653:=choose s 53552%num q70656 q70655 in
 let q70654:=choose s 53279%num true q70653 in
 let q70652:=choose s 52876%num q70654 q70653 in
 let q70650:=choose s 11610%num q70652 q70651 in
 let q70649:=q70650 in q70649.
Definition store_alignment (s:Store.t):=
 let q70631:=false in
 let q70647:=choose s 62886%num true q70631 in
 let q70645:=choose s 62631%num q70647 q70631 in
 let q70646:=choose s 62627%num true q70645 in
 let q70643:=choose s 62369%num q70646 q70645 in
 let q70644:=choose s 62364%num true q70643 in
 let q70641:=choose s 62106%num q70644 q70643 in
 let q70642:=choose s 59073%num true q70641 in
 let q70639:=choose s 58815%num q70642 q70641 in
 let q70640:=choose s 57303%num true q70639 in
 let q70637:=choose s 57044%num q70640 q70639 in
 let q70638:=choose s 56583%num true q70637 in
 let q70635:=choose s 56287%num q70638 q70637 in
 let q70636:=choose s 53546%num true q70635 in
 let q70633:=choose s 53286%num q70636 q70635 in
 let q70634:=choose s 52869%num true q70633 in
 let q70632:=choose s 52573%num q70634 q70633 in
 let q70630:=choose s 11610%num q70632 q70631 in
 let q70629:=q70630 in q70629.
Definition ecall_u (s:Store.t):=
 let q70623:=false in
 let q70627:=choose s 59896%num true q70623 in
 let q70626:=choose s 59895%num q70623 q70627 in
 let q70625:=choose s 59893%num q70623 q70626 in
 let q70624:=choose s 59887%num q70625 q70623 in
 let q70622:=choose s 11610%num q70624 q70623 in
 let q70621:=q70622 in q70621.
Definition ecall_s (s:Store.t):=
 let q70616:=false in
 let q70619:=choose s 59895%num true q70616 in
 let q70618:=choose s 59893%num q70616 q70619 in
 let q70617:=choose s 59887%num q70618 q70616 in
 let q70615:=choose s 11610%num q70617 q70616 in
 let q70614:=q70615 in q70614.
Definition ecall_m (s:Store.t):=
 let q70610:=false in
 let q70612:=choose s 59893%num true q70610 in
 let q70611:=choose s 59887%num q70612 q70610 in
 let q70609:=choose s 11610%num q70611 q70610 in
 let q70608:=q70609 in q70608.
Definition fetch_page (s:Store.t):=
 let q65830:=false in
 let q65832:=choose s 65739%num q65830 true in
 let q65831:=choose s 65728%num q65832 q65830 in
 let q65829:=choose s 11610%num q65831 q65830 in
 let q65828:=q65829 in q65828.
Definition load_page (s:Store.t):=
 let q72338:=false in
 let q72371:=choose s 64695%num q72338 true in
 let q72370:=choose s 64678%num q72371 q72338 in
 let q72367:=choose s 64497%num q72370 q72338 in
 let q72369:=choose s 64308%num q72367 true in
 let q72368:=choose s 64291%num q72369 q72367 in
 let q72364:=choose s 64094%num q72368 q72367 in
 let q72366:=choose s 63905%num q72364 true in
 let q72365:=choose s 63888%num q72366 q72364 in
 let q72361:=choose s 63691%num q72365 q72364 in
 let q72363:=choose s 63502%num q72361 true in
 let q72362:=choose s 63485%num q72363 q72361 in
 let q72358:=choose s 63291%num q72362 q72361 in
 let q72360:=choose s 63102%num q72358 true in
 let q72359:=choose s 63085%num q72360 q72358 in
 let q72355:=choose s 62891%num q72359 q72358 in
 let q72357:=choose s 59690%num q72355 true in
 let q72356:=choose s 59673%num q72357 q72355 in
 let q72352:=choose s 59479%num q72356 q72355 in
 let q72354:=choose s 59290%num q72352 true in
 let q72353:=choose s 59273%num q72354 q72352 in
 let q72349:=choose s 59078%num q72353 q72352 in
 let q72351:=choose s 57524%num q72349 true in
 let q72350:=choose s 57507%num q72351 q72349 in
 let q72346:=choose s 57309%num q72350 q72349 in
 let q72348:=choose s 56852%num q72346 true in
 let q72347:=choose s 56835%num q72348 q72346 in
 let q72343:=choose s 56615%num q72347 q72346 in
 let q72345:=choose s 53768%num q72343 true in
 let q72344:=choose s 53751%num q72345 q72343 in
 let q72340:=choose s 53552%num q72344 q72343 in
 let q72342:=choose s 53095%num q72340 true in
 let q72341:=choose s 53078%num q72342 q72340 in
 let q72339:=choose s 52876%num q72341 q72340 in
 let q72337:=choose s 11610%num q72339 q72338 in
 let q72336:=q72337 in q72336.
Definition store_page (s:Store.t):=
 let q70677:=false in
 let q70701:=choose s 62702%num q70677 true in
 let q70700:=choose s 62684%num q70701 q70677 in
 let q70697:=choose s 62631%num q70700 q70677 in
 let q70699:=choose s 62443%num q70697 true in
 let q70698:=choose s 62425%num q70699 q70697 in
 let q70694:=choose s 62369%num q70698 q70697 in
 let q70696:=choose s 62180%num q70694 true in
 let q70695:=choose s 62162%num q70696 q70694 in
 let q70691:=choose s 62106%num q70695 q70694 in
 let q70693:=choose s 58889%num q70691 true in
 let q70692:=choose s 58871%num q70693 q70691 in
 let q70688:=choose s 58815%num q70692 q70691 in
 let q70690:=choose s 57119%num q70688 true in
 let q70689:=choose s 57101%num q70690 q70688 in
 let q70685:=choose s 57044%num q70689 q70688 in
 let q70687:=choose s 56399%num q70685 true in
 let q70686:=choose s 56381%num q70687 q70685 in
 let q70682:=choose s 56287%num q70686 q70685 in
 let q70684:=choose s 53362%num q70682 true in
 let q70683:=choose s 53344%num q70684 q70682 in
 let q70679:=choose s 53286%num q70683 q70682 in
 let q70681:=choose s 52685%num q70679 true in
 let q70680:=choose s 52667%num q70681 q70679 in
 let q70678:=choose s 52573%num q70680 q70679 in
 let q70676:=choose s 11610%num q70678 q70677 in
 let q70675:=q70676 in q70675.
Definition exceptions s:=EventPortVector.EventPortVector.Mask
 (instruction_alignment s) false (illegal s) (breakpoint s) (load_alignment s) false (store_alignment s) false (ecall_u s) (ecall_s s) false (ecall_m s) (fetch_page s) (load_page s) false (store_page s). 
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma instruction_alignment_source:Store.acc 70270%num s=[::instruction_alignment s].
Proof.
 have H70272:hit 70272%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70272:=false.
 have V70272:good te s 70272%num 1 [::q70272]:=EventReplaySelectors.zero snap _ H70272 .
 have H70294:hit 70294%num (@Emux VarOrder.T (@Eref VarOrder.T (65265%num)) (@Eref VarOrder.T (70272%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70294:=choose s 65265%num q70272 true.
 have V70294:good te s 70294%num 1 [::q70294]:=EventReplaySelectors.second snap _ _ _ _ H70294 V70272.
 have H70292:hit 70292%num (@Emux VarOrder.T (@Eref VarOrder.T (65191%num)) (@Eref VarOrder.T (70294%num)) (@Eref VarOrder.T (70272%num))) by vm_compute;reflexivity.
 pose q70292:=choose s 65191%num q70294 q70272.
 have V70292:good te s 70292%num 1 [::q70292]:=branch snap _ _ _ _ _ _ H70292 V70294 V70272.
 have H70293:hit 70293%num (@Emux VarOrder.T (@Eref VarOrder.T (65116%num)) (@Eref VarOrder.T (70292%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70293:=choose s 65116%num q70292 true.
 have V70293:good te s 70293%num 1 [::q70293]:=EventReplaySelectors.second snap _ _ _ _ H70293 V70292.
 have H70289:hit 70289%num (@Emux VarOrder.T (@Eref VarOrder.T (65038%num)) (@Eref VarOrder.T (70293%num)) (@Eref VarOrder.T (70292%num))) by vm_compute;reflexivity.
 pose q70289:=choose s 65038%num q70293 q70292.
 have V70289:good te s 70289%num 1 [::q70289]:=branch snap _ _ _ _ _ _ H70289 V70293 V70292.
 have H70291:hit 70291%num (@Emux VarOrder.T (@Eref VarOrder.T (65032%num)) (@Eref VarOrder.T (70289%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70291:=choose s 65032%num q70289 true.
 have V70291:good te s 70291%num 1 [::q70291]:=EventReplaySelectors.second snap _ _ _ _ H70291 V70289.
 have H70290:hit 70290%num (@Emux VarOrder.T (@Eref VarOrder.T (65028%num)) (@Eref VarOrder.T (70291%num)) (@Eref VarOrder.T (70289%num))) by vm_compute;reflexivity.
 pose q70290:=choose s 65028%num q70291 q70289.
 have V70290:good te s 70290%num 1 [::q70290]:=branch snap _ _ _ _ _ _ H70290 V70291 V70289.
 have H70286:hit 70286%num (@Emux VarOrder.T (@Eref VarOrder.T (65014%num)) (@Eref VarOrder.T (70290%num)) (@Eref VarOrder.T (70289%num))) by vm_compute;reflexivity.
 pose q70286:=choose s 65014%num q70290 q70289.
 have V70286:good te s 70286%num 1 [::q70286]:=branch snap _ _ _ _ _ _ H70286 V70290 V70289.
 have H70288:hit 70288%num (@Emux VarOrder.T (@Eref VarOrder.T (65008%num)) (@Eref VarOrder.T (70286%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70288:=choose s 65008%num q70286 true.
 have V70288:good te s 70288%num 1 [::q70288]:=EventReplaySelectors.second snap _ _ _ _ H70288 V70286.
 have H70287:hit 70287%num (@Emux VarOrder.T (@Eref VarOrder.T (65004%num)) (@Eref VarOrder.T (70288%num)) (@Eref VarOrder.T (70286%num))) by vm_compute;reflexivity.
 pose q70287:=choose s 65004%num q70288 q70286.
 have V70287:good te s 70287%num 1 [::q70287]:=branch snap _ _ _ _ _ _ H70287 V70288 V70286.
 have H70283:hit 70283%num (@Emux VarOrder.T (@Eref VarOrder.T (64988%num)) (@Eref VarOrder.T (70287%num)) (@Eref VarOrder.T (70286%num))) by vm_compute;reflexivity.
 pose q70283:=choose s 64988%num q70287 q70286.
 have V70283:good te s 70283%num 1 [::q70283]:=branch snap _ _ _ _ _ _ H70283 V70287 V70286.
 have H70285:hit 70285%num (@Emux VarOrder.T (@Eref VarOrder.T (64982%num)) (@Eref VarOrder.T (70283%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70285:=choose s 64982%num q70283 true.
 have V70285:good te s 70285%num 1 [::q70285]:=EventReplaySelectors.second snap _ _ _ _ H70285 V70283.
 have H70284:hit 70284%num (@Emux VarOrder.T (@Eref VarOrder.T (64978%num)) (@Eref VarOrder.T (70285%num)) (@Eref VarOrder.T (70283%num))) by vm_compute;reflexivity.
 pose q70284:=choose s 64978%num q70285 q70283.
 have V70284:good te s 70284%num 1 [::q70284]:=branch snap _ _ _ _ _ _ H70284 V70285 V70283.
 have H70280:hit 70280%num (@Emux VarOrder.T (@Eref VarOrder.T (64962%num)) (@Eref VarOrder.T (70284%num)) (@Eref VarOrder.T (70283%num))) by vm_compute;reflexivity.
 pose q70280:=choose s 64962%num q70284 q70283.
 have V70280:good te s 70280%num 1 [::q70280]:=branch snap _ _ _ _ _ _ H70280 V70284 V70283.
 have H70282:hit 70282%num (@Emux VarOrder.T (@Eref VarOrder.T (64956%num)) (@Eref VarOrder.T (70280%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70282:=choose s 64956%num q70280 true.
 have V70282:good te s 70282%num 1 [::q70282]:=EventReplaySelectors.second snap _ _ _ _ H70282 V70280.
 have H70281:hit 70281%num (@Emux VarOrder.T (@Eref VarOrder.T (64952%num)) (@Eref VarOrder.T (70282%num)) (@Eref VarOrder.T (70280%num))) by vm_compute;reflexivity.
 pose q70281:=choose s 64952%num q70282 q70280.
 have V70281:good te s 70281%num 1 [::q70281]:=branch snap _ _ _ _ _ _ H70281 V70282 V70280.
 have H70277:hit 70277%num (@Emux VarOrder.T (@Eref VarOrder.T (64936%num)) (@Eref VarOrder.T (70281%num)) (@Eref VarOrder.T (70280%num))) by vm_compute;reflexivity.
 pose q70277:=choose s 64936%num q70281 q70280.
 have V70277:good te s 70277%num 1 [::q70277]:=branch snap _ _ _ _ _ _ H70277 V70281 V70280.
 have H70279:hit 70279%num (@Emux VarOrder.T (@Eref VarOrder.T (64930%num)) (@Eref VarOrder.T (70277%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70279:=choose s 64930%num q70277 true.
 have V70279:good te s 70279%num 1 [::q70279]:=EventReplaySelectors.second snap _ _ _ _ H70279 V70277.
 have H70278:hit 70278%num (@Emux VarOrder.T (@Eref VarOrder.T (64926%num)) (@Eref VarOrder.T (70279%num)) (@Eref VarOrder.T (70277%num))) by vm_compute;reflexivity.
 pose q70278:=choose s 64926%num q70279 q70277.
 have V70278:good te s 70278%num 1 [::q70278]:=branch snap _ _ _ _ _ _ H70278 V70279 V70277.
 have H70274:hit 70274%num (@Emux VarOrder.T (@Eref VarOrder.T (64910%num)) (@Eref VarOrder.T (70278%num)) (@Eref VarOrder.T (70277%num))) by vm_compute;reflexivity.
 pose q70274:=choose s 64910%num q70278 q70277.
 have V70274:good te s 70274%num 1 [::q70274]:=branch snap _ _ _ _ _ _ H70274 V70278 V70277.
 have H70276:hit 70276%num (@Emux VarOrder.T (@Eref VarOrder.T (64904%num)) (@Eref VarOrder.T (70274%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70276:=choose s 64904%num q70274 true.
 have V70276:good te s 70276%num 1 [::q70276]:=EventReplaySelectors.second snap _ _ _ _ H70276 V70274.
 have H70275:hit 70275%num (@Emux VarOrder.T (@Eref VarOrder.T (64900%num)) (@Eref VarOrder.T (70276%num)) (@Eref VarOrder.T (70274%num))) by vm_compute;reflexivity.
 pose q70275:=choose s 64900%num q70276 q70274.
 have V70275:good te s 70275%num 1 [::q70275]:=branch snap _ _ _ _ _ _ H70275 V70276 V70274.
 have H70273:hit 70273%num (@Emux VarOrder.T (@Eref VarOrder.T (64884%num)) (@Eref VarOrder.T (70275%num)) (@Eref VarOrder.T (70274%num))) by vm_compute;reflexivity.
 pose q70273:=choose s 64884%num q70275 q70274.
 have V70273:good te s 70273%num 1 [::q70273]:=branch snap _ _ _ _ _ _ H70273 V70275 V70274.
 have H70271:hit 70271%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70273%num)) (@Eref VarOrder.T (70272%num))) by vm_compute;reflexivity.
 pose q70271:=choose s 11610%num q70273 q70272.
 have V70271:good te s 70271%num 1 [::q70271]:=branch snap _ _ _ _ _ _ H70271 V70273 V70272.
 have H70270:hit 70270%num (@Eref VarOrder.T (70271%num)) by vm_compute;reflexivity.
 pose q70270:=q70271.
 have V70270:good te s 70270%num 1 [::q70270]:=alias snap _ _ _ _ H70270 V70271.
 exact (proj1 (proj2 V70270)).
Qed.
Lemma illegal_source:Store.acc 65837%num s=[::illegal s].
Proof.
 have H65839:hit 65839%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q65839:=false.
 have V65839:good te s 65839%num 1 [::q65839]:=EventReplaySelectors.zero snap _ H65839 .
 have H65872:hit 65872%num (@Emux VarOrder.T (@Eref VarOrder.T (45354%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65839%num))) by vm_compute;reflexivity.
 pose q65872:=choose s 45354%num true q65839.
 have V65872:good te s 65872%num 1 [::q65872]:=EventReplaySelectors.first snap _ _ _ _ H65872 V65839.
 have H65870:hit 65870%num (@Emux VarOrder.T (@Eref VarOrder.T (45344%num)) (@Eref VarOrder.T (65872%num)) (@Eref VarOrder.T (65839%num))) by vm_compute;reflexivity.
 pose q65870:=choose s 45344%num q65872 q65839.
 have V65870:good te s 65870%num 1 [::q65870]:=branch snap _ _ _ _ _ _ H65870 V65872 V65839.
 have H65871:hit 65871%num (@Emux VarOrder.T (@Eref VarOrder.T (45128%num)) (@Eref VarOrder.T (65870%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65871:=choose s 45128%num q65870 true.
 have V65871:good te s 65871%num 1 [::q65871]:=EventReplaySelectors.second snap _ _ _ _ H65871 V65870.
 have H65866:hit 65866%num (@Emux VarOrder.T (@Eref VarOrder.T (45115%num)) (@Eref VarOrder.T (65871%num)) (@Eref VarOrder.T (65870%num))) by vm_compute;reflexivity.
 pose q65866:=choose s 45115%num q65871 q65870.
 have V65866:good te s 65866%num 1 [::q65866]:=branch snap _ _ _ _ _ _ H65866 V65871 V65870.
 have H65868:hit 65868%num (@Emux VarOrder.T (@Eref VarOrder.T (50277%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65866%num))) by vm_compute;reflexivity.
 pose q65868:=choose s 50277%num true q65866.
 have V65868:good te s 65868%num 1 [::q65868]:=EventReplaySelectors.first snap _ _ _ _ H65868 V65866.
 have H65869:hit 65869%num (@Emux VarOrder.T (@Eref VarOrder.T (30706%num)) (@Eref VarOrder.T (65868%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65869:=choose s 30706%num q65868 true.
 have V65869:good te s 65869%num 1 [::q65869]:=EventReplaySelectors.second snap _ _ _ _ H65869 V65868.
 have H65867:hit 65867%num (@Emux VarOrder.T (@Eref VarOrder.T (30666%num)) (@Eref VarOrder.T (65869%num)) (@Eref VarOrder.T (65868%num))) by vm_compute;reflexivity.
 pose q65867:=choose s 30666%num q65869 q65868.
 have V65867:good te s 65867%num 1 [::q65867]:=branch snap _ _ _ _ _ _ H65867 V65869 V65868.
 have H65861:hit 65861%num (@Emux VarOrder.T (@Eref VarOrder.T (30588%num)) (@Eref VarOrder.T (65867%num)) (@Eref VarOrder.T (65866%num))) by vm_compute;reflexivity.
 pose q65861:=choose s 30588%num q65867 q65866.
 have V65861:good te s 65861%num 1 [::q65861]:=branch snap _ _ _ _ _ _ H65861 V65867 V65866.
 have H65863:hit 65863%num (@Emux VarOrder.T (@Eref VarOrder.T (50272%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65861%num))) by vm_compute;reflexivity.
 pose q65863:=choose s 50272%num true q65861.
 have V65863:good te s 65863%num 1 [::q65863]:=EventReplaySelectors.first snap _ _ _ _ H65863 V65861.
 have H65865:hit 65865%num (@Emux VarOrder.T (@Eref VarOrder.T (28545%num)) (@Eref VarOrder.T (65863%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65865:=choose s 28545%num q65863 true.
 have V65865:good te s 65865%num 1 [::q65865]:=EventReplaySelectors.second snap _ _ _ _ H65865 V65863.
 have H65864:hit 65864%num (@Emux VarOrder.T (@Eref VarOrder.T (28538%num)) (@Eref VarOrder.T (65865%num)) (@Eref VarOrder.T (65863%num))) by vm_compute;reflexivity.
 pose q65864:=choose s 28538%num q65865 q65863.
 have V65864:good te s 65864%num 1 [::q65864]:=branch snap _ _ _ _ _ _ H65864 V65865 V65863.
 have H65862:hit 65862%num (@Emux VarOrder.T (@Eref VarOrder.T (28500%num)) (@Eref VarOrder.T (65864%num)) (@Eref VarOrder.T (65863%num))) by vm_compute;reflexivity.
 pose q65862:=choose s 28500%num q65864 q65863.
 have V65862:good te s 65862%num 1 [::q65862]:=branch snap _ _ _ _ _ _ H65862 V65864 V65863.
 have H65856:hit 65856%num (@Emux VarOrder.T (@Eref VarOrder.T (28418%num)) (@Eref VarOrder.T (65862%num)) (@Eref VarOrder.T (65861%num))) by vm_compute;reflexivity.
 pose q65856:=choose s 28418%num q65862 q65861.
 have V65856:good te s 65856%num 1 [::q65856]:=branch snap _ _ _ _ _ _ H65856 V65862 V65861.
 have H65858:hit 65858%num (@Emux VarOrder.T (@Eref VarOrder.T (50266%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65856%num))) by vm_compute;reflexivity.
 pose q65858:=choose s 50266%num true q65856.
 have V65858:good te s 65858%num 1 [::q65858]:=EventReplaySelectors.first snap _ _ _ _ H65858 V65856.
 have H65860:hit 65860%num (@Emux VarOrder.T (@Eref VarOrder.T (26375%num)) (@Eref VarOrder.T (65858%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65860:=choose s 26375%num q65858 true.
 have V65860:good te s 65860%num 1 [::q65860]:=EventReplaySelectors.second snap _ _ _ _ H65860 V65858.
 have H65859:hit 65859%num (@Emux VarOrder.T (@Eref VarOrder.T (26368%num)) (@Eref VarOrder.T (65860%num)) (@Eref VarOrder.T (65858%num))) by vm_compute;reflexivity.
 pose q65859:=choose s 26368%num q65860 q65858.
 have V65859:good te s 65859%num 1 [::q65859]:=branch snap _ _ _ _ _ _ H65859 V65860 V65858.
 have H65857:hit 65857%num (@Emux VarOrder.T (@Eref VarOrder.T (26329%num)) (@Eref VarOrder.T (65859%num)) (@Eref VarOrder.T (65858%num))) by vm_compute;reflexivity.
 pose q65857:=choose s 26329%num q65859 q65858.
 have V65857:good te s 65857%num 1 [::q65857]:=branch snap _ _ _ _ _ _ H65857 V65859 V65858.
 have H65852:hit 65852%num (@Emux VarOrder.T (@Eref VarOrder.T (26247%num)) (@Eref VarOrder.T (65857%num)) (@Eref VarOrder.T (65856%num))) by vm_compute;reflexivity.
 pose q65852:=choose s 26247%num q65857 q65856.
 have V65852:good te s 65852%num 1 [::q65852]:=branch snap _ _ _ _ _ _ H65852 V65857 V65856.
 have H65854:hit 65854%num (@Emux VarOrder.T (@Eref VarOrder.T (50260%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65852%num))) by vm_compute;reflexivity.
 pose q65854:=choose s 50260%num true q65852.
 have V65854:good te s 65854%num 1 [::q65854]:=EventReplaySelectors.first snap _ _ _ _ H65854 V65852.
 have H65855:hit 65855%num (@Emux VarOrder.T (@Eref VarOrder.T (24168%num)) (@Eref VarOrder.T (65854%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65855:=choose s 24168%num q65854 true.
 have V65855:good te s 65855%num 1 [::q65855]:=EventReplaySelectors.second snap _ _ _ _ H65855 V65854.
 have H65853:hit 65853%num (@Emux VarOrder.T (@Eref VarOrder.T (24129%num)) (@Eref VarOrder.T (65855%num)) (@Eref VarOrder.T (65854%num))) by vm_compute;reflexivity.
 pose q65853:=choose s 24129%num q65855 q65854.
 have V65853:good te s 65853%num 1 [::q65853]:=branch snap _ _ _ _ _ _ H65853 V65855 V65854.
 have H65847:hit 65847%num (@Emux VarOrder.T (@Eref VarOrder.T (24051%num)) (@Eref VarOrder.T (65853%num)) (@Eref VarOrder.T (65852%num))) by vm_compute;reflexivity.
 pose q65847:=choose s 24051%num q65853 q65852.
 have V65847:good te s 65847%num 1 [::q65847]:=branch snap _ _ _ _ _ _ H65847 V65853 V65852.
 have H65849:hit 65849%num (@Emux VarOrder.T (@Eref VarOrder.T (50255%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65847%num))) by vm_compute;reflexivity.
 pose q65849:=choose s 50255%num true q65847.
 have V65849:good te s 65849%num 1 [::q65849]:=EventReplaySelectors.first snap _ _ _ _ H65849 V65847.
 have H65851:hit 65851%num (@Emux VarOrder.T (@Eref VarOrder.T (22008%num)) (@Eref VarOrder.T (65849%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65851:=choose s 22008%num q65849 true.
 have V65851:good te s 65851%num 1 [::q65851]:=EventReplaySelectors.second snap _ _ _ _ H65851 V65849.
 have H65850:hit 65850%num (@Emux VarOrder.T (@Eref VarOrder.T (22003%num)) (@Eref VarOrder.T (65851%num)) (@Eref VarOrder.T (65849%num))) by vm_compute;reflexivity.
 pose q65850:=choose s 22003%num q65851 q65849.
 have V65850:good te s 65850%num 1 [::q65850]:=branch snap _ _ _ _ _ _ H65850 V65851 V65849.
 have H65848:hit 65848%num (@Emux VarOrder.T (@Eref VarOrder.T (21965%num)) (@Eref VarOrder.T (65850%num)) (@Eref VarOrder.T (65849%num))) by vm_compute;reflexivity.
 pose q65848:=choose s 21965%num q65850 q65849.
 have V65848:good te s 65848%num 1 [::q65848]:=branch snap _ _ _ _ _ _ H65848 V65850 V65849.
 have H65842:hit 65842%num (@Emux VarOrder.T (@Eref VarOrder.T (21887%num)) (@Eref VarOrder.T (65848%num)) (@Eref VarOrder.T (65847%num))) by vm_compute;reflexivity.
 pose q65842:=choose s 21887%num q65848 q65847.
 have V65842:good te s 65842%num 1 [::q65842]:=branch snap _ _ _ _ _ _ H65842 V65848 V65847.
 have H65844:hit 65844%num (@Emux VarOrder.T (@Eref VarOrder.T (50249%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65842%num))) by vm_compute;reflexivity.
 pose q65844:=choose s 50249%num true q65842.
 have V65844:good te s 65844%num 1 [::q65844]:=EventReplaySelectors.first snap _ _ _ _ H65844 V65842.
 have H65846:hit 65846%num (@Emux VarOrder.T (@Eref VarOrder.T (19676%num)) (@Eref VarOrder.T (65844%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65846:=choose s 19676%num q65844 true.
 have V65846:good te s 65846%num 1 [::q65846]:=EventReplaySelectors.second snap _ _ _ _ H65846 V65844.
 have H65845:hit 65845%num (@Emux VarOrder.T (@Eref VarOrder.T (19670%num)) (@Eref VarOrder.T (65846%num)) (@Eref VarOrder.T (65844%num))) by vm_compute;reflexivity.
 pose q65845:=choose s 19670%num q65846 q65844.
 have V65845:good te s 65845%num 1 [::q65845]:=branch snap _ _ _ _ _ _ H65845 V65846 V65844.
 have H65843:hit 65843%num (@Emux VarOrder.T (@Eref VarOrder.T (19631%num)) (@Eref VarOrder.T (65845%num)) (@Eref VarOrder.T (65844%num))) by vm_compute;reflexivity.
 pose q65843:=choose s 19631%num q65845 q65844.
 have V65843:good te s 65843%num 1 [::q65843]:=branch snap _ _ _ _ _ _ H65843 V65845 V65844.
 have H65841:hit 65841%num (@Emux VarOrder.T (@Eref VarOrder.T (19553%num)) (@Eref VarOrder.T (65843%num)) (@Eref VarOrder.T (65842%num))) by vm_compute;reflexivity.
 pose q65841:=choose s 19553%num q65843 q65842.
 have V65841:good te s 65841%num 1 [::q65841]:=branch snap _ _ _ _ _ _ H65841 V65843 V65842.
 have H65840:hit 65840%num (@Emux VarOrder.T (@Eref VarOrder.T (50243%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65841%num))) by vm_compute;reflexivity.
 pose q65840:=choose s 50243%num true q65841.
 have V65840:good te s 65840%num 1 [::q65840]:=EventReplaySelectors.first snap _ _ _ _ H65840 V65841.
 have H65838:hit 65838%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (65840%num)) (@Eref VarOrder.T (65839%num))) by vm_compute;reflexivity.
 pose q65838:=choose s 11610%num q65840 q65839.
 have V65838:good te s 65838%num 1 [::q65838]:=branch snap _ _ _ _ _ _ H65838 V65840 V65839.
 have H65837:hit 65837%num (@Eref VarOrder.T (65838%num)) by vm_compute;reflexivity.
 pose q65837:=q65838.
 have V65837:good te s 65837%num 1 [::q65837]:=alias snap _ _ _ _ H65837 V65838.
 exact (proj1 (proj2 V65837)).
Qed.
Lemma breakpoint_source:Store.acc 65822%num s=[::breakpoint s].
Proof.
 have H65824:hit 65824%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q65824:=false.
 have V65824:good te s 65824%num 1 [::q65824]:=EventReplaySelectors.zero snap _ H65824 .
 have H65826:hit 65826%num (@Emux VarOrder.T (@Eref VarOrder.T (59878%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65824%num))) by vm_compute;reflexivity.
 pose q65826:=choose s 59878%num true q65824.
 have V65826:good te s 65826%num 1 [::q65826]:=EventReplaySelectors.first snap _ _ _ _ H65826 V65824.
 have H65825:hit 65825%num (@Emux VarOrder.T (@Eref VarOrder.T (53958%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65826%num))) by vm_compute;reflexivity.
 pose q65825:=choose s 53958%num true q65826.
 have V65825:good te s 65825%num 1 [::q65825]:=EventReplaySelectors.first snap _ _ _ _ H65825 V65826.
 have H65823:hit 65823%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (65825%num)) (@Eref VarOrder.T (65824%num))) by vm_compute;reflexivity.
 pose q65823:=choose s 11610%num q65825 q65824.
 have V65823:good te s 65823%num 1 [::q65823]:=branch snap _ _ _ _ _ _ H65823 V65825 V65824.
 have H65822:hit 65822%num (@Eref VarOrder.T (65823%num)) by vm_compute;reflexivity.
 pose q65822:=q65823.
 have V65822:good te s 65822%num 1 [::q65822]:=alias snap _ _ _ _ H65822 V65823.
 exact (proj1 (proj2 V65822)).
Qed.
Lemma load_alignment_source:Store.acc 70649%num s=[::load_alignment s].
Proof.
 have H70651:hit 70651%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70651:=false.
 have V70651:good te s 70651%num 1 [::q70651]:=EventReplaySelectors.zero snap _ H70651 .
 have H70673:hit 70673%num (@Emux VarOrder.T (@Eref VarOrder.T (64879%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70651%num))) by vm_compute;reflexivity.
 pose q70673:=choose s 64879%num true q70651.
 have V70673:good te s 70673%num 1 [::q70673]:=EventReplaySelectors.first snap _ _ _ _ H70673 V70651.
 have H70671:hit 70671%num (@Emux VarOrder.T (@Eref VarOrder.T (64497%num)) (@Eref VarOrder.T (70673%num)) (@Eref VarOrder.T (70651%num))) by vm_compute;reflexivity.
 pose q70671:=choose s 64497%num q70673 q70651.
 have V70671:good te s 70671%num 1 [::q70671]:=branch snap _ _ _ _ _ _ H70671 V70673 V70651.
 have H70672:hit 70672%num (@Emux VarOrder.T (@Eref VarOrder.T (64492%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70671%num))) by vm_compute;reflexivity.
 pose q70672:=choose s 64492%num true q70671.
 have V70672:good te s 70672%num 1 [::q70672]:=EventReplaySelectors.first snap _ _ _ _ H70672 V70671.
 have H70669:hit 70669%num (@Emux VarOrder.T (@Eref VarOrder.T (64094%num)) (@Eref VarOrder.T (70672%num)) (@Eref VarOrder.T (70671%num))) by vm_compute;reflexivity.
 pose q70669:=choose s 64094%num q70672 q70671.
 have V70669:good te s 70669%num 1 [::q70669]:=branch snap _ _ _ _ _ _ H70669 V70672 V70671.
 have H70670:hit 70670%num (@Emux VarOrder.T (@Eref VarOrder.T (64089%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70669%num))) by vm_compute;reflexivity.
 pose q70670:=choose s 64089%num true q70669.
 have V70670:good te s 70670%num 1 [::q70670]:=EventReplaySelectors.first snap _ _ _ _ H70670 V70669.
 have H70667:hit 70667%num (@Emux VarOrder.T (@Eref VarOrder.T (63691%num)) (@Eref VarOrder.T (70670%num)) (@Eref VarOrder.T (70669%num))) by vm_compute;reflexivity.
 pose q70667:=choose s 63691%num q70670 q70669.
 have V70667:good te s 70667%num 1 [::q70667]:=branch snap _ _ _ _ _ _ H70667 V70670 V70669.
 have H70668:hit 70668%num (@Emux VarOrder.T (@Eref VarOrder.T (63686%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70667%num))) by vm_compute;reflexivity.
 pose q70668:=choose s 63686%num true q70667.
 have V70668:good te s 70668%num 1 [::q70668]:=EventReplaySelectors.first snap _ _ _ _ H70668 V70667.
 have H70665:hit 70665%num (@Emux VarOrder.T (@Eref VarOrder.T (63291%num)) (@Eref VarOrder.T (70668%num)) (@Eref VarOrder.T (70667%num))) by vm_compute;reflexivity.
 pose q70665:=choose s 63291%num q70668 q70667.
 have V70665:good te s 70665%num 1 [::q70665]:=branch snap _ _ _ _ _ _ H70665 V70668 V70667.
 have H70666:hit 70666%num (@Emux VarOrder.T (@Eref VarOrder.T (63286%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70665%num))) by vm_compute;reflexivity.
 pose q70666:=choose s 63286%num true q70665.
 have V70666:good te s 70666%num 1 [::q70666]:=EventReplaySelectors.first snap _ _ _ _ H70666 V70665.
 have H70663:hit 70663%num (@Emux VarOrder.T (@Eref VarOrder.T (62891%num)) (@Eref VarOrder.T (70666%num)) (@Eref VarOrder.T (70665%num))) by vm_compute;reflexivity.
 pose q70663:=choose s 62891%num q70666 q70665.
 have V70663:good te s 70663%num 1 [::q70663]:=branch snap _ _ _ _ _ _ H70663 V70666 V70665.
 have H70664:hit 70664%num (@Emux VarOrder.T (@Eref VarOrder.T (59874%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70663%num))) by vm_compute;reflexivity.
 pose q70664:=choose s 59874%num true q70663.
 have V70664:good te s 70664%num 1 [::q70664]:=EventReplaySelectors.first snap _ _ _ _ H70664 V70663.
 have H70661:hit 70661%num (@Emux VarOrder.T (@Eref VarOrder.T (59479%num)) (@Eref VarOrder.T (70664%num)) (@Eref VarOrder.T (70663%num))) by vm_compute;reflexivity.
 pose q70661:=choose s 59479%num q70664 q70663.
 have V70661:good te s 70661%num 1 [::q70661]:=branch snap _ _ _ _ _ _ H70661 V70664 V70663.
 have H70662:hit 70662%num (@Emux VarOrder.T (@Eref VarOrder.T (59474%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70661%num))) by vm_compute;reflexivity.
 pose q70662:=choose s 59474%num true q70661.
 have V70662:good te s 70662%num 1 [::q70662]:=EventReplaySelectors.first snap _ _ _ _ H70662 V70661.
 have H70659:hit 70659%num (@Emux VarOrder.T (@Eref VarOrder.T (59078%num)) (@Eref VarOrder.T (70662%num)) (@Eref VarOrder.T (70661%num))) by vm_compute;reflexivity.
 pose q70659:=choose s 59078%num q70662 q70661.
 have V70659:good te s 70659%num 1 [::q70659]:=branch snap _ _ _ _ _ _ H70659 V70662 V70661.
 have H70660:hit 70660%num (@Emux VarOrder.T (@Eref VarOrder.T (57708%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70659%num))) by vm_compute;reflexivity.
 pose q70660:=choose s 57708%num true q70659.
 have V70660:good te s 70660%num 1 [::q70660]:=EventReplaySelectors.first snap _ _ _ _ H70660 V70659.
 have H70657:hit 70657%num (@Emux VarOrder.T (@Eref VarOrder.T (57309%num)) (@Eref VarOrder.T (70660%num)) (@Eref VarOrder.T (70659%num))) by vm_compute;reflexivity.
 pose q70657:=choose s 57309%num q70660 q70659.
 have V70657:good te s 70657%num 1 [::q70657]:=branch snap _ _ _ _ _ _ H70657 V70660 V70659.
 have H70658:hit 70658%num (@Emux VarOrder.T (@Eref VarOrder.T (57036%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70657%num))) by vm_compute;reflexivity.
 pose q70658:=choose s 57036%num true q70657.
 have V70658:good te s 70658%num 1 [::q70658]:=EventReplaySelectors.first snap _ _ _ _ H70658 V70657.
 have H70655:hit 70655%num (@Emux VarOrder.T (@Eref VarOrder.T (56615%num)) (@Eref VarOrder.T (70658%num)) (@Eref VarOrder.T (70657%num))) by vm_compute;reflexivity.
 pose q70655:=choose s 56615%num q70658 q70657.
 have V70655:good te s 70655%num 1 [::q70655]:=branch snap _ _ _ _ _ _ H70655 V70658 V70657.
 have H70656:hit 70656%num (@Emux VarOrder.T (@Eref VarOrder.T (53952%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70655%num))) by vm_compute;reflexivity.
 pose q70656:=choose s 53952%num true q70655.
 have V70656:good te s 70656%num 1 [::q70656]:=EventReplaySelectors.first snap _ _ _ _ H70656 V70655.
 have H70653:hit 70653%num (@Emux VarOrder.T (@Eref VarOrder.T (53552%num)) (@Eref VarOrder.T (70656%num)) (@Eref VarOrder.T (70655%num))) by vm_compute;reflexivity.
 pose q70653:=choose s 53552%num q70656 q70655.
 have V70653:good te s 70653%num 1 [::q70653]:=branch snap _ _ _ _ _ _ H70653 V70656 V70655.
 have H70654:hit 70654%num (@Emux VarOrder.T (@Eref VarOrder.T (53279%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70653%num))) by vm_compute;reflexivity.
 pose q70654:=choose s 53279%num true q70653.
 have V70654:good te s 70654%num 1 [::q70654]:=EventReplaySelectors.first snap _ _ _ _ H70654 V70653.
 have H70652:hit 70652%num (@Emux VarOrder.T (@Eref VarOrder.T (52876%num)) (@Eref VarOrder.T (70654%num)) (@Eref VarOrder.T (70653%num))) by vm_compute;reflexivity.
 pose q70652:=choose s 52876%num q70654 q70653.
 have V70652:good te s 70652%num 1 [::q70652]:=branch snap _ _ _ _ _ _ H70652 V70654 V70653.
 have H70650:hit 70650%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70652%num)) (@Eref VarOrder.T (70651%num))) by vm_compute;reflexivity.
 pose q70650:=choose s 11610%num q70652 q70651.
 have V70650:good te s 70650%num 1 [::q70650]:=branch snap _ _ _ _ _ _ H70650 V70652 V70651.
 have H70649:hit 70649%num (@Eref VarOrder.T (70650%num)) by vm_compute;reflexivity.
 pose q70649:=q70650.
 have V70649:good te s 70649%num 1 [::q70649]:=alias snap _ _ _ _ H70649 V70650.
 exact (proj1 (proj2 V70649)).
Qed.
Lemma store_alignment_source:Store.acc 70629%num s=[::store_alignment s].
Proof.
 have H70631:hit 70631%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70631:=false.
 have V70631:good te s 70631%num 1 [::q70631]:=EventReplaySelectors.zero snap _ H70631 .
 have H70647:hit 70647%num (@Emux VarOrder.T (@Eref VarOrder.T (62886%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70631%num))) by vm_compute;reflexivity.
 pose q70647:=choose s 62886%num true q70631.
 have V70647:good te s 70647%num 1 [::q70647]:=EventReplaySelectors.first snap _ _ _ _ H70647 V70631.
 have H70645:hit 70645%num (@Emux VarOrder.T (@Eref VarOrder.T (62631%num)) (@Eref VarOrder.T (70647%num)) (@Eref VarOrder.T (70631%num))) by vm_compute;reflexivity.
 pose q70645:=choose s 62631%num q70647 q70631.
 have V70645:good te s 70645%num 1 [::q70645]:=branch snap _ _ _ _ _ _ H70645 V70647 V70631.
 have H70646:hit 70646%num (@Emux VarOrder.T (@Eref VarOrder.T (62627%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70645%num))) by vm_compute;reflexivity.
 pose q70646:=choose s 62627%num true q70645.
 have V70646:good te s 70646%num 1 [::q70646]:=EventReplaySelectors.first snap _ _ _ _ H70646 V70645.
 have H70643:hit 70643%num (@Emux VarOrder.T (@Eref VarOrder.T (62369%num)) (@Eref VarOrder.T (70646%num)) (@Eref VarOrder.T (70645%num))) by vm_compute;reflexivity.
 pose q70643:=choose s 62369%num q70646 q70645.
 have V70643:good te s 70643%num 1 [::q70643]:=branch snap _ _ _ _ _ _ H70643 V70646 V70645.
 have H70644:hit 70644%num (@Emux VarOrder.T (@Eref VarOrder.T (62364%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70643%num))) by vm_compute;reflexivity.
 pose q70644:=choose s 62364%num true q70643.
 have V70644:good te s 70644%num 1 [::q70644]:=EventReplaySelectors.first snap _ _ _ _ H70644 V70643.
 have H70641:hit 70641%num (@Emux VarOrder.T (@Eref VarOrder.T (62106%num)) (@Eref VarOrder.T (70644%num)) (@Eref VarOrder.T (70643%num))) by vm_compute;reflexivity.
 pose q70641:=choose s 62106%num q70644 q70643.
 have V70641:good te s 70641%num 1 [::q70641]:=branch snap _ _ _ _ _ _ H70641 V70644 V70643.
 have H70642:hit 70642%num (@Emux VarOrder.T (@Eref VarOrder.T (59073%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70641%num))) by vm_compute;reflexivity.
 pose q70642:=choose s 59073%num true q70641.
 have V70642:good te s 70642%num 1 [::q70642]:=EventReplaySelectors.first snap _ _ _ _ H70642 V70641.
 have H70639:hit 70639%num (@Emux VarOrder.T (@Eref VarOrder.T (58815%num)) (@Eref VarOrder.T (70642%num)) (@Eref VarOrder.T (70641%num))) by vm_compute;reflexivity.
 pose q70639:=choose s 58815%num q70642 q70641.
 have V70639:good te s 70639%num 1 [::q70639]:=branch snap _ _ _ _ _ _ H70639 V70642 V70641.
 have H70640:hit 70640%num (@Emux VarOrder.T (@Eref VarOrder.T (57303%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70639%num))) by vm_compute;reflexivity.
 pose q70640:=choose s 57303%num true q70639.
 have V70640:good te s 70640%num 1 [::q70640]:=EventReplaySelectors.first snap _ _ _ _ H70640 V70639.
 have H70637:hit 70637%num (@Emux VarOrder.T (@Eref VarOrder.T (57044%num)) (@Eref VarOrder.T (70640%num)) (@Eref VarOrder.T (70639%num))) by vm_compute;reflexivity.
 pose q70637:=choose s 57044%num q70640 q70639.
 have V70637:good te s 70637%num 1 [::q70637]:=branch snap _ _ _ _ _ _ H70637 V70640 V70639.
 have H70638:hit 70638%num (@Emux VarOrder.T (@Eref VarOrder.T (56583%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70637%num))) by vm_compute;reflexivity.
 pose q70638:=choose s 56583%num true q70637.
 have V70638:good te s 70638%num 1 [::q70638]:=EventReplaySelectors.first snap _ _ _ _ H70638 V70637.
 have H70635:hit 70635%num (@Emux VarOrder.T (@Eref VarOrder.T (56287%num)) (@Eref VarOrder.T (70638%num)) (@Eref VarOrder.T (70637%num))) by vm_compute;reflexivity.
 pose q70635:=choose s 56287%num q70638 q70637.
 have V70635:good te s 70635%num 1 [::q70635]:=branch snap _ _ _ _ _ _ H70635 V70638 V70637.
 have H70636:hit 70636%num (@Emux VarOrder.T (@Eref VarOrder.T (53546%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70635%num))) by vm_compute;reflexivity.
 pose q70636:=choose s 53546%num true q70635.
 have V70636:good te s 70636%num 1 [::q70636]:=EventReplaySelectors.first snap _ _ _ _ H70636 V70635.
 have H70633:hit 70633%num (@Emux VarOrder.T (@Eref VarOrder.T (53286%num)) (@Eref VarOrder.T (70636%num)) (@Eref VarOrder.T (70635%num))) by vm_compute;reflexivity.
 pose q70633:=choose s 53286%num q70636 q70635.
 have V70633:good te s 70633%num 1 [::q70633]:=branch snap _ _ _ _ _ _ H70633 V70636 V70635.
 have H70634:hit 70634%num (@Emux VarOrder.T (@Eref VarOrder.T (52869%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70633%num))) by vm_compute;reflexivity.
 pose q70634:=choose s 52869%num true q70633.
 have V70634:good te s 70634%num 1 [::q70634]:=EventReplaySelectors.first snap _ _ _ _ H70634 V70633.
 have H70632:hit 70632%num (@Emux VarOrder.T (@Eref VarOrder.T (52573%num)) (@Eref VarOrder.T (70634%num)) (@Eref VarOrder.T (70633%num))) by vm_compute;reflexivity.
 pose q70632:=choose s 52573%num q70634 q70633.
 have V70632:good te s 70632%num 1 [::q70632]:=branch snap _ _ _ _ _ _ H70632 V70634 V70633.
 have H70630:hit 70630%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70632%num)) (@Eref VarOrder.T (70631%num))) by vm_compute;reflexivity.
 pose q70630:=choose s 11610%num q70632 q70631.
 have V70630:good te s 70630%num 1 [::q70630]:=branch snap _ _ _ _ _ _ H70630 V70632 V70631.
 have H70629:hit 70629%num (@Eref VarOrder.T (70630%num)) by vm_compute;reflexivity.
 pose q70629:=q70630.
 have V70629:good te s 70629%num 1 [::q70629]:=alias snap _ _ _ _ H70629 V70630.
 exact (proj1 (proj2 V70629)).
Qed.
Lemma ecall_u_source:Store.acc 70621%num s=[::ecall_u s].
Proof.
 have H70623:hit 70623%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70623:=false.
 have V70623:good te s 70623%num 1 [::q70623]:=EventReplaySelectors.zero snap _ H70623 .
 have H70627:hit 70627%num (@Emux VarOrder.T (@Eref VarOrder.T (59896%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70623%num))) by vm_compute;reflexivity.
 pose q70627:=choose s 59896%num true q70623.
 have V70627:good te s 70627%num 1 [::q70627]:=EventReplaySelectors.first snap _ _ _ _ H70627 V70623.
 have H70626:hit 70626%num (@Emux VarOrder.T (@Eref VarOrder.T (59895%num)) (@Eref VarOrder.T (70623%num)) (@Eref VarOrder.T (70627%num))) by vm_compute;reflexivity.
 pose q70626:=choose s 59895%num q70623 q70627.
 have V70626:good te s 70626%num 1 [::q70626]:=branch snap _ _ _ _ _ _ H70626 V70623 V70627.
 have H70625:hit 70625%num (@Emux VarOrder.T (@Eref VarOrder.T (59893%num)) (@Eref VarOrder.T (70623%num)) (@Eref VarOrder.T (70626%num))) by vm_compute;reflexivity.
 pose q70625:=choose s 59893%num q70623 q70626.
 have V70625:good te s 70625%num 1 [::q70625]:=branch snap _ _ _ _ _ _ H70625 V70623 V70626.
 have H70624:hit 70624%num (@Emux VarOrder.T (@Eref VarOrder.T (59887%num)) (@Eref VarOrder.T (70625%num)) (@Eref VarOrder.T (70623%num))) by vm_compute;reflexivity.
 pose q70624:=choose s 59887%num q70625 q70623.
 have V70624:good te s 70624%num 1 [::q70624]:=branch snap _ _ _ _ _ _ H70624 V70625 V70623.
 have H70622:hit 70622%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70624%num)) (@Eref VarOrder.T (70623%num))) by vm_compute;reflexivity.
 pose q70622:=choose s 11610%num q70624 q70623.
 have V70622:good te s 70622%num 1 [::q70622]:=branch snap _ _ _ _ _ _ H70622 V70624 V70623.
 have H70621:hit 70621%num (@Eref VarOrder.T (70622%num)) by vm_compute;reflexivity.
 pose q70621:=q70622.
 have V70621:good te s 70621%num 1 [::q70621]:=alias snap _ _ _ _ H70621 V70622.
 exact (proj1 (proj2 V70621)).
Qed.
Lemma ecall_s_source:Store.acc 70614%num s=[::ecall_s s].
Proof.
 have H70616:hit 70616%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70616:=false.
 have V70616:good te s 70616%num 1 [::q70616]:=EventReplaySelectors.zero snap _ H70616 .
 have H70619:hit 70619%num (@Emux VarOrder.T (@Eref VarOrder.T (59895%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70616%num))) by vm_compute;reflexivity.
 pose q70619:=choose s 59895%num true q70616.
 have V70619:good te s 70619%num 1 [::q70619]:=EventReplaySelectors.first snap _ _ _ _ H70619 V70616.
 have H70618:hit 70618%num (@Emux VarOrder.T (@Eref VarOrder.T (59893%num)) (@Eref VarOrder.T (70616%num)) (@Eref VarOrder.T (70619%num))) by vm_compute;reflexivity.
 pose q70618:=choose s 59893%num q70616 q70619.
 have V70618:good te s 70618%num 1 [::q70618]:=branch snap _ _ _ _ _ _ H70618 V70616 V70619.
 have H70617:hit 70617%num (@Emux VarOrder.T (@Eref VarOrder.T (59887%num)) (@Eref VarOrder.T (70618%num)) (@Eref VarOrder.T (70616%num))) by vm_compute;reflexivity.
 pose q70617:=choose s 59887%num q70618 q70616.
 have V70617:good te s 70617%num 1 [::q70617]:=branch snap _ _ _ _ _ _ H70617 V70618 V70616.
 have H70615:hit 70615%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70617%num)) (@Eref VarOrder.T (70616%num))) by vm_compute;reflexivity.
 pose q70615:=choose s 11610%num q70617 q70616.
 have V70615:good te s 70615%num 1 [::q70615]:=branch snap _ _ _ _ _ _ H70615 V70617 V70616.
 have H70614:hit 70614%num (@Eref VarOrder.T (70615%num)) by vm_compute;reflexivity.
 pose q70614:=q70615.
 have V70614:good te s 70614%num 1 [::q70614]:=alias snap _ _ _ _ H70614 V70615.
 exact (proj1 (proj2 V70614)).
Qed.
Lemma ecall_m_source:Store.acc 70608%num s=[::ecall_m s].
Proof.
 have H70610:hit 70610%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70610:=false.
 have V70610:good te s 70610%num 1 [::q70610]:=EventReplaySelectors.zero snap _ H70610 .
 have H70612:hit 70612%num (@Emux VarOrder.T (@Eref VarOrder.T (59893%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (70610%num))) by vm_compute;reflexivity.
 pose q70612:=choose s 59893%num true q70610.
 have V70612:good te s 70612%num 1 [::q70612]:=EventReplaySelectors.first snap _ _ _ _ H70612 V70610.
 have H70611:hit 70611%num (@Emux VarOrder.T (@Eref VarOrder.T (59887%num)) (@Eref VarOrder.T (70612%num)) (@Eref VarOrder.T (70610%num))) by vm_compute;reflexivity.
 pose q70611:=choose s 59887%num q70612 q70610.
 have V70611:good te s 70611%num 1 [::q70611]:=branch snap _ _ _ _ _ _ H70611 V70612 V70610.
 have H70609:hit 70609%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70611%num)) (@Eref VarOrder.T (70610%num))) by vm_compute;reflexivity.
 pose q70609:=choose s 11610%num q70611 q70610.
 have V70609:good te s 70609%num 1 [::q70609]:=branch snap _ _ _ _ _ _ H70609 V70611 V70610.
 have H70608:hit 70608%num (@Eref VarOrder.T (70609%num)) by vm_compute;reflexivity.
 pose q70608:=q70609.
 have V70608:good te s 70608%num 1 [::q70608]:=alias snap _ _ _ _ H70608 V70609.
 exact (proj1 (proj2 V70608)).
Qed.
Lemma fetch_page_source:Store.acc 65828%num s=[::fetch_page s].
Proof.
 have H65830:hit 65830%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q65830:=false.
 have V65830:good te s 65830%num 1 [::q65830]:=EventReplaySelectors.zero snap _ H65830 .
 have H65832:hit 65832%num (@Emux VarOrder.T (@Eref VarOrder.T (65739%num)) (@Eref VarOrder.T (65830%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q65832:=choose s 65739%num q65830 true.
 have V65832:good te s 65832%num 1 [::q65832]:=EventReplaySelectors.second snap _ _ _ _ H65832 V65830.
 have H65831:hit 65831%num (@Emux VarOrder.T (@Eref VarOrder.T (65728%num)) (@Eref VarOrder.T (65832%num)) (@Eref VarOrder.T (65830%num))) by vm_compute;reflexivity.
 pose q65831:=choose s 65728%num q65832 q65830.
 have V65831:good te s 65831%num 1 [::q65831]:=branch snap _ _ _ _ _ _ H65831 V65832 V65830.
 have H65829:hit 65829%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (65831%num)) (@Eref VarOrder.T (65830%num))) by vm_compute;reflexivity.
 pose q65829:=choose s 11610%num q65831 q65830.
 have V65829:good te s 65829%num 1 [::q65829]:=branch snap _ _ _ _ _ _ H65829 V65831 V65830.
 have H65828:hit 65828%num (@Eref VarOrder.T (65829%num)) by vm_compute;reflexivity.
 pose q65828:=q65829.
 have V65828:good te s 65828%num 1 [::q65828]:=alias snap _ _ _ _ H65828 V65829.
 exact (proj1 (proj2 V65828)).
Qed.
Lemma load_page_source:Store.acc 72336%num s=[::load_page s].
Proof.
 have H72338:hit 72338%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q72338:=false.
 have V72338:good te s 72338%num 1 [::q72338]:=EventReplaySelectors.zero snap _ H72338 .
 have H72371:hit 72371%num (@Emux VarOrder.T (@Eref VarOrder.T (64695%num)) (@Eref VarOrder.T (72338%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72371:=choose s 64695%num q72338 true.
 have V72371:good te s 72371%num 1 [::q72371]:=EventReplaySelectors.second snap _ _ _ _ H72371 V72338.
 have H72370:hit 72370%num (@Emux VarOrder.T (@Eref VarOrder.T (64678%num)) (@Eref VarOrder.T (72371%num)) (@Eref VarOrder.T (72338%num))) by vm_compute;reflexivity.
 pose q72370:=choose s 64678%num q72371 q72338.
 have V72370:good te s 72370%num 1 [::q72370]:=branch snap _ _ _ _ _ _ H72370 V72371 V72338.
 have H72367:hit 72367%num (@Emux VarOrder.T (@Eref VarOrder.T (64497%num)) (@Eref VarOrder.T (72370%num)) (@Eref VarOrder.T (72338%num))) by vm_compute;reflexivity.
 pose q72367:=choose s 64497%num q72370 q72338.
 have V72367:good te s 72367%num 1 [::q72367]:=branch snap _ _ _ _ _ _ H72367 V72370 V72338.
 have H72369:hit 72369%num (@Emux VarOrder.T (@Eref VarOrder.T (64308%num)) (@Eref VarOrder.T (72367%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72369:=choose s 64308%num q72367 true.
 have V72369:good te s 72369%num 1 [::q72369]:=EventReplaySelectors.second snap _ _ _ _ H72369 V72367.
 have H72368:hit 72368%num (@Emux VarOrder.T (@Eref VarOrder.T (64291%num)) (@Eref VarOrder.T (72369%num)) (@Eref VarOrder.T (72367%num))) by vm_compute;reflexivity.
 pose q72368:=choose s 64291%num q72369 q72367.
 have V72368:good te s 72368%num 1 [::q72368]:=branch snap _ _ _ _ _ _ H72368 V72369 V72367.
 have H72364:hit 72364%num (@Emux VarOrder.T (@Eref VarOrder.T (64094%num)) (@Eref VarOrder.T (72368%num)) (@Eref VarOrder.T (72367%num))) by vm_compute;reflexivity.
 pose q72364:=choose s 64094%num q72368 q72367.
 have V72364:good te s 72364%num 1 [::q72364]:=branch snap _ _ _ _ _ _ H72364 V72368 V72367.
 have H72366:hit 72366%num (@Emux VarOrder.T (@Eref VarOrder.T (63905%num)) (@Eref VarOrder.T (72364%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72366:=choose s 63905%num q72364 true.
 have V72366:good te s 72366%num 1 [::q72366]:=EventReplaySelectors.second snap _ _ _ _ H72366 V72364.
 have H72365:hit 72365%num (@Emux VarOrder.T (@Eref VarOrder.T (63888%num)) (@Eref VarOrder.T (72366%num)) (@Eref VarOrder.T (72364%num))) by vm_compute;reflexivity.
 pose q72365:=choose s 63888%num q72366 q72364.
 have V72365:good te s 72365%num 1 [::q72365]:=branch snap _ _ _ _ _ _ H72365 V72366 V72364.
 have H72361:hit 72361%num (@Emux VarOrder.T (@Eref VarOrder.T (63691%num)) (@Eref VarOrder.T (72365%num)) (@Eref VarOrder.T (72364%num))) by vm_compute;reflexivity.
 pose q72361:=choose s 63691%num q72365 q72364.
 have V72361:good te s 72361%num 1 [::q72361]:=branch snap _ _ _ _ _ _ H72361 V72365 V72364.
 have H72363:hit 72363%num (@Emux VarOrder.T (@Eref VarOrder.T (63502%num)) (@Eref VarOrder.T (72361%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72363:=choose s 63502%num q72361 true.
 have V72363:good te s 72363%num 1 [::q72363]:=EventReplaySelectors.second snap _ _ _ _ H72363 V72361.
 have H72362:hit 72362%num (@Emux VarOrder.T (@Eref VarOrder.T (63485%num)) (@Eref VarOrder.T (72363%num)) (@Eref VarOrder.T (72361%num))) by vm_compute;reflexivity.
 pose q72362:=choose s 63485%num q72363 q72361.
 have V72362:good te s 72362%num 1 [::q72362]:=branch snap _ _ _ _ _ _ H72362 V72363 V72361.
 have H72358:hit 72358%num (@Emux VarOrder.T (@Eref VarOrder.T (63291%num)) (@Eref VarOrder.T (72362%num)) (@Eref VarOrder.T (72361%num))) by vm_compute;reflexivity.
 pose q72358:=choose s 63291%num q72362 q72361.
 have V72358:good te s 72358%num 1 [::q72358]:=branch snap _ _ _ _ _ _ H72358 V72362 V72361.
 have H72360:hit 72360%num (@Emux VarOrder.T (@Eref VarOrder.T (63102%num)) (@Eref VarOrder.T (72358%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72360:=choose s 63102%num q72358 true.
 have V72360:good te s 72360%num 1 [::q72360]:=EventReplaySelectors.second snap _ _ _ _ H72360 V72358.
 have H72359:hit 72359%num (@Emux VarOrder.T (@Eref VarOrder.T (63085%num)) (@Eref VarOrder.T (72360%num)) (@Eref VarOrder.T (72358%num))) by vm_compute;reflexivity.
 pose q72359:=choose s 63085%num q72360 q72358.
 have V72359:good te s 72359%num 1 [::q72359]:=branch snap _ _ _ _ _ _ H72359 V72360 V72358.
 have H72355:hit 72355%num (@Emux VarOrder.T (@Eref VarOrder.T (62891%num)) (@Eref VarOrder.T (72359%num)) (@Eref VarOrder.T (72358%num))) by vm_compute;reflexivity.
 pose q72355:=choose s 62891%num q72359 q72358.
 have V72355:good te s 72355%num 1 [::q72355]:=branch snap _ _ _ _ _ _ H72355 V72359 V72358.
 have H72357:hit 72357%num (@Emux VarOrder.T (@Eref VarOrder.T (59690%num)) (@Eref VarOrder.T (72355%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72357:=choose s 59690%num q72355 true.
 have V72357:good te s 72357%num 1 [::q72357]:=EventReplaySelectors.second snap _ _ _ _ H72357 V72355.
 have H72356:hit 72356%num (@Emux VarOrder.T (@Eref VarOrder.T (59673%num)) (@Eref VarOrder.T (72357%num)) (@Eref VarOrder.T (72355%num))) by vm_compute;reflexivity.
 pose q72356:=choose s 59673%num q72357 q72355.
 have V72356:good te s 72356%num 1 [::q72356]:=branch snap _ _ _ _ _ _ H72356 V72357 V72355.
 have H72352:hit 72352%num (@Emux VarOrder.T (@Eref VarOrder.T (59479%num)) (@Eref VarOrder.T (72356%num)) (@Eref VarOrder.T (72355%num))) by vm_compute;reflexivity.
 pose q72352:=choose s 59479%num q72356 q72355.
 have V72352:good te s 72352%num 1 [::q72352]:=branch snap _ _ _ _ _ _ H72352 V72356 V72355.
 have H72354:hit 72354%num (@Emux VarOrder.T (@Eref VarOrder.T (59290%num)) (@Eref VarOrder.T (72352%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72354:=choose s 59290%num q72352 true.
 have V72354:good te s 72354%num 1 [::q72354]:=EventReplaySelectors.second snap _ _ _ _ H72354 V72352.
 have H72353:hit 72353%num (@Emux VarOrder.T (@Eref VarOrder.T (59273%num)) (@Eref VarOrder.T (72354%num)) (@Eref VarOrder.T (72352%num))) by vm_compute;reflexivity.
 pose q72353:=choose s 59273%num q72354 q72352.
 have V72353:good te s 72353%num 1 [::q72353]:=branch snap _ _ _ _ _ _ H72353 V72354 V72352.
 have H72349:hit 72349%num (@Emux VarOrder.T (@Eref VarOrder.T (59078%num)) (@Eref VarOrder.T (72353%num)) (@Eref VarOrder.T (72352%num))) by vm_compute;reflexivity.
 pose q72349:=choose s 59078%num q72353 q72352.
 have V72349:good te s 72349%num 1 [::q72349]:=branch snap _ _ _ _ _ _ H72349 V72353 V72352.
 have H72351:hit 72351%num (@Emux VarOrder.T (@Eref VarOrder.T (57524%num)) (@Eref VarOrder.T (72349%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72351:=choose s 57524%num q72349 true.
 have V72351:good te s 72351%num 1 [::q72351]:=EventReplaySelectors.second snap _ _ _ _ H72351 V72349.
 have H72350:hit 72350%num (@Emux VarOrder.T (@Eref VarOrder.T (57507%num)) (@Eref VarOrder.T (72351%num)) (@Eref VarOrder.T (72349%num))) by vm_compute;reflexivity.
 pose q72350:=choose s 57507%num q72351 q72349.
 have V72350:good te s 72350%num 1 [::q72350]:=branch snap _ _ _ _ _ _ H72350 V72351 V72349.
 have H72346:hit 72346%num (@Emux VarOrder.T (@Eref VarOrder.T (57309%num)) (@Eref VarOrder.T (72350%num)) (@Eref VarOrder.T (72349%num))) by vm_compute;reflexivity.
 pose q72346:=choose s 57309%num q72350 q72349.
 have V72346:good te s 72346%num 1 [::q72346]:=branch snap _ _ _ _ _ _ H72346 V72350 V72349.
 have H72348:hit 72348%num (@Emux VarOrder.T (@Eref VarOrder.T (56852%num)) (@Eref VarOrder.T (72346%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72348:=choose s 56852%num q72346 true.
 have V72348:good te s 72348%num 1 [::q72348]:=EventReplaySelectors.second snap _ _ _ _ H72348 V72346.
 have H72347:hit 72347%num (@Emux VarOrder.T (@Eref VarOrder.T (56835%num)) (@Eref VarOrder.T (72348%num)) (@Eref VarOrder.T (72346%num))) by vm_compute;reflexivity.
 pose q72347:=choose s 56835%num q72348 q72346.
 have V72347:good te s 72347%num 1 [::q72347]:=branch snap _ _ _ _ _ _ H72347 V72348 V72346.
 have H72343:hit 72343%num (@Emux VarOrder.T (@Eref VarOrder.T (56615%num)) (@Eref VarOrder.T (72347%num)) (@Eref VarOrder.T (72346%num))) by vm_compute;reflexivity.
 pose q72343:=choose s 56615%num q72347 q72346.
 have V72343:good te s 72343%num 1 [::q72343]:=branch snap _ _ _ _ _ _ H72343 V72347 V72346.
 have H72345:hit 72345%num (@Emux VarOrder.T (@Eref VarOrder.T (53768%num)) (@Eref VarOrder.T (72343%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72345:=choose s 53768%num q72343 true.
 have V72345:good te s 72345%num 1 [::q72345]:=EventReplaySelectors.second snap _ _ _ _ H72345 V72343.
 have H72344:hit 72344%num (@Emux VarOrder.T (@Eref VarOrder.T (53751%num)) (@Eref VarOrder.T (72345%num)) (@Eref VarOrder.T (72343%num))) by vm_compute;reflexivity.
 pose q72344:=choose s 53751%num q72345 q72343.
 have V72344:good te s 72344%num 1 [::q72344]:=branch snap _ _ _ _ _ _ H72344 V72345 V72343.
 have H72340:hit 72340%num (@Emux VarOrder.T (@Eref VarOrder.T (53552%num)) (@Eref VarOrder.T (72344%num)) (@Eref VarOrder.T (72343%num))) by vm_compute;reflexivity.
 pose q72340:=choose s 53552%num q72344 q72343.
 have V72340:good te s 72340%num 1 [::q72340]:=branch snap _ _ _ _ _ _ H72340 V72344 V72343.
 have H72342:hit 72342%num (@Emux VarOrder.T (@Eref VarOrder.T (53095%num)) (@Eref VarOrder.T (72340%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q72342:=choose s 53095%num q72340 true.
 have V72342:good te s 72342%num 1 [::q72342]:=EventReplaySelectors.second snap _ _ _ _ H72342 V72340.
 have H72341:hit 72341%num (@Emux VarOrder.T (@Eref VarOrder.T (53078%num)) (@Eref VarOrder.T (72342%num)) (@Eref VarOrder.T (72340%num))) by vm_compute;reflexivity.
 pose q72341:=choose s 53078%num q72342 q72340.
 have V72341:good te s 72341%num 1 [::q72341]:=branch snap _ _ _ _ _ _ H72341 V72342 V72340.
 have H72339:hit 72339%num (@Emux VarOrder.T (@Eref VarOrder.T (52876%num)) (@Eref VarOrder.T (72341%num)) (@Eref VarOrder.T (72340%num))) by vm_compute;reflexivity.
 pose q72339:=choose s 52876%num q72341 q72340.
 have V72339:good te s 72339%num 1 [::q72339]:=branch snap _ _ _ _ _ _ H72339 V72341 V72340.
 have H72337:hit 72337%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (72339%num)) (@Eref VarOrder.T (72338%num))) by vm_compute;reflexivity.
 pose q72337:=choose s 11610%num q72339 q72338.
 have V72337:good te s 72337%num 1 [::q72337]:=branch snap _ _ _ _ _ _ H72337 V72339 V72338.
 have H72336:hit 72336%num (@Eref VarOrder.T (72337%num)) by vm_compute;reflexivity.
 pose q72336:=q72337.
 have V72336:good te s 72336%num 1 [::q72336]:=alias snap _ _ _ _ H72336 V72337.
 exact (proj1 (proj2 V72336)).
Qed.
Lemma store_page_source:Store.acc 70675%num s=[::store_page s].
Proof.
 have H70677:hit 70677%num (@Econst VarOrder.T (Fuint 1) [:: false]) by vm_compute;reflexivity.
 pose q70677:=false.
 have V70677:good te s 70677%num 1 [::q70677]:=EventReplaySelectors.zero snap _ H70677 .
 have H70701:hit 70701%num (@Emux VarOrder.T (@Eref VarOrder.T (62702%num)) (@Eref VarOrder.T (70677%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70701:=choose s 62702%num q70677 true.
 have V70701:good te s 70701%num 1 [::q70701]:=EventReplaySelectors.second snap _ _ _ _ H70701 V70677.
 have H70700:hit 70700%num (@Emux VarOrder.T (@Eref VarOrder.T (62684%num)) (@Eref VarOrder.T (70701%num)) (@Eref VarOrder.T (70677%num))) by vm_compute;reflexivity.
 pose q70700:=choose s 62684%num q70701 q70677.
 have V70700:good te s 70700%num 1 [::q70700]:=branch snap _ _ _ _ _ _ H70700 V70701 V70677.
 have H70697:hit 70697%num (@Emux VarOrder.T (@Eref VarOrder.T (62631%num)) (@Eref VarOrder.T (70700%num)) (@Eref VarOrder.T (70677%num))) by vm_compute;reflexivity.
 pose q70697:=choose s 62631%num q70700 q70677.
 have V70697:good te s 70697%num 1 [::q70697]:=branch snap _ _ _ _ _ _ H70697 V70700 V70677.
 have H70699:hit 70699%num (@Emux VarOrder.T (@Eref VarOrder.T (62443%num)) (@Eref VarOrder.T (70697%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70699:=choose s 62443%num q70697 true.
 have V70699:good te s 70699%num 1 [::q70699]:=EventReplaySelectors.second snap _ _ _ _ H70699 V70697.
 have H70698:hit 70698%num (@Emux VarOrder.T (@Eref VarOrder.T (62425%num)) (@Eref VarOrder.T (70699%num)) (@Eref VarOrder.T (70697%num))) by vm_compute;reflexivity.
 pose q70698:=choose s 62425%num q70699 q70697.
 have V70698:good te s 70698%num 1 [::q70698]:=branch snap _ _ _ _ _ _ H70698 V70699 V70697.
 have H70694:hit 70694%num (@Emux VarOrder.T (@Eref VarOrder.T (62369%num)) (@Eref VarOrder.T (70698%num)) (@Eref VarOrder.T (70697%num))) by vm_compute;reflexivity.
 pose q70694:=choose s 62369%num q70698 q70697.
 have V70694:good te s 70694%num 1 [::q70694]:=branch snap _ _ _ _ _ _ H70694 V70698 V70697.
 have H70696:hit 70696%num (@Emux VarOrder.T (@Eref VarOrder.T (62180%num)) (@Eref VarOrder.T (70694%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70696:=choose s 62180%num q70694 true.
 have V70696:good te s 70696%num 1 [::q70696]:=EventReplaySelectors.second snap _ _ _ _ H70696 V70694.
 have H70695:hit 70695%num (@Emux VarOrder.T (@Eref VarOrder.T (62162%num)) (@Eref VarOrder.T (70696%num)) (@Eref VarOrder.T (70694%num))) by vm_compute;reflexivity.
 pose q70695:=choose s 62162%num q70696 q70694.
 have V70695:good te s 70695%num 1 [::q70695]:=branch snap _ _ _ _ _ _ H70695 V70696 V70694.
 have H70691:hit 70691%num (@Emux VarOrder.T (@Eref VarOrder.T (62106%num)) (@Eref VarOrder.T (70695%num)) (@Eref VarOrder.T (70694%num))) by vm_compute;reflexivity.
 pose q70691:=choose s 62106%num q70695 q70694.
 have V70691:good te s 70691%num 1 [::q70691]:=branch snap _ _ _ _ _ _ H70691 V70695 V70694.
 have H70693:hit 70693%num (@Emux VarOrder.T (@Eref VarOrder.T (58889%num)) (@Eref VarOrder.T (70691%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70693:=choose s 58889%num q70691 true.
 have V70693:good te s 70693%num 1 [::q70693]:=EventReplaySelectors.second snap _ _ _ _ H70693 V70691.
 have H70692:hit 70692%num (@Emux VarOrder.T (@Eref VarOrder.T (58871%num)) (@Eref VarOrder.T (70693%num)) (@Eref VarOrder.T (70691%num))) by vm_compute;reflexivity.
 pose q70692:=choose s 58871%num q70693 q70691.
 have V70692:good te s 70692%num 1 [::q70692]:=branch snap _ _ _ _ _ _ H70692 V70693 V70691.
 have H70688:hit 70688%num (@Emux VarOrder.T (@Eref VarOrder.T (58815%num)) (@Eref VarOrder.T (70692%num)) (@Eref VarOrder.T (70691%num))) by vm_compute;reflexivity.
 pose q70688:=choose s 58815%num q70692 q70691.
 have V70688:good te s 70688%num 1 [::q70688]:=branch snap _ _ _ _ _ _ H70688 V70692 V70691.
 have H70690:hit 70690%num (@Emux VarOrder.T (@Eref VarOrder.T (57119%num)) (@Eref VarOrder.T (70688%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70690:=choose s 57119%num q70688 true.
 have V70690:good te s 70690%num 1 [::q70690]:=EventReplaySelectors.second snap _ _ _ _ H70690 V70688.
 have H70689:hit 70689%num (@Emux VarOrder.T (@Eref VarOrder.T (57101%num)) (@Eref VarOrder.T (70690%num)) (@Eref VarOrder.T (70688%num))) by vm_compute;reflexivity.
 pose q70689:=choose s 57101%num q70690 q70688.
 have V70689:good te s 70689%num 1 [::q70689]:=branch snap _ _ _ _ _ _ H70689 V70690 V70688.
 have H70685:hit 70685%num (@Emux VarOrder.T (@Eref VarOrder.T (57044%num)) (@Eref VarOrder.T (70689%num)) (@Eref VarOrder.T (70688%num))) by vm_compute;reflexivity.
 pose q70685:=choose s 57044%num q70689 q70688.
 have V70685:good te s 70685%num 1 [::q70685]:=branch snap _ _ _ _ _ _ H70685 V70689 V70688.
 have H70687:hit 70687%num (@Emux VarOrder.T (@Eref VarOrder.T (56399%num)) (@Eref VarOrder.T (70685%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70687:=choose s 56399%num q70685 true.
 have V70687:good te s 70687%num 1 [::q70687]:=EventReplaySelectors.second snap _ _ _ _ H70687 V70685.
 have H70686:hit 70686%num (@Emux VarOrder.T (@Eref VarOrder.T (56381%num)) (@Eref VarOrder.T (70687%num)) (@Eref VarOrder.T (70685%num))) by vm_compute;reflexivity.
 pose q70686:=choose s 56381%num q70687 q70685.
 have V70686:good te s 70686%num 1 [::q70686]:=branch snap _ _ _ _ _ _ H70686 V70687 V70685.
 have H70682:hit 70682%num (@Emux VarOrder.T (@Eref VarOrder.T (56287%num)) (@Eref VarOrder.T (70686%num)) (@Eref VarOrder.T (70685%num))) by vm_compute;reflexivity.
 pose q70682:=choose s 56287%num q70686 q70685.
 have V70682:good te s 70682%num 1 [::q70682]:=branch snap _ _ _ _ _ _ H70682 V70686 V70685.
 have H70684:hit 70684%num (@Emux VarOrder.T (@Eref VarOrder.T (53362%num)) (@Eref VarOrder.T (70682%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70684:=choose s 53362%num q70682 true.
 have V70684:good te s 70684%num 1 [::q70684]:=EventReplaySelectors.second snap _ _ _ _ H70684 V70682.
 have H70683:hit 70683%num (@Emux VarOrder.T (@Eref VarOrder.T (53344%num)) (@Eref VarOrder.T (70684%num)) (@Eref VarOrder.T (70682%num))) by vm_compute;reflexivity.
 pose q70683:=choose s 53344%num q70684 q70682.
 have V70683:good te s 70683%num 1 [::q70683]:=branch snap _ _ _ _ _ _ H70683 V70684 V70682.
 have H70679:hit 70679%num (@Emux VarOrder.T (@Eref VarOrder.T (53286%num)) (@Eref VarOrder.T (70683%num)) (@Eref VarOrder.T (70682%num))) by vm_compute;reflexivity.
 pose q70679:=choose s 53286%num q70683 q70682.
 have V70679:good te s 70679%num 1 [::q70679]:=branch snap _ _ _ _ _ _ H70679 V70683 V70682.
 have H70681:hit 70681%num (@Emux VarOrder.T (@Eref VarOrder.T (52685%num)) (@Eref VarOrder.T (70679%num)) (@Econst VarOrder.T (Fuint 1) [:: true])) by vm_compute;reflexivity.
 pose q70681:=choose s 52685%num q70679 true.
 have V70681:good te s 70681%num 1 [::q70681]:=EventReplaySelectors.second snap _ _ _ _ H70681 V70679.
 have H70680:hit 70680%num (@Emux VarOrder.T (@Eref VarOrder.T (52667%num)) (@Eref VarOrder.T (70681%num)) (@Eref VarOrder.T (70679%num))) by vm_compute;reflexivity.
 pose q70680:=choose s 52667%num q70681 q70679.
 have V70680:good te s 70680%num 1 [::q70680]:=branch snap _ _ _ _ _ _ H70680 V70681 V70679.
 have H70678:hit 70678%num (@Emux VarOrder.T (@Eref VarOrder.T (52573%num)) (@Eref VarOrder.T (70680%num)) (@Eref VarOrder.T (70679%num))) by vm_compute;reflexivity.
 pose q70678:=choose s 52573%num q70680 q70679.
 have V70678:good te s 70678%num 1 [::q70678]:=branch snap _ _ _ _ _ _ H70678 V70680 V70679.
 have H70676:hit 70676%num (@Emux VarOrder.T (@Eref VarOrder.T (11610%num)) (@Eref VarOrder.T (70678%num)) (@Eref VarOrder.T (70677%num))) by vm_compute;reflexivity.
 pose q70676:=choose s 11610%num q70678 q70677.
 have V70676:good te s 70676%num 1 [::q70676]:=branch snap _ _ _ _ _ _ H70676 V70678 V70677.
 have H70675:hit 70675%num (@Eref VarOrder.T (70676%num)) by vm_compute;reflexivity.
 pose q70675:=q70676.
 have V70675:good te s 70675%num 1 [::q70675]:=alias snap _ _ _ _ H70675 V70676.
 exact (proj1 (proj2 V70675)).
Qed.
Lemma test (b:bool): ~~is_zero [::b]=b.
Proof. by case:b. Qed.
Theorem actual:EventPortSources.EventPortSources.physical s=exceptions s.
Proof.
 rewrite /EventPortSources.EventPortSources.physical
 instruction_alignment_source illegal_source breakpoint_source load_alignment_source store_alignment_source ecall_u_source ecall_s_source ecall_m_source fetch_page_source load_page_source store_page_source !test.
 reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplayFlags.
