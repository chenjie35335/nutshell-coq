From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortIllegal CSRPortLocal CSRPortALU CSRPortIdleControl CSRPortIdleWiring CSRPortSystemActive
 EventPortVector EventPortSources CSRPortTrapPulse CSRPortModeTime RFPortRun.
From NutFixed Require Import CSRPortAsyncBits CSRPortEventRequests MemoryExceptionRunScope RFPortJointWindow.
From NutFixed Require Import RFPortJointEventVisible EventPortCommit MemoryEventActual.
From NutFixed Require Import EventReplayFlags EventReplaySelectors EventReplayOpcodes
 CSRPortFetchPage ForwardNodes.
Module EventReplayProgram.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition pick s word n:=
 let on:=if n==11610%num then true else if n \in EventReplayOpcodes.targets
 then EventReplayOpcodes.selected n word else ~~is_zero (Store.acc n s) in
 fun a b:bool=>if on then a else b.
Definition fold_instruction_alignment (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22:bool->bool->bool):=
 let q70272:=false in
 let q70294:=c0 q70272 true in
 let q70292:=c1 q70294 q70272 in
 let q70293:=c2 q70292 true in
 let q70289:=c3 q70293 q70292 in
 let q70291:=c4 q70289 true in
 let q70290:=c5 q70291 q70289 in
 let q70286:=c6 q70290 q70289 in
 let q70288:=c7 q70286 true in
 let q70287:=c8 q70288 q70286 in
 let q70283:=c9 q70287 q70286 in
 let q70285:=c10 q70283 true in
 let q70284:=c11 q70285 q70283 in
 let q70280:=c12 q70284 q70283 in
 let q70282:=c13 q70280 true in
 let q70281:=c14 q70282 q70280 in
 let q70277:=c15 q70281 q70280 in
 let q70279:=c16 q70277 true in
 let q70278:=c17 q70279 q70277 in
 let q70274:=c18 q70278 q70277 in
 let q70276:=c19 q70274 true in
 let q70275:=c20 q70276 q70274 in
 let q70273:=c21 q70275 q70274 in
 let q70271:=c22 q70273 q70272 in
 let q70270:=q70271 in q70270.
Definition instruction_alignment (s:Store.t) (word:bits):=
 let q70272:=false in
 let q70294:=pick s word 65265%num q70272 true in
 let q70292:=pick s word 65191%num q70294 q70272 in
 let q70293:=pick s word 65116%num q70292 true in
 let q70289:=pick s word 65038%num q70293 q70292 in
 let q70291:=pick s word 65032%num q70289 true in
 let q70290:=pick s word 65028%num q70291 q70289 in
 let q70286:=pick s word 65014%num q70290 q70289 in
 let q70288:=pick s word 65008%num q70286 true in
 let q70287:=pick s word 65004%num q70288 q70286 in
 let q70283:=pick s word 64988%num q70287 q70286 in
 let q70285:=pick s word 64982%num q70283 true in
 let q70284:=pick s word 64978%num q70285 q70283 in
 let q70280:=pick s word 64962%num q70284 q70283 in
 let q70282:=pick s word 64956%num q70280 true in
 let q70281:=pick s word 64952%num q70282 q70280 in
 let q70277:=pick s word 64936%num q70281 q70280 in
 let q70279:=pick s word 64930%num q70277 true in
 let q70278:=pick s word 64926%num q70279 q70277 in
 let q70274:=pick s word 64910%num q70278 q70277 in
 let q70276:=pick s word 64904%num q70274 true in
 let q70275:=pick s word 64900%num q70276 q70274 in
 let q70273:=pick s word 64884%num q70275 q70274 in
 let q70271:=pick s word 11610%num q70273 q70272 in
 let q70270:=q70271 in q70270.
Definition fold_illegal (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33:bool->bool->bool):=
 let q65839:=false in
 let q65872:=c0 true q65839 in
 let q65870:=c1 q65872 q65839 in
 let q65871:=c2 q65870 true in
 let q65866:=c3 q65871 q65870 in
 let q65868:=c4 true q65866 in
 let q65869:=c5 q65868 true in
 let q65867:=c6 q65869 q65868 in
 let q65861:=c7 q65867 q65866 in
 let q65863:=c8 true q65861 in
 let q65865:=c9 q65863 true in
 let q65864:=c10 q65865 q65863 in
 let q65862:=c11 q65864 q65863 in
 let q65856:=c12 q65862 q65861 in
 let q65858:=c13 true q65856 in
 let q65860:=c14 q65858 true in
 let q65859:=c15 q65860 q65858 in
 let q65857:=c16 q65859 q65858 in
 let q65852:=c17 q65857 q65856 in
 let q65854:=c18 true q65852 in
 let q65855:=c19 q65854 true in
 let q65853:=c20 q65855 q65854 in
 let q65847:=c21 q65853 q65852 in
 let q65849:=c22 true q65847 in
 let q65851:=c23 q65849 true in
 let q65850:=c24 q65851 q65849 in
 let q65848:=c25 q65850 q65849 in
 let q65842:=c26 q65848 q65847 in
 let q65844:=c27 true q65842 in
 let q65846:=c28 q65844 true in
 let q65845:=c29 q65846 q65844 in
 let q65843:=c30 q65845 q65844 in
 let q65841:=c31 q65843 q65842 in
 let q65840:=c32 true q65841 in
 let q65838:=c33 q65840 q65839 in
 let q65837:=q65838 in q65837.
Definition illegal (s:Store.t) (word:bits):=
 let q65839:=false in
 let q65872:=pick s word 45354%num true q65839 in
 let q65870:=pick s word 45344%num q65872 q65839 in
 let q65871:=pick s word 45128%num q65870 true in
 let q65866:=pick s word 45115%num q65871 q65870 in
 let q65868:=pick s word 50277%num true q65866 in
 let q65869:=pick s word 30706%num q65868 true in
 let q65867:=pick s word 30666%num q65869 q65868 in
 let q65861:=pick s word 30588%num q65867 q65866 in
 let q65863:=pick s word 50272%num true q65861 in
 let q65865:=pick s word 28545%num q65863 true in
 let q65864:=pick s word 28538%num q65865 q65863 in
 let q65862:=pick s word 28500%num q65864 q65863 in
 let q65856:=pick s word 28418%num q65862 q65861 in
 let q65858:=pick s word 50266%num true q65856 in
 let q65860:=pick s word 26375%num q65858 true in
 let q65859:=pick s word 26368%num q65860 q65858 in
 let q65857:=pick s word 26329%num q65859 q65858 in
 let q65852:=pick s word 26247%num q65857 q65856 in
 let q65854:=pick s word 50260%num true q65852 in
 let q65855:=pick s word 24168%num q65854 true in
 let q65853:=pick s word 24129%num q65855 q65854 in
 let q65847:=pick s word 24051%num q65853 q65852 in
 let q65849:=pick s word 50255%num true q65847 in
 let q65851:=pick s word 22008%num q65849 true in
 let q65850:=pick s word 22003%num q65851 q65849 in
 let q65848:=pick s word 21965%num q65850 q65849 in
 let q65842:=pick s word 21887%num q65848 q65847 in
 let q65844:=pick s word 50249%num true q65842 in
 let q65846:=pick s word 19676%num q65844 true in
 let q65845:=pick s word 19670%num q65846 q65844 in
 let q65843:=pick s word 19631%num q65845 q65844 in
 let q65841:=pick s word 19553%num q65843 q65842 in
 let q65840:=pick s word 50243%num true q65841 in
 let q65838:=pick s word 11610%num q65840 q65839 in
 let q65837:=q65838 in q65837.
Definition fold_breakpoint (c0 c1 c2:bool->bool->bool):=
 let q65824:=false in
 let q65826:=c0 true q65824 in
 let q65825:=c1 true q65826 in
 let q65823:=c2 q65825 q65824 in
 let q65822:=q65823 in q65822.
Definition breakpoint (s:Store.t) (word:bits):=
 let q65824:=false in
 let q65826:=pick s word 59878%num true q65824 in
 let q65825:=pick s word 53958%num true q65826 in
 let q65823:=pick s word 11610%num q65825 q65824 in
 let q65822:=q65823 in q65822.
Definition fold_load_alignment (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22:bool->bool->bool):=
 let q70651:=false in
 let q70673:=c0 true q70651 in
 let q70671:=c1 q70673 q70651 in
 let q70672:=c2 true q70671 in
 let q70669:=c3 q70672 q70671 in
 let q70670:=c4 true q70669 in
 let q70667:=c5 q70670 q70669 in
 let q70668:=c6 true q70667 in
 let q70665:=c7 q70668 q70667 in
 let q70666:=c8 true q70665 in
 let q70663:=c9 q70666 q70665 in
 let q70664:=c10 true q70663 in
 let q70661:=c11 q70664 q70663 in
 let q70662:=c12 true q70661 in
 let q70659:=c13 q70662 q70661 in
 let q70660:=c14 true q70659 in
 let q70657:=c15 q70660 q70659 in
 let q70658:=c16 true q70657 in
 let q70655:=c17 q70658 q70657 in
 let q70656:=c18 true q70655 in
 let q70653:=c19 q70656 q70655 in
 let q70654:=c20 true q70653 in
 let q70652:=c21 q70654 q70653 in
 let q70650:=c22 q70652 q70651 in
 let q70649:=q70650 in q70649.
Definition load_alignment (s:Store.t) (word:bits):=
 let q70651:=false in
 let q70673:=pick s word 64879%num true q70651 in
 let q70671:=pick s word 64497%num q70673 q70651 in
 let q70672:=pick s word 64492%num true q70671 in
 let q70669:=pick s word 64094%num q70672 q70671 in
 let q70670:=pick s word 64089%num true q70669 in
 let q70667:=pick s word 63691%num q70670 q70669 in
 let q70668:=pick s word 63686%num true q70667 in
 let q70665:=pick s word 63291%num q70668 q70667 in
 let q70666:=pick s word 63286%num true q70665 in
 let q70663:=pick s word 62891%num q70666 q70665 in
 let q70664:=pick s word 59874%num true q70663 in
 let q70661:=pick s word 59479%num q70664 q70663 in
 let q70662:=pick s word 59474%num true q70661 in
 let q70659:=pick s word 59078%num q70662 q70661 in
 let q70660:=pick s word 57708%num true q70659 in
 let q70657:=pick s word 57309%num q70660 q70659 in
 let q70658:=pick s word 57036%num true q70657 in
 let q70655:=pick s word 56615%num q70658 q70657 in
 let q70656:=pick s word 53952%num true q70655 in
 let q70653:=pick s word 53552%num q70656 q70655 in
 let q70654:=pick s word 53279%num true q70653 in
 let q70652:=pick s word 52876%num q70654 q70653 in
 let q70650:=pick s word 11610%num q70652 q70651 in
 let q70649:=q70650 in q70649.
Definition fold_store_alignment (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16:bool->bool->bool):=
 let q70631:=false in
 let q70647:=c0 true q70631 in
 let q70645:=c1 q70647 q70631 in
 let q70646:=c2 true q70645 in
 let q70643:=c3 q70646 q70645 in
 let q70644:=c4 true q70643 in
 let q70641:=c5 q70644 q70643 in
 let q70642:=c6 true q70641 in
 let q70639:=c7 q70642 q70641 in
 let q70640:=c8 true q70639 in
 let q70637:=c9 q70640 q70639 in
 let q70638:=c10 true q70637 in
 let q70635:=c11 q70638 q70637 in
 let q70636:=c12 true q70635 in
 let q70633:=c13 q70636 q70635 in
 let q70634:=c14 true q70633 in
 let q70632:=c15 q70634 q70633 in
 let q70630:=c16 q70632 q70631 in
 let q70629:=q70630 in q70629.
Definition store_alignment (s:Store.t) (word:bits):=
 let q70631:=false in
 let q70647:=pick s word 62886%num true q70631 in
 let q70645:=pick s word 62631%num q70647 q70631 in
 let q70646:=pick s word 62627%num true q70645 in
 let q70643:=pick s word 62369%num q70646 q70645 in
 let q70644:=pick s word 62364%num true q70643 in
 let q70641:=pick s word 62106%num q70644 q70643 in
 let q70642:=pick s word 59073%num true q70641 in
 let q70639:=pick s word 58815%num q70642 q70641 in
 let q70640:=pick s word 57303%num true q70639 in
 let q70637:=pick s word 57044%num q70640 q70639 in
 let q70638:=pick s word 56583%num true q70637 in
 let q70635:=pick s word 56287%num q70638 q70637 in
 let q70636:=pick s word 53546%num true q70635 in
 let q70633:=pick s word 53286%num q70636 q70635 in
 let q70634:=pick s word 52869%num true q70633 in
 let q70632:=pick s word 52573%num q70634 q70633 in
 let q70630:=pick s word 11610%num q70632 q70631 in
 let q70629:=q70630 in q70629.
Definition fold_ecall_u (c0 c1 c2 c3 c4:bool->bool->bool):=
 let q70623:=false in
 let q70627:=c0 true q70623 in
 let q70626:=c1 q70623 q70627 in
 let q70625:=c2 q70623 q70626 in
 let q70624:=c3 q70625 q70623 in
 let q70622:=c4 q70624 q70623 in
 let q70621:=q70622 in q70621.
Definition ecall_u (s:Store.t) (word:bits):=
 let q70623:=false in
 let q70627:=pick s word 59896%num true q70623 in
 let q70626:=pick s word 59895%num q70623 q70627 in
 let q70625:=pick s word 59893%num q70623 q70626 in
 let q70624:=pick s word 59887%num q70625 q70623 in
 let q70622:=pick s word 11610%num q70624 q70623 in
 let q70621:=q70622 in q70621.
Definition fold_ecall_s (c0 c1 c2 c3:bool->bool->bool):=
 let q70616:=false in
 let q70619:=c0 true q70616 in
 let q70618:=c1 q70616 q70619 in
 let q70617:=c2 q70618 q70616 in
 let q70615:=c3 q70617 q70616 in
 let q70614:=q70615 in q70614.
Definition ecall_s (s:Store.t) (word:bits):=
 let q70616:=false in
 let q70619:=pick s word 59895%num true q70616 in
 let q70618:=pick s word 59893%num q70616 q70619 in
 let q70617:=pick s word 59887%num q70618 q70616 in
 let q70615:=pick s word 11610%num q70617 q70616 in
 let q70614:=q70615 in q70614.
Definition fold_ecall_m (c0 c1 c2:bool->bool->bool):=
 let q70610:=false in
 let q70612:=c0 true q70610 in
 let q70611:=c1 q70612 q70610 in
 let q70609:=c2 q70611 q70610 in
 let q70608:=q70609 in q70608.
Definition ecall_m (s:Store.t) (word:bits):=
 let q70610:=false in
 let q70612:=pick s word 59893%num true q70610 in
 let q70611:=pick s word 59887%num q70612 q70610 in
 let q70609:=pick s word 11610%num q70611 q70610 in
 let q70608:=q70609 in q70608.
Definition fold_load_page (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33:bool->bool->bool):=
 let q72338:=false in
 let q72371:=c0 q72338 true in
 let q72370:=c1 q72371 q72338 in
 let q72367:=c2 q72370 q72338 in
 let q72369:=c3 q72367 true in
 let q72368:=c4 q72369 q72367 in
 let q72364:=c5 q72368 q72367 in
 let q72366:=c6 q72364 true in
 let q72365:=c7 q72366 q72364 in
 let q72361:=c8 q72365 q72364 in
 let q72363:=c9 q72361 true in
 let q72362:=c10 q72363 q72361 in
 let q72358:=c11 q72362 q72361 in
 let q72360:=c12 q72358 true in
 let q72359:=c13 q72360 q72358 in
 let q72355:=c14 q72359 q72358 in
 let q72357:=c15 q72355 true in
 let q72356:=c16 q72357 q72355 in
 let q72352:=c17 q72356 q72355 in
 let q72354:=c18 q72352 true in
 let q72353:=c19 q72354 q72352 in
 let q72349:=c20 q72353 q72352 in
 let q72351:=c21 q72349 true in
 let q72350:=c22 q72351 q72349 in
 let q72346:=c23 q72350 q72349 in
 let q72348:=c24 q72346 true in
 let q72347:=c25 q72348 q72346 in
 let q72343:=c26 q72347 q72346 in
 let q72345:=c27 q72343 true in
 let q72344:=c28 q72345 q72343 in
 let q72340:=c29 q72344 q72343 in
 let q72342:=c30 q72340 true in
 let q72341:=c31 q72342 q72340 in
 let q72339:=c32 q72341 q72340 in
 let q72337:=c33 q72339 q72338 in
 let q72336:=q72337 in q72336.
Definition load_page (s:Store.t) (word:bits):=
 let q72338:=false in
 let q72371:=pick s word 64695%num q72338 true in
 let q72370:=pick s word 64678%num q72371 q72338 in
 let q72367:=pick s word 64497%num q72370 q72338 in
 let q72369:=pick s word 64308%num q72367 true in
 let q72368:=pick s word 64291%num q72369 q72367 in
 let q72364:=pick s word 64094%num q72368 q72367 in
 let q72366:=pick s word 63905%num q72364 true in
 let q72365:=pick s word 63888%num q72366 q72364 in
 let q72361:=pick s word 63691%num q72365 q72364 in
 let q72363:=pick s word 63502%num q72361 true in
 let q72362:=pick s word 63485%num q72363 q72361 in
 let q72358:=pick s word 63291%num q72362 q72361 in
 let q72360:=pick s word 63102%num q72358 true in
 let q72359:=pick s word 63085%num q72360 q72358 in
 let q72355:=pick s word 62891%num q72359 q72358 in
 let q72357:=pick s word 59690%num q72355 true in
 let q72356:=pick s word 59673%num q72357 q72355 in
 let q72352:=pick s word 59479%num q72356 q72355 in
 let q72354:=pick s word 59290%num q72352 true in
 let q72353:=pick s word 59273%num q72354 q72352 in
 let q72349:=pick s word 59078%num q72353 q72352 in
 let q72351:=pick s word 57524%num q72349 true in
 let q72350:=pick s word 57507%num q72351 q72349 in
 let q72346:=pick s word 57309%num q72350 q72349 in
 let q72348:=pick s word 56852%num q72346 true in
 let q72347:=pick s word 56835%num q72348 q72346 in
 let q72343:=pick s word 56615%num q72347 q72346 in
 let q72345:=pick s word 53768%num q72343 true in
 let q72344:=pick s word 53751%num q72345 q72343 in
 let q72340:=pick s word 53552%num q72344 q72343 in
 let q72342:=pick s word 53095%num q72340 true in
 let q72341:=pick s word 53078%num q72342 q72340 in
 let q72339:=pick s word 52876%num q72341 q72340 in
 let q72337:=pick s word 11610%num q72339 q72338 in
 let q72336:=q72337 in q72336.
Definition fold_store_page (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24:bool->bool->bool):=
 let q70677:=false in
 let q70701:=c0 q70677 true in
 let q70700:=c1 q70701 q70677 in
 let q70697:=c2 q70700 q70677 in
 let q70699:=c3 q70697 true in
 let q70698:=c4 q70699 q70697 in
 let q70694:=c5 q70698 q70697 in
 let q70696:=c6 q70694 true in
 let q70695:=c7 q70696 q70694 in
 let q70691:=c8 q70695 q70694 in
 let q70693:=c9 q70691 true in
 let q70692:=c10 q70693 q70691 in
 let q70688:=c11 q70692 q70691 in
 let q70690:=c12 q70688 true in
 let q70689:=c13 q70690 q70688 in
 let q70685:=c14 q70689 q70688 in
 let q70687:=c15 q70685 true in
 let q70686:=c16 q70687 q70685 in
 let q70682:=c17 q70686 q70685 in
 let q70684:=c18 q70682 true in
 let q70683:=c19 q70684 q70682 in
 let q70679:=c20 q70683 q70682 in
 let q70681:=c21 q70679 true in
 let q70680:=c22 q70681 q70679 in
 let q70678:=c23 q70680 q70679 in
 let q70676:=c24 q70678 q70677 in
 let q70675:=q70676 in q70675.
Definition store_page (s:Store.t) (word:bits):=
 let q70677:=false in
 let q70701:=pick s word 62702%num q70677 true in
 let q70700:=pick s word 62684%num q70701 q70677 in
 let q70697:=pick s word 62631%num q70700 q70677 in
 let q70699:=pick s word 62443%num q70697 true in
 let q70698:=pick s word 62425%num q70699 q70697 in
 let q70694:=pick s word 62369%num q70698 q70697 in
 let q70696:=pick s word 62180%num q70694 true in
 let q70695:=pick s word 62162%num q70696 q70694 in
 let q70691:=pick s word 62106%num q70695 q70694 in
 let q70693:=pick s word 58889%num q70691 true in
 let q70692:=pick s word 58871%num q70693 q70691 in
 let q70688:=pick s word 58815%num q70692 q70691 in
 let q70690:=pick s word 57119%num q70688 true in
 let q70689:=pick s word 57101%num q70690 q70688 in
 let q70685:=pick s word 57044%num q70689 q70688 in
 let q70687:=pick s word 56399%num q70685 true in
 let q70686:=pick s word 56381%num q70687 q70685 in
 let q70682:=pick s word 56287%num q70686 q70685 in
 let q70684:=pick s word 53362%num q70682 true in
 let q70683:=pick s word 53344%num q70684 q70682 in
 let q70679:=pick s word 53286%num q70683 q70682 in
 let q70681:=pick s word 52685%num q70679 true in
 let q70680:=pick s word 52667%num q70681 q70679 in
 let q70678:=pick s word 52573%num q70680 q70679 in
 let q70676:=pick s word 11610%num q70678 q70677 in
 let q70675:=q70676 in q70675.
Definition exceptions s word:=EventPortVector.EventPortVector.Mask
 (instruction_alignment s word) false (illegal s word) (breakpoint s word) (load_alignment s word) false (store_alignment s word) false (ecall_u s word) (ecall_s s word) false (ecall_m s word) (is_zero (Store.acc 75730%num s)) (load_page s word) false (store_page s word). 
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Hypothesis Live:is_zero (Store.acc 11610%num s)=false.
Lemma selector n:pick s word n=EventReplaySelectors.choose s n.
Proof.
 rewrite /pick /EventReplaySelectors.choose.
 case E:(n==11610%num).
 - by rewrite (eqP E) Live.
 case M:(n \in EventReplayOpcodes.targets).
 - rewrite -(EventReplayOpcodes.actual snap _ M) /ForwardNodes.CSRRead.enabled.
   by case:(is_zero (Store.acc n s)).
 by case:(is_zero (Store.acc n s)).
Qed.
Local Opaque pick EventReplaySelectors.choose EventReplayOpcodes.selected.
Lemma recover_instruction_alignment:instruction_alignment s word=EventReplayFlags.instruction_alignment s.
Proof.
 change (fold_instruction_alignment (pick s word 65265%num) (pick s word 65191%num) (pick s word 65116%num) (pick s word 65038%num) (pick s word 65032%num) (pick s word 65028%num) (pick s word 65014%num) (pick s word 65008%num) (pick s word 65004%num) (pick s word 64988%num) (pick s word 64982%num) (pick s word 64978%num) (pick s word 64962%num) (pick s word 64956%num) (pick s word 64952%num) (pick s word 64936%num) (pick s word 64930%num) (pick s word 64926%num) (pick s word 64910%num) (pick s word 64904%num) (pick s word 64900%num) (pick s word 64884%num) (pick s word 11610%num)=
   fold_instruction_alignment (EventReplaySelectors.choose s 65265%num) (EventReplaySelectors.choose s 65191%num) (EventReplaySelectors.choose s 65116%num) (EventReplaySelectors.choose s 65038%num) (EventReplaySelectors.choose s 65032%num) (EventReplaySelectors.choose s 65028%num) (EventReplaySelectors.choose s 65014%num) (EventReplaySelectors.choose s 65008%num) (EventReplaySelectors.choose s 65004%num) (EventReplaySelectors.choose s 64988%num) (EventReplaySelectors.choose s 64982%num) (EventReplaySelectors.choose s 64978%num) (EventReplaySelectors.choose s 64962%num) (EventReplaySelectors.choose s 64956%num) (EventReplaySelectors.choose s 64952%num) (EventReplaySelectors.choose s 64936%num) (EventReplaySelectors.choose s 64930%num) (EventReplaySelectors.choose s 64926%num) (EventReplaySelectors.choose s 64910%num) (EventReplaySelectors.choose s 64904%num) (EventReplaySelectors.choose s 64900%num) (EventReplaySelectors.choose s 64884%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_illegal:illegal s word=EventReplayFlags.illegal s.
Proof.
 change (fold_illegal (pick s word 45354%num) (pick s word 45344%num) (pick s word 45128%num) (pick s word 45115%num) (pick s word 50277%num) (pick s word 30706%num) (pick s word 30666%num) (pick s word 30588%num) (pick s word 50272%num) (pick s word 28545%num) (pick s word 28538%num) (pick s word 28500%num) (pick s word 28418%num) (pick s word 50266%num) (pick s word 26375%num) (pick s word 26368%num) (pick s word 26329%num) (pick s word 26247%num) (pick s word 50260%num) (pick s word 24168%num) (pick s word 24129%num) (pick s word 24051%num) (pick s word 50255%num) (pick s word 22008%num) (pick s word 22003%num) (pick s word 21965%num) (pick s word 21887%num) (pick s word 50249%num) (pick s word 19676%num) (pick s word 19670%num) (pick s word 19631%num) (pick s word 19553%num) (pick s word 50243%num) (pick s word 11610%num)=
   fold_illegal (EventReplaySelectors.choose s 45354%num) (EventReplaySelectors.choose s 45344%num) (EventReplaySelectors.choose s 45128%num) (EventReplaySelectors.choose s 45115%num) (EventReplaySelectors.choose s 50277%num) (EventReplaySelectors.choose s 30706%num) (EventReplaySelectors.choose s 30666%num) (EventReplaySelectors.choose s 30588%num) (EventReplaySelectors.choose s 50272%num) (EventReplaySelectors.choose s 28545%num) (EventReplaySelectors.choose s 28538%num) (EventReplaySelectors.choose s 28500%num) (EventReplaySelectors.choose s 28418%num) (EventReplaySelectors.choose s 50266%num) (EventReplaySelectors.choose s 26375%num) (EventReplaySelectors.choose s 26368%num) (EventReplaySelectors.choose s 26329%num) (EventReplaySelectors.choose s 26247%num) (EventReplaySelectors.choose s 50260%num) (EventReplaySelectors.choose s 24168%num) (EventReplaySelectors.choose s 24129%num) (EventReplaySelectors.choose s 24051%num) (EventReplaySelectors.choose s 50255%num) (EventReplaySelectors.choose s 22008%num) (EventReplaySelectors.choose s 22003%num) (EventReplaySelectors.choose s 21965%num) (EventReplaySelectors.choose s 21887%num) (EventReplaySelectors.choose s 50249%num) (EventReplaySelectors.choose s 19676%num) (EventReplaySelectors.choose s 19670%num) (EventReplaySelectors.choose s 19631%num) (EventReplaySelectors.choose s 19553%num) (EventReplaySelectors.choose s 50243%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_breakpoint:breakpoint s word=EventReplayFlags.breakpoint s.
Proof.
 change (fold_breakpoint (pick s word 59878%num) (pick s word 53958%num) (pick s word 11610%num)=
   fold_breakpoint (EventReplaySelectors.choose s 59878%num) (EventReplaySelectors.choose s 53958%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_load_alignment:load_alignment s word=EventReplayFlags.load_alignment s.
Proof.
 change (fold_load_alignment (pick s word 64879%num) (pick s word 64497%num) (pick s word 64492%num) (pick s word 64094%num) (pick s word 64089%num) (pick s word 63691%num) (pick s word 63686%num) (pick s word 63291%num) (pick s word 63286%num) (pick s word 62891%num) (pick s word 59874%num) (pick s word 59479%num) (pick s word 59474%num) (pick s word 59078%num) (pick s word 57708%num) (pick s word 57309%num) (pick s word 57036%num) (pick s word 56615%num) (pick s word 53952%num) (pick s word 53552%num) (pick s word 53279%num) (pick s word 52876%num) (pick s word 11610%num)=
   fold_load_alignment (EventReplaySelectors.choose s 64879%num) (EventReplaySelectors.choose s 64497%num) (EventReplaySelectors.choose s 64492%num) (EventReplaySelectors.choose s 64094%num) (EventReplaySelectors.choose s 64089%num) (EventReplaySelectors.choose s 63691%num) (EventReplaySelectors.choose s 63686%num) (EventReplaySelectors.choose s 63291%num) (EventReplaySelectors.choose s 63286%num) (EventReplaySelectors.choose s 62891%num) (EventReplaySelectors.choose s 59874%num) (EventReplaySelectors.choose s 59479%num) (EventReplaySelectors.choose s 59474%num) (EventReplaySelectors.choose s 59078%num) (EventReplaySelectors.choose s 57708%num) (EventReplaySelectors.choose s 57309%num) (EventReplaySelectors.choose s 57036%num) (EventReplaySelectors.choose s 56615%num) (EventReplaySelectors.choose s 53952%num) (EventReplaySelectors.choose s 53552%num) (EventReplaySelectors.choose s 53279%num) (EventReplaySelectors.choose s 52876%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_store_alignment:store_alignment s word=EventReplayFlags.store_alignment s.
Proof.
 change (fold_store_alignment (pick s word 62886%num) (pick s word 62631%num) (pick s word 62627%num) (pick s word 62369%num) (pick s word 62364%num) (pick s word 62106%num) (pick s word 59073%num) (pick s word 58815%num) (pick s word 57303%num) (pick s word 57044%num) (pick s word 56583%num) (pick s word 56287%num) (pick s word 53546%num) (pick s word 53286%num) (pick s word 52869%num) (pick s word 52573%num) (pick s word 11610%num)=
   fold_store_alignment (EventReplaySelectors.choose s 62886%num) (EventReplaySelectors.choose s 62631%num) (EventReplaySelectors.choose s 62627%num) (EventReplaySelectors.choose s 62369%num) (EventReplaySelectors.choose s 62364%num) (EventReplaySelectors.choose s 62106%num) (EventReplaySelectors.choose s 59073%num) (EventReplaySelectors.choose s 58815%num) (EventReplaySelectors.choose s 57303%num) (EventReplaySelectors.choose s 57044%num) (EventReplaySelectors.choose s 56583%num) (EventReplaySelectors.choose s 56287%num) (EventReplaySelectors.choose s 53546%num) (EventReplaySelectors.choose s 53286%num) (EventReplaySelectors.choose s 52869%num) (EventReplaySelectors.choose s 52573%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_ecall_u:ecall_u s word=EventReplayFlags.ecall_u s.
Proof.
 change (fold_ecall_u (pick s word 59896%num) (pick s word 59895%num) (pick s word 59893%num) (pick s word 59887%num) (pick s word 11610%num)=
   fold_ecall_u (EventReplaySelectors.choose s 59896%num) (EventReplaySelectors.choose s 59895%num) (EventReplaySelectors.choose s 59893%num) (EventReplaySelectors.choose s 59887%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_ecall_s:ecall_s s word=EventReplayFlags.ecall_s s.
Proof.
 change (fold_ecall_s (pick s word 59895%num) (pick s word 59893%num) (pick s word 59887%num) (pick s word 11610%num)=
   fold_ecall_s (EventReplaySelectors.choose s 59895%num) (EventReplaySelectors.choose s 59893%num) (EventReplaySelectors.choose s 59887%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_ecall_m:ecall_m s word=EventReplayFlags.ecall_m s.
Proof.
 change (fold_ecall_m (pick s word 59893%num) (pick s word 59887%num) (pick s word 11610%num)=
   fold_ecall_m (EventReplaySelectors.choose s 59893%num) (EventReplaySelectors.choose s 59887%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_load_page:load_page s word=EventReplayFlags.load_page s.
Proof.
 change (fold_load_page (pick s word 64695%num) (pick s word 64678%num) (pick s word 64497%num) (pick s word 64308%num) (pick s word 64291%num) (pick s word 64094%num) (pick s word 63905%num) (pick s word 63888%num) (pick s word 63691%num) (pick s word 63502%num) (pick s word 63485%num) (pick s word 63291%num) (pick s word 63102%num) (pick s word 63085%num) (pick s word 62891%num) (pick s word 59690%num) (pick s word 59673%num) (pick s word 59479%num) (pick s word 59290%num) (pick s word 59273%num) (pick s word 59078%num) (pick s word 57524%num) (pick s word 57507%num) (pick s word 57309%num) (pick s word 56852%num) (pick s word 56835%num) (pick s word 56615%num) (pick s word 53768%num) (pick s word 53751%num) (pick s word 53552%num) (pick s word 53095%num) (pick s word 53078%num) (pick s word 52876%num) (pick s word 11610%num)=
   fold_load_page (EventReplaySelectors.choose s 64695%num) (EventReplaySelectors.choose s 64678%num) (EventReplaySelectors.choose s 64497%num) (EventReplaySelectors.choose s 64308%num) (EventReplaySelectors.choose s 64291%num) (EventReplaySelectors.choose s 64094%num) (EventReplaySelectors.choose s 63905%num) (EventReplaySelectors.choose s 63888%num) (EventReplaySelectors.choose s 63691%num) (EventReplaySelectors.choose s 63502%num) (EventReplaySelectors.choose s 63485%num) (EventReplaySelectors.choose s 63291%num) (EventReplaySelectors.choose s 63102%num) (EventReplaySelectors.choose s 63085%num) (EventReplaySelectors.choose s 62891%num) (EventReplaySelectors.choose s 59690%num) (EventReplaySelectors.choose s 59673%num) (EventReplaySelectors.choose s 59479%num) (EventReplaySelectors.choose s 59290%num) (EventReplaySelectors.choose s 59273%num) (EventReplaySelectors.choose s 59078%num) (EventReplaySelectors.choose s 57524%num) (EventReplaySelectors.choose s 57507%num) (EventReplaySelectors.choose s 57309%num) (EventReplaySelectors.choose s 56852%num) (EventReplaySelectors.choose s 56835%num) (EventReplaySelectors.choose s 56615%num) (EventReplaySelectors.choose s 53768%num) (EventReplaySelectors.choose s 53751%num) (EventReplaySelectors.choose s 53552%num) (EventReplaySelectors.choose s 53095%num) (EventReplaySelectors.choose s 53078%num) (EventReplaySelectors.choose s 52876%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma recover_store_page:store_page s word=EventReplayFlags.store_page s.
Proof.
 change (fold_store_page (pick s word 62702%num) (pick s word 62684%num) (pick s word 62631%num) (pick s word 62443%num) (pick s word 62425%num) (pick s word 62369%num) (pick s word 62180%num) (pick s word 62162%num) (pick s word 62106%num) (pick s word 58889%num) (pick s word 58871%num) (pick s word 58815%num) (pick s word 57119%num) (pick s word 57101%num) (pick s word 57044%num) (pick s word 56399%num) (pick s word 56381%num) (pick s word 56287%num) (pick s word 53362%num) (pick s word 53344%num) (pick s word 53286%num) (pick s word 52685%num) (pick s word 52667%num) (pick s word 52573%num) (pick s word 11610%num)=
   fold_store_page (EventReplaySelectors.choose s 62702%num) (EventReplaySelectors.choose s 62684%num) (EventReplaySelectors.choose s 62631%num) (EventReplaySelectors.choose s 62443%num) (EventReplaySelectors.choose s 62425%num) (EventReplaySelectors.choose s 62369%num) (EventReplaySelectors.choose s 62180%num) (EventReplaySelectors.choose s 62162%num) (EventReplaySelectors.choose s 62106%num) (EventReplaySelectors.choose s 58889%num) (EventReplaySelectors.choose s 58871%num) (EventReplaySelectors.choose s 58815%num) (EventReplaySelectors.choose s 57119%num) (EventReplaySelectors.choose s 57101%num) (EventReplaySelectors.choose s 57044%num) (EventReplaySelectors.choose s 56399%num) (EventReplaySelectors.choose s 56381%num) (EventReplaySelectors.choose s 56287%num) (EventReplaySelectors.choose s 53362%num) (EventReplaySelectors.choose s 53344%num) (EventReplaySelectors.choose s 53286%num) (EventReplaySelectors.choose s 52685%num) (EventReplaySelectors.choose s 52667%num) (EventReplaySelectors.choose s 52573%num) (EventReplaySelectors.choose s 11610%num)).
 rewrite !selector. reflexivity.
Qed.
Lemma fetch:EventReplayFlags.fetch_page s=is_zero (Store.acc 75730%num s).
Proof.
 have E:=CSRPortFetchPage.CSRPortFetchPage.actual snap.
 rewrite /CSRPortData.CSRPortData.active (EventReplayFlags.fetch_page_source snap) Live negbK in E.
 by rewrite EventReplayFlags.test in E.
Qed.
Theorem actual:EventPortSources.EventPortSources.physical s=exceptions s word.
Proof.
 rewrite (EventReplayFlags.actual snap) /exceptions
  recover_instruction_alignment recover_illegal recover_breakpoint recover_load_alignment recover_store_alignment recover_ecall_u recover_ecall_s recover_ecall_m recover_load_page recover_store_page -fetch.
 reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplayProgram.
