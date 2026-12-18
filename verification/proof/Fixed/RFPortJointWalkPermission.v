From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenTypes RFPortJointTokenCapture.
From NutFixed Require Import RFPortJointHitFlow.
From NutFixed Require Import RFPortJointWalkCompare.
Module RFJointWalkPermission.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
Lemma m5474:hit 5474%num (@Eref VarOrder.T (3611%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5473:hit 5473%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5474%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5472:hit 5472%num (@Eref VarOrder.T (5473%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5471:hit 5471%num (@Eref VarOrder.T (5472%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5467:hit 5467%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5471%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5466:hit 5466%num (@Eref VarOrder.T (5467%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5470:hit 5470%num (@Eref VarOrder.T (3611%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5469:hit 5469%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5470%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5468:hit 5468%num (@Eref VarOrder.T (5469%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5551:hit 5551%num (@Eref VarOrder.T (3603%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5544:hit 5544%num (@Eprim_unop VarOrder.T (Uextr 59 44) (@Eref VarOrder.T (5551%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4993:hit 4993%num (@Eref VarOrder.T (5544%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5465:hit 5465%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5468%num)) (@Eref VarOrder.T (4993%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5452:hit 5452%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5466%num)) (@Eref VarOrder.T (5465%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5464:hit 5464%num (@Eref VarOrder.T (3611%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5461:hit 5461%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5464%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5457:hit 5457%num (@Eref VarOrder.T (5461%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5459:hit 5459%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5463:hit 5463%num (@Eref VarOrder.T (3611%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5460:hit 5460%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5463%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5458:hit 5458%num (@Eref VarOrder.T (5460%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5454:hit 5454%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5459%num)) (@Eref VarOrder.T (5458%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5456:hit 5456%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5457%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5555:hit 5555%num (@Eref VarOrder.T (3621%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5554:hit 5554%num (@Eprim_unop VarOrder.T (Uextr 38 12) (@Eref VarOrder.T (5555%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5553:hit 5553%num (@Eref VarOrder.T (5554%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5552:hit 5552%num (@Eref VarOrder.T (5553%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5537:hit 5537%num (@Eprim_unop VarOrder.T (Uextr 26 18) (@Eref VarOrder.T (5552%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4999:hit 4999%num (@Eref VarOrder.T (5537%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5536:hit 5536%num (@Eprim_unop VarOrder.T (Uextr 17 9) (@Eref VarOrder.T (5552%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4998:hit 4998%num (@Eref VarOrder.T (5536%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5462:hit 5462%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5535:hit 5535%num (@Eprim_unop VarOrder.T (Uextr 8 0) (@Eref VarOrder.T (5552%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4996:hit 4996%num (@Eref VarOrder.T (5535%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5455:hit 5455%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5462%num)) (@Eref VarOrder.T (4996%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5453:hit 5453%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5456%num)) (@Eref VarOrder.T (5455%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5451:hit 5451%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5454%num)) (@Eref VarOrder.T (5453%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5446:hit 5446%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5452%num)) (@Eref VarOrder.T (5451%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5444:hit 5444%num (@Eref VarOrder.T (5446%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5498:hit 5498%num (@Eref VarOrder.T (3612%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5497:hit 5497%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5498%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5496:hit 5496%num (@Eref VarOrder.T (5497%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5495:hit 5495%num (@Eref VarOrder.T (5496%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5491:hit 5491%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5495%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5490:hit 5490%num (@Eref VarOrder.T (5491%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5494:hit 5494%num (@Eref VarOrder.T (3612%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5493:hit 5493%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5494%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5492:hit 5492%num (@Eref VarOrder.T (5493%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5489:hit 5489%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5492%num)) (@Eref VarOrder.T (4993%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5476:hit 5476%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5490%num)) (@Eref VarOrder.T (5489%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5488:hit 5488%num (@Eref VarOrder.T (3612%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5485:hit 5485%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5488%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5481:hit 5481%num (@Eref VarOrder.T (5485%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5483:hit 5483%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5487:hit 5487%num (@Eref VarOrder.T (3612%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5484:hit 5484%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5487%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5482:hit 5482%num (@Eref VarOrder.T (5484%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5478:hit 5478%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5483%num)) (@Eref VarOrder.T (5482%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5480:hit 5480%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5481%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5486:hit 5486%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5479:hit 5479%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5486%num)) (@Eref VarOrder.T (4996%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5477:hit 5477%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5480%num)) (@Eref VarOrder.T (5479%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5475:hit 5475%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5478%num)) (@Eref VarOrder.T (5477%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5445:hit 5445%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5476%num)) (@Eref VarOrder.T (5475%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5443:hit 5443%num (@Eref VarOrder.T (5445%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5442:hit 5442%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5444%num)) (@Eref VarOrder.T (5443%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5522:hit 5522%num (@Eref VarOrder.T (3613%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5521:hit 5521%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5522%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5520:hit 5520%num (@Eref VarOrder.T (5521%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5519:hit 5519%num (@Eref VarOrder.T (5520%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5515:hit 5515%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5519%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5514:hit 5514%num (@Eref VarOrder.T (5515%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5518:hit 5518%num (@Eref VarOrder.T (3613%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5517:hit 5517%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5518%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5516:hit 5516%num (@Eref VarOrder.T (5517%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5513:hit 5513%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5516%num)) (@Eref VarOrder.T (4993%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5500:hit 5500%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5514%num)) (@Eref VarOrder.T (5513%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5512:hit 5512%num (@Eref VarOrder.T (3613%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5509:hit 5509%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5512%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5505:hit 5505%num (@Eref VarOrder.T (5509%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5507:hit 5507%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5511:hit 5511%num (@Eref VarOrder.T (3613%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5508:hit 5508%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5511%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5506:hit 5506%num (@Eref VarOrder.T (5508%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5502:hit 5502%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5507%num)) (@Eref VarOrder.T (5506%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5504:hit 5504%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5505%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5510:hit 5510%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5503:hit 5503%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5510%num)) (@Eref VarOrder.T (4996%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5501:hit 5501%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5504%num)) (@Eref VarOrder.T (5503%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5499:hit 5499%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5502%num)) (@Eref VarOrder.T (5501%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5450:hit 5450%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5500%num)) (@Eref VarOrder.T (5499%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5448:hit 5448%num (@Eref VarOrder.T (5450%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5550:hit 5550%num (@Eref VarOrder.T (3614%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5549:hit 5549%num (@Eprim_unop VarOrder.T (Uextr 59 52) (@Eref VarOrder.T (5550%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5548:hit 5548%num (@Eref VarOrder.T (5549%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5547:hit 5547%num (@Eref VarOrder.T (5548%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5542:hit 5542%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (5547%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5541:hit 5541%num (@Eref VarOrder.T (5542%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5546:hit 5546%num (@Eref VarOrder.T (3614%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5545:hit 5545%num (@Eprim_unop VarOrder.T (Uextr 93 78) (@Eref VarOrder.T (5546%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5543:hit 5543%num (@Eref VarOrder.T (5545%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5540:hit 5540%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5543%num)) (@Eref VarOrder.T (4993%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5524:hit 5524%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5541%num)) (@Eref VarOrder.T (5540%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5539:hit 5539%num (@Eref VarOrder.T (3614%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5533:hit 5533%num (@Eprim_unop VarOrder.T (Uextr 77 60) (@Eref VarOrder.T (5539%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5529:hit 5529%num (@Eref VarOrder.T (5533%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5531:hit 5531%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5538:hit 5538%num (@Eref VarOrder.T (3614%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5532:hit 5532%num (@Eprim_unop VarOrder.T (Uextr 120 94) (@Eref VarOrder.T (5538%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5530:hit 5530%num (@Eref VarOrder.T (5532%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5526:hit 5526%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5531%num)) (@Eref VarOrder.T (5530%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5528:hit 5528%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 9) [:: true; true; true; true; true; true; true; true; true]) (@Eref VarOrder.T (5529%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5534:hit 5534%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (4999%num)) (@Eref VarOrder.T (4998%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5527:hit 5527%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5534%num)) (@Eref VarOrder.T (4996%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5525:hit 5525%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5528%num)) (@Eref VarOrder.T (5527%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5523:hit 5523%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5526%num)) (@Eref VarOrder.T (5525%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5449:hit 5449%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5524%num)) (@Eref VarOrder.T (5523%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5447:hit 5447%num (@Eref VarOrder.T (5449%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5441:hit 5441%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5448%num)) (@Eref VarOrder.T (5447%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5425:hit 5425%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (5442%num)) (@Eref VarOrder.T (5441%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5440:hit 5440%num (@Eprim_unop VarOrder.T Uorr (@Eref VarOrder.T (5425%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4936:hit 4936%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (5440%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5378:hit 5378%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5424:hit 5424%num (@Eprim_binop VarOrder.T Bdshl (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (5426%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4260:hit 4260%num (@Emux VarOrder.T (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5425%num)) (@Eref VarOrder.T (5424%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5423:hit 5423%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (4260%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5419:hit 5419%num (@Emux VarOrder.T (@Eref VarOrder.T (5423%num)) (@Eref VarOrder.T (3614%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5422:hit 5422%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (4260%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5418:hit 5418%num (@Emux VarOrder.T (@Eref VarOrder.T (5422%num)) (@Eref VarOrder.T (3613%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5417:hit 5417%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5419%num)) (@Eref VarOrder.T (5418%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5421:hit 5421%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (4260%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5416:hit 5416%num (@Emux VarOrder.T (@Eref VarOrder.T (5421%num)) (@Eref VarOrder.T (3612%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5415:hit 5415%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5417%num)) (@Eref VarOrder.T (5416%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5420:hit 5420%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (4260%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5414:hit 5414%num (@Emux VarOrder.T (@Eref VarOrder.T (5420%num)) (@Eref VarOrder.T (3611%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5413:hit 5413%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5415%num)) (@Eref VarOrder.T (5414%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5412:hit 5412%num (@Eref VarOrder.T (5413%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5411:hit 5411%num (@Eref VarOrder.T (5412%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5410:hit 5410%num (@Eprim_unop VarOrder.T (Uextr 120 52) (@Eref VarOrder.T (5411%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5409:hit 5409%num (@Eref VarOrder.T (5410%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5408:hit 5408%num (@Eref VarOrder.T (5409%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5391:hit 5391%num (@Eprim_unop VarOrder.T (Uextr 7 0) (@Eref VarOrder.T (5408%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5390:hit 5390%num (@Eref VarOrder.T (5391%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5389:hit 5389%num (@Eref VarOrder.T (5390%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5379:hit 5379%num (@Eprim_unop VarOrder.T (Uextr 4 4) (@Eref VarOrder.T (5389%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4911:hit 4911%num (@Eref VarOrder.T (5379%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5377:hit 5377%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4911%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5376:hit 5376%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5378%num)) (@Eref VarOrder.T (5377%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5375:hit 5375%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5376%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5369:hit 5369%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (5375%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5374:hit 5374%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3601%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5372:hit 5372%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5374%num)) (@Eref VarOrder.T (4911%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5373:hit 5373%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3600%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5371:hit 5371%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5373%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5370:hit 5370%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5372%num)) (@Eref VarOrder.T (5371%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5368:hit 5368%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5370%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5224:hit 5224%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5369%num)) (@Eref VarOrder.T (5368%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5367:hit 5367%num (@Eprim_unop VarOrder.T (Uextr 1 1) (@Eref VarOrder.T (5389%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4918:hit 4918%num (@Eref VarOrder.T (5367%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5366:hit 5366%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (5389%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4916:hit 4916%num (@Eref VarOrder.T (5366%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5365:hit 5365%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3599%num)) (@Eref VarOrder.T (4916%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5364:hit 5364%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4918%num)) (@Eref VarOrder.T (5365%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5272:hit 5272%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5224%num)) (@Eref VarOrder.T (5364%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5359:hit 5359%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5272%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5363:hit 5363%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5361:hit 5361%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5363%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5362:hit 5362%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5360:hit 5360%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5362%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5358:hit 5358%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5361%num)) (@Eref VarOrder.T (5360%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5357:hit 5357%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5359%num)) (@Eref VarOrder.T (5358%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5356:hit 5356%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5357%num)) (@Eref VarOrder.T (4936%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5258:hit 5258%num (@Eref VarOrder.T (3598%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5355:hit 5355%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5258%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5280:hit 5280%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5356%num)) (@Eref VarOrder.T (5355%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5277:hit 5277%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (5389%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4915:hit 4915%num (@Eref VarOrder.T (5277%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m5276:hit 5276%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5224%num)) (@Eref VarOrder.T (4915%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5275:hit 5275%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5276%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5274:hit 5274%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5273:hit 5273%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5275%num)) (@Eref VarOrder.T (5274%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5263:hit 5263%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5273%num)) (@Eref VarOrder.T (4936%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5267:hit 5267%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5272%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5271:hit 5271%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (3619%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5269:hit 5269%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5271%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5270:hit 5270%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (3619%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5268:hit 5268%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5270%num)) (@Econst VarOrder.T (Fuint 1) [:: false])).
Proof. vm_compute;reflexivity. Qed.
Lemma m5266:hit 5266%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5269%num)) (@Eref VarOrder.T (5268%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5265:hit 5265%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5267%num)) (@Eref VarOrder.T (5266%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5264:hit 5264%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5265%num)) (@Eref VarOrder.T (4936%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5262:hit 5262%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (5264%num)) (@Eref VarOrder.T (5258%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5249:hit 5249%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (5263%num)) (@Eref VarOrder.T (5262%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5426:hit 5426%num (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (4306%num))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.base S.table TE.vtyp dictionary.
Section Run.
Context {choices p0 p1 s0 s1 st0 st1 t0 t1}
 (a:S.snapshot choices p0 s0 st0 t0)
 (b:S.snapshot choices p1 s1 st1 t1).
Local Notation x:=(C.current_values st0).
Local Notation y:=(C.current_values st1).
Definition same i:=TE.vtyp i t0=TE.vtyp i t1 /\ Store.acc i x=Store.acc i y.
Lemma unused:TE.vtyp 5424%num t0=TE.vtyp 5424%num t1.
Proof.
 have [X _]:=S.nodes a _ _ (find_member _ m5424).
 have [Y _]:=S.nodes b _ _ (find_member _ m5424).
 have [P _]:=S.nodes a _ _ (find_member _ m5426).
 have [Q _]:=S.nodes b _ _ (find_member _ m5426).
 rewrite X Y. cbn [LoFirrtl.type_of_fexpr].
 by rewrite P Q.
Qed.
Theorem held:
 Store.acc 4936%num x=[::true] ->
 same 3622%num ->
 same 3611%num ->
 same 3603%num ->
 same 3621%num ->
 same 3612%num ->
 same 3613%num ->
 same 3614%num ->
 same 3601%num ->
 same 3600%num ->
 same 3599%num ->
 same 3619%num ->
 same 3598%num ->
 Store.acc 5280%num x=Store.acc 5280%num y /\ Store.acc 5249%num x=Store.acc 5249%num y.
Proof.
 move=> Hit V3622 V3611 V3603 V3621 V3612 V3613 V3614 V3601 V3600 V3599 V3619 V3598.
 have V5474:=RFJointHitFlow.alias a b _ _ m5474 V3611.
 have V5473:=RFJointHitFlow.unary a b _ _ _ m5473 V5474.
 have V5472:=RFJointHitFlow.alias a b _ _ m5472 V5473.
 have V5471:=RFJointHitFlow.alias a b _ _ m5471 V5472.
 have V5467:=RFJointHitFlow.unary a b _ _ _ m5467 V5471.
 have V5466:=RFJointHitFlow.alias a b _ _ m5466 V5467.
 have V5470:=RFJointHitFlow.alias a b _ _ m5470 V3611.
 have V5469:=RFJointHitFlow.unary a b _ _ _ m5469 V5470.
 have V5468:=RFJointHitFlow.alias a b _ _ m5468 V5469.
 have V5551:=RFJointHitFlow.alias a b _ _ m5551 V3603.
 have V5544:=RFJointHitFlow.unary a b _ _ _ m5544 V5551.
 have V4993:=RFJointHitFlow.alias a b _ _ m4993 V5544.
 have V5465:=RFJointHitFlow.binary a b _ _ _ _ m5465 V5468 V4993.
 have V5452:=RFJointHitFlow.binary a b _ _ _ _ m5452 V5466 V5465.
 have V5464:=RFJointHitFlow.alias a b _ _ m5464 V3611.
 have V5461:=RFJointHitFlow.unary a b _ _ _ m5461 V5464.
 have V5457:=RFJointHitFlow.alias a b _ _ m5457 V5461.
 have V5459:=RFJointHitFlow.literal a b _ _ _ _ _ m5459 V5457.
 have V5463:=RFJointHitFlow.alias a b _ _ m5463 V3611.
 have V5460:=RFJointHitFlow.unary a b _ _ _ m5460 V5463.
 have V5458:=RFJointHitFlow.alias a b _ _ m5458 V5460.
 have V5454:=RFJointHitFlow.binary a b _ _ _ _ m5454 V5459 V5458.
 have V5456:=RFJointHitFlow.literal a b _ _ _ _ _ m5456 V5457.
 have V5555:=RFJointHitFlow.alias a b _ _ m5555 V3621.
 have V5554:=RFJointHitFlow.unary a b _ _ _ m5554 V5555.
 have V5553:=RFJointHitFlow.alias a b _ _ m5553 V5554.
 have V5552:=RFJointHitFlow.alias a b _ _ m5552 V5553.
 have V5537:=RFJointHitFlow.unary a b _ _ _ m5537 V5552.
 have V4999:=RFJointHitFlow.alias a b _ _ m4999 V5537.
 have V5536:=RFJointHitFlow.unary a b _ _ _ m5536 V5552.
 have V4998:=RFJointHitFlow.alias a b _ _ m4998 V5536.
 have V5462:=RFJointHitFlow.binary a b _ _ _ _ m5462 V4999 V4998.
 have V5535:=RFJointHitFlow.unary a b _ _ _ m5535 V5552.
 have V4996:=RFJointHitFlow.alias a b _ _ m4996 V5535.
 have V5455:=RFJointHitFlow.binary a b _ _ _ _ m5455 V5462 V4996.
 have V5453:=RFJointHitFlow.binary a b _ _ _ _ m5453 V5456 V5455.
 have V5451:=RFJointHitFlow.binary a b _ _ _ _ m5451 V5454 V5453.
 have V5446:=RFJointHitFlow.binary a b _ _ _ _ m5446 V5452 V5451.
 have V5444:=RFJointHitFlow.alias a b _ _ m5444 V5446.
 have V5498:=RFJointHitFlow.alias a b _ _ m5498 V3612.
 have V5497:=RFJointHitFlow.unary a b _ _ _ m5497 V5498.
 have V5496:=RFJointHitFlow.alias a b _ _ m5496 V5497.
 have V5495:=RFJointHitFlow.alias a b _ _ m5495 V5496.
 have V5491:=RFJointHitFlow.unary a b _ _ _ m5491 V5495.
 have V5490:=RFJointHitFlow.alias a b _ _ m5490 V5491.
 have V5494:=RFJointHitFlow.alias a b _ _ m5494 V3612.
 have V5493:=RFJointHitFlow.unary a b _ _ _ m5493 V5494.
 have V5492:=RFJointHitFlow.alias a b _ _ m5492 V5493.
 have V5489:=RFJointHitFlow.binary a b _ _ _ _ m5489 V5492 V4993.
 have V5476:=RFJointHitFlow.binary a b _ _ _ _ m5476 V5490 V5489.
 have V5488:=RFJointHitFlow.alias a b _ _ m5488 V3612.
 have V5485:=RFJointHitFlow.unary a b _ _ _ m5485 V5488.
 have V5481:=RFJointHitFlow.alias a b _ _ m5481 V5485.
 have V5483:=RFJointHitFlow.literal a b _ _ _ _ _ m5483 V5481.
 have V5487:=RFJointHitFlow.alias a b _ _ m5487 V3612.
 have V5484:=RFJointHitFlow.unary a b _ _ _ m5484 V5487.
 have V5482:=RFJointHitFlow.alias a b _ _ m5482 V5484.
 have V5478:=RFJointHitFlow.binary a b _ _ _ _ m5478 V5483 V5482.
 have V5480:=RFJointHitFlow.literal a b _ _ _ _ _ m5480 V5481.
 have V5486:=RFJointHitFlow.binary a b _ _ _ _ m5486 V4999 V4998.
 have V5479:=RFJointHitFlow.binary a b _ _ _ _ m5479 V5486 V4996.
 have V5477:=RFJointHitFlow.binary a b _ _ _ _ m5477 V5480 V5479.
 have V5475:=RFJointHitFlow.binary a b _ _ _ _ m5475 V5478 V5477.
 have V5445:=RFJointHitFlow.binary a b _ _ _ _ m5445 V5476 V5475.
 have V5443:=RFJointHitFlow.alias a b _ _ m5443 V5445.
 have V5442:=RFJointHitFlow.binary a b _ _ _ _ m5442 V5444 V5443.
 have V5522:=RFJointHitFlow.alias a b _ _ m5522 V3613.
 have V5521:=RFJointHitFlow.unary a b _ _ _ m5521 V5522.
 have V5520:=RFJointHitFlow.alias a b _ _ m5520 V5521.
 have V5519:=RFJointHitFlow.alias a b _ _ m5519 V5520.
 have V5515:=RFJointHitFlow.unary a b _ _ _ m5515 V5519.
 have V5514:=RFJointHitFlow.alias a b _ _ m5514 V5515.
 have V5518:=RFJointHitFlow.alias a b _ _ m5518 V3613.
 have V5517:=RFJointHitFlow.unary a b _ _ _ m5517 V5518.
 have V5516:=RFJointHitFlow.alias a b _ _ m5516 V5517.
 have V5513:=RFJointHitFlow.binary a b _ _ _ _ m5513 V5516 V4993.
 have V5500:=RFJointHitFlow.binary a b _ _ _ _ m5500 V5514 V5513.
 have V5512:=RFJointHitFlow.alias a b _ _ m5512 V3613.
 have V5509:=RFJointHitFlow.unary a b _ _ _ m5509 V5512.
 have V5505:=RFJointHitFlow.alias a b _ _ m5505 V5509.
 have V5507:=RFJointHitFlow.literal a b _ _ _ _ _ m5507 V5505.
 have V5511:=RFJointHitFlow.alias a b _ _ m5511 V3613.
 have V5508:=RFJointHitFlow.unary a b _ _ _ m5508 V5511.
 have V5506:=RFJointHitFlow.alias a b _ _ m5506 V5508.
 have V5502:=RFJointHitFlow.binary a b _ _ _ _ m5502 V5507 V5506.
 have V5504:=RFJointHitFlow.literal a b _ _ _ _ _ m5504 V5505.
 have V5510:=RFJointHitFlow.binary a b _ _ _ _ m5510 V4999 V4998.
 have V5503:=RFJointHitFlow.binary a b _ _ _ _ m5503 V5510 V4996.
 have V5501:=RFJointHitFlow.binary a b _ _ _ _ m5501 V5504 V5503.
 have V5499:=RFJointHitFlow.binary a b _ _ _ _ m5499 V5502 V5501.
 have V5450:=RFJointHitFlow.binary a b _ _ _ _ m5450 V5500 V5499.
 have V5448:=RFJointHitFlow.alias a b _ _ m5448 V5450.
 have V5550:=RFJointHitFlow.alias a b _ _ m5550 V3614.
 have V5549:=RFJointHitFlow.unary a b _ _ _ m5549 V5550.
 have V5548:=RFJointHitFlow.alias a b _ _ m5548 V5549.
 have V5547:=RFJointHitFlow.alias a b _ _ m5547 V5548.
 have V5542:=RFJointHitFlow.unary a b _ _ _ m5542 V5547.
 have V5541:=RFJointHitFlow.alias a b _ _ m5541 V5542.
 have V5546:=RFJointHitFlow.alias a b _ _ m5546 V3614.
 have V5545:=RFJointHitFlow.unary a b _ _ _ m5545 V5546.
 have V5543:=RFJointHitFlow.alias a b _ _ m5543 V5545.
 have V5540:=RFJointHitFlow.binary a b _ _ _ _ m5540 V5543 V4993.
 have V5524:=RFJointHitFlow.binary a b _ _ _ _ m5524 V5541 V5540.
 have V5539:=RFJointHitFlow.alias a b _ _ m5539 V3614.
 have V5533:=RFJointHitFlow.unary a b _ _ _ m5533 V5539.
 have V5529:=RFJointHitFlow.alias a b _ _ m5529 V5533.
 have V5531:=RFJointHitFlow.literal a b _ _ _ _ _ m5531 V5529.
 have V5538:=RFJointHitFlow.alias a b _ _ m5538 V3614.
 have V5532:=RFJointHitFlow.unary a b _ _ _ m5532 V5538.
 have V5530:=RFJointHitFlow.alias a b _ _ m5530 V5532.
 have V5526:=RFJointHitFlow.binary a b _ _ _ _ m5526 V5531 V5530.
 have V5528:=RFJointHitFlow.literal a b _ _ _ _ _ m5528 V5529.
 have V5534:=RFJointHitFlow.binary a b _ _ _ _ m5534 V4999 V4998.
 have V5527:=RFJointHitFlow.binary a b _ _ _ _ m5527 V5534 V4996.
 have V5525:=RFJointHitFlow.binary a b _ _ _ _ m5525 V5528 V5527.
 have V5523:=RFJointHitFlow.binary a b _ _ _ _ m5523 V5526 V5525.
 have V5449:=RFJointHitFlow.binary a b _ _ _ _ m5449 V5524 V5523.
 have V5447:=RFJointHitFlow.alias a b _ _ m5447 V5449.
 have V5441:=RFJointHitFlow.binary a b _ _ _ _ m5441 V5448 V5447.
 have V5425:=RFJointHitFlow.binary a b _ _ _ _ m5425 V5442 V5441.
 have V5440:=RFJointHitFlow.unary a b _ _ _ m5440 V5425.
 have V4936:=RFJointHitFlow.binary a b _ _ _ _ m4936 V3622 V5440.
 have V5378:=RFJointWalkCompare.right a b _ _ _ _ _ m5378 V3601.
 have V4260:=RFJointWalkCompare.hit_way a b _ _ _ _ m4260 V4936 V5425 Hit unused.
 have V5423:=RFJointHitFlow.unary a b _ _ _ m5423 V4260.
 have V5419:=RFJointWalkCompare.select a b _ _ _ m5419 V5423 V3614.
 have V5422:=RFJointHitFlow.unary a b _ _ _ m5422 V4260.
 have V5418:=RFJointWalkCompare.select a b _ _ _ m5418 V5422 V3613.
 have V5417:=RFJointHitFlow.binary a b _ _ _ _ m5417 V5419 V5418.
 have V5421:=RFJointHitFlow.unary a b _ _ _ m5421 V4260.
 have V5416:=RFJointWalkCompare.select a b _ _ _ m5416 V5421 V3612.
 have V5415:=RFJointHitFlow.binary a b _ _ _ _ m5415 V5417 V5416.
 have V5420:=RFJointHitFlow.unary a b _ _ _ m5420 V4260.
 have V5414:=RFJointWalkCompare.select a b _ _ _ m5414 V5420 V3611.
 have V5413:=RFJointHitFlow.binary a b _ _ _ _ m5413 V5415 V5414.
 have V5412:=RFJointHitFlow.alias a b _ _ m5412 V5413.
 have V5411:=RFJointHitFlow.alias a b _ _ m5411 V5412.
 have V5410:=RFJointHitFlow.unary a b _ _ _ m5410 V5411.
 have V5409:=RFJointHitFlow.alias a b _ _ m5409 V5410.
 have V5408:=RFJointHitFlow.alias a b _ _ m5408 V5409.
 have V5391:=RFJointHitFlow.unary a b _ _ _ m5391 V5408.
 have V5390:=RFJointHitFlow.alias a b _ _ m5390 V5391.
 have V5389:=RFJointHitFlow.alias a b _ _ m5389 V5390.
 have V5379:=RFJointHitFlow.unary a b _ _ _ m5379 V5389.
 have V4911:=RFJointHitFlow.alias a b _ _ m4911 V5379.
 have V5377:=RFJointWalkCompare.right a b _ _ _ _ _ m5377 V4911.
 have V5376:=RFJointHitFlow.binary a b _ _ _ _ m5376 V5378 V5377.
 have V5375:=RFJointWalkCompare.right a b _ _ _ _ _ m5375 V5376.
 have V5369:=RFJointHitFlow.binary a b _ _ _ _ m5369 V4936 V5375.
 have V5374:=RFJointWalkCompare.right a b _ _ _ _ _ m5374 V3601.
 have V5372:=RFJointHitFlow.binary a b _ _ _ _ m5372 V5374 V4911.
 have V5373:=RFJointWalkCompare.right a b _ _ _ _ _ m5373 V3600.
 have V5371:=RFJointWalkCompare.right a b _ _ _ _ _ m5371 V5373.
 have V5370:=RFJointHitFlow.binary a b _ _ _ _ m5370 V5372 V5371.
 have V5368:=RFJointWalkCompare.right a b _ _ _ _ _ m5368 V5370.
 have V5224:=RFJointHitFlow.binary a b _ _ _ _ m5224 V5369 V5368.
 have V5367:=RFJointHitFlow.unary a b _ _ _ m5367 V5389.
 have V4918:=RFJointHitFlow.alias a b _ _ m4918 V5367.
 have V5366:=RFJointHitFlow.unary a b _ _ _ m5366 V5389.
 have V4916:=RFJointHitFlow.alias a b _ _ m4916 V5366.
 have V5365:=RFJointHitFlow.binary a b _ _ _ _ m5365 V3599 V4916.
 have V5364:=RFJointHitFlow.binary a b _ _ _ _ m5364 V4918 V5365.
 have V5272:=RFJointHitFlow.binary a b _ _ _ _ m5272 V5224 V5364.
 have V5359:=RFJointWalkCompare.right a b _ _ _ _ _ m5359 V5272.
 have V5363:=RFJointHitFlow.unary a b _ _ _ m5363 V3619.
 have V5361:=RFJointWalkCompare.right a b _ _ _ _ _ m5361 V5363.
 have V5362:=RFJointHitFlow.unary a b _ _ _ m5362 V3619.
 have V5360:=RFJointWalkCompare.right a b _ _ _ _ _ m5360 V5362.
 have V5358:=RFJointHitFlow.binary a b _ _ _ _ m5358 V5361 V5360.
 have V5357:=RFJointHitFlow.binary a b _ _ _ _ m5357 V5359 V5358.
 have V5356:=RFJointHitFlow.binary a b _ _ _ _ m5356 V5357 V4936.
 have V5258:=RFJointHitFlow.alias a b _ _ m5258 V3598.
 have V5355:=RFJointWalkCompare.right a b _ _ _ _ _ m5355 V5258.
 have V5280:=RFJointHitFlow.binary a b _ _ _ _ m5280 V5356 V5355.
 have V5277:=RFJointHitFlow.unary a b _ _ _ m5277 V5389.
 have V4915:=RFJointHitFlow.alias a b _ _ m4915 V5277.
 have V5276:=RFJointHitFlow.binary a b _ _ _ _ m5276 V5224 V4915.
 have V5275:=RFJointWalkCompare.right a b _ _ _ _ _ m5275 V5276.
 have V5274:=RFJointHitFlow.unary a b _ _ _ m5274 V3619.
 have V5273:=RFJointHitFlow.binary a b _ _ _ _ m5273 V5275 V5274.
 have V5263:=RFJointHitFlow.binary a b _ _ _ _ m5263 V5273 V4936.
 have V5267:=RFJointWalkCompare.right a b _ _ _ _ _ m5267 V5272.
 have V5271:=RFJointHitFlow.unary a b _ _ _ m5271 V3619.
 have V5269:=RFJointWalkCompare.right a b _ _ _ _ _ m5269 V5271.
 have V5270:=RFJointHitFlow.unary a b _ _ _ m5270 V3619.
 have V5268:=RFJointWalkCompare.right a b _ _ _ _ _ m5268 V5270.
 have V5266:=RFJointHitFlow.binary a b _ _ _ _ m5266 V5269 V5268.
 have V5265:=RFJointHitFlow.binary a b _ _ _ _ m5265 V5267 V5266.
 have V5264:=RFJointHitFlow.binary a b _ _ _ _ m5264 V5265 V4936.
 have V5262:=RFJointHitFlow.binary a b _ _ _ _ m5262 V5264 V5258.
 have V5249:=RFJointHitFlow.binary a b _ _ _ _ m5249 V5263 V5262.
 exact (conj (proj2 V5280) (proj2 V5249)).
Qed.
End Run.
Print Assumptions held.
End RFJointWalkPermission.
