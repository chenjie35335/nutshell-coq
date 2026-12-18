From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require Import DUTImmediatePayloadFormats.
From NutFixed Require Import RFPortJointBits RFPortCSRFormat.
Module RFJointBitsRef.
Import CSRRead RFCSRFormat RFJointBits.
Module IF:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Definition term74864 (b:bits) : bits := ((((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b))))++(sign 58 (extract 0 0 (extract 5 5 (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))))))).
Lemma check74864 : hit 75504%num (ext 12 12 19145%num) &&
 hit 75503%num (ext 6 6 19145%num) &&
 hit 75502%num (bin Bcat (ref 75504%num) (ref 75503%num)) &&
 hit 75501%num (ext 5 5 19145%num) &&
 hit 75496%num (bin Bcat (ref 75502%num) (ref 75501%num)) &&
 hit 75500%num (ext 4 4 19145%num) &&
 hit 75499%num (ext 3 3 19145%num) &&
 hit 75498%num (bin Bcat (ref 75500%num) (ref 75499%num)) &&
 hit 75497%num (ext 2 2 19145%num) &&
 hit 75495%num (bin Bcat (ref 75498%num) (ref 75497%num)) &&
 hit 75491%num (bin Bcat (ref 75496%num) (ref 75495%num)) &&
 hit 75494%num (ext 5 5 75491%num) &&
 hit 75493%num (ext 0 0 75494%num) &&
 hit 75492%num (gate (ref 75493%num) (num 58 (ones 58)) (num 58 (zeros 58))) &&
 hit 74864%num (bin Bcat (ref 75492%num) (ref 75491%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74864 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74864%num 64 (term74864 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74864.
 move/andP:H=>[H L74864].
 move/andP:H=>[H L75492].
 move/andP:H=>[H L75493].
 move/andP:H=>[H L75494].
 move/andP:H=>[H L75491].
 move/andP:H=>[H L75495].
 move/andP:H=>[H L75497].
 move/andP:H=>[H L75498].
 move/andP:H=>[H L75499].
 move/andP:H=>[H L75500].
 move/andP:H=>[H L75496].
 move/andP:H=>[H L75501].
 move/andP:H=>[H L75502].
 move/andP:H=>[H L75503].
 rename H into L75504.
 have V75504:=raw snap _ _ _ _ L75504.
 have V75503:=raw snap _ _ _ _ L75503.
 have V75502:=cat2 snap _ _ _ _ _ _ _ L75502 V75504 V75503.
 have V75501:=raw snap _ _ _ _ L75501.
 have V75496:=cat2 snap _ _ _ _ _ _ _ L75496 V75502 V75501.
 have V75500:=raw snap _ _ _ _ L75500.
 have V75499:=raw snap _ _ _ _ L75499.
 have V75498:=cat2 snap _ _ _ _ _ _ _ L75498 V75500 V75499.
 have V75497:=raw snap _ _ _ _ L75497.
 have V75495:=cat2 snap _ _ _ _ _ _ _ L75495 V75498 V75497.
 have V75491:=cat2 snap _ _ _ _ _ _ _ L75491 V75496 V75495.
 have V75494:=slice snap _ _ _ _ _ _ L75494 V75491.
 have V75493:=slice snap _ _ _ _ _ _ L75493 V75494.
 have V75492:=extend snap _ _ _ _ _ L75492 V75493.
 have V74864:=cat2 snap _ _ _ _ _ _ _ L74864 V75492 V75491.
 exact V74864.
Qed.
Definition term74874 (b:bits) : bits := ((((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b))))++(sign 58 (extract 0 0 (extract 5 5 (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))))))).
Lemma check74874 : hit 75441%num (ext 12 12 19145%num) &&
 hit 75440%num (ext 6 6 19145%num) &&
 hit 75439%num (bin Bcat (ref 75441%num) (ref 75440%num)) &&
 hit 75438%num (ext 5 5 19145%num) &&
 hit 75433%num (bin Bcat (ref 75439%num) (ref 75438%num)) &&
 hit 75437%num (ext 4 4 19145%num) &&
 hit 75436%num (ext 3 3 19145%num) &&
 hit 75435%num (bin Bcat (ref 75437%num) (ref 75436%num)) &&
 hit 75434%num (ext 2 2 19145%num) &&
 hit 75432%num (bin Bcat (ref 75435%num) (ref 75434%num)) &&
 hit 75428%num (bin Bcat (ref 75433%num) (ref 75432%num)) &&
 hit 75431%num (ext 5 5 75428%num) &&
 hit 75430%num (ext 0 0 75431%num) &&
 hit 75429%num (gate (ref 75430%num) (num 58 (ones 58)) (num 58 (zeros 58))) &&
 hit 74874%num (bin Bcat (ref 75429%num) (ref 75428%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74874 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74874%num 64 (term74874 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74874.
 move/andP:H=>[H L74874].
 move/andP:H=>[H L75429].
 move/andP:H=>[H L75430].
 move/andP:H=>[H L75431].
 move/andP:H=>[H L75428].
 move/andP:H=>[H L75432].
 move/andP:H=>[H L75434].
 move/andP:H=>[H L75435].
 move/andP:H=>[H L75436].
 move/andP:H=>[H L75437].
 move/andP:H=>[H L75433].
 move/andP:H=>[H L75438].
 move/andP:H=>[H L75439].
 move/andP:H=>[H L75440].
 rename H into L75441.
 have V75441:=raw snap _ _ _ _ L75441.
 have V75440:=raw snap _ _ _ _ L75440.
 have V75439:=cat2 snap _ _ _ _ _ _ _ L75439 V75441 V75440.
 have V75438:=raw snap _ _ _ _ L75438.
 have V75433:=cat2 snap _ _ _ _ _ _ _ L75433 V75439 V75438.
 have V75437:=raw snap _ _ _ _ L75437.
 have V75436:=raw snap _ _ _ _ L75436.
 have V75435:=cat2 snap _ _ _ _ _ _ _ L75435 V75437 V75436.
 have V75434:=raw snap _ _ _ _ L75434.
 have V75432:=cat2 snap _ _ _ _ _ _ _ L75432 V75435 V75434.
 have V75428:=cat2 snap _ _ _ _ _ _ _ L75428 V75433 V75432.
 have V75431:=slice snap _ _ _ _ _ _ L75431 V75428.
 have V75430:=slice snap _ _ _ _ _ _ L75430 V75431.
 have V75429:=extend snap _ _ _ _ _ L75429 V75430.
 have V74874:=cat2 snap _ _ _ _ _ _ _ L74874 V75429 V75428.
 exact V74874.
Qed.
Definition term74882 (b:bits) : bits := ((((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b))))++(sign 58 (extract 0 0 (extract 5 5 (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))))))).
Lemma check74882 : hit 75394%num (ext 12 12 19145%num) &&
 hit 75393%num (ext 6 6 19145%num) &&
 hit 75392%num (bin Bcat (ref 75394%num) (ref 75393%num)) &&
 hit 75391%num (ext 5 5 19145%num) &&
 hit 75386%num (bin Bcat (ref 75392%num) (ref 75391%num)) &&
 hit 75390%num (ext 4 4 19145%num) &&
 hit 75389%num (ext 3 3 19145%num) &&
 hit 75388%num (bin Bcat (ref 75390%num) (ref 75389%num)) &&
 hit 75387%num (ext 2 2 19145%num) &&
 hit 75385%num (bin Bcat (ref 75388%num) (ref 75387%num)) &&
 hit 75381%num (bin Bcat (ref 75386%num) (ref 75385%num)) &&
 hit 75384%num (ext 5 5 75381%num) &&
 hit 75383%num (ext 0 0 75384%num) &&
 hit 75382%num (gate (ref 75383%num) (num 58 (ones 58)) (num 58 (zeros 58))) &&
 hit 74882%num (bin Bcat (ref 75382%num) (ref 75381%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74882 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74882%num 64 (term74882 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74882.
 move/andP:H=>[H L74882].
 move/andP:H=>[H L75382].
 move/andP:H=>[H L75383].
 move/andP:H=>[H L75384].
 move/andP:H=>[H L75381].
 move/andP:H=>[H L75385].
 move/andP:H=>[H L75387].
 move/andP:H=>[H L75388].
 move/andP:H=>[H L75389].
 move/andP:H=>[H L75390].
 move/andP:H=>[H L75386].
 move/andP:H=>[H L75391].
 move/andP:H=>[H L75392].
 move/andP:H=>[H L75393].
 rename H into L75394.
 have V75394:=raw snap _ _ _ _ L75394.
 have V75393:=raw snap _ _ _ _ L75393.
 have V75392:=cat2 snap _ _ _ _ _ _ _ L75392 V75394 V75393.
 have V75391:=raw snap _ _ _ _ L75391.
 have V75386:=cat2 snap _ _ _ _ _ _ _ L75386 V75392 V75391.
 have V75390:=raw snap _ _ _ _ L75390.
 have V75389:=raw snap _ _ _ _ L75389.
 have V75388:=cat2 snap _ _ _ _ _ _ _ L75388 V75390 V75389.
 have V75387:=raw snap _ _ _ _ L75387.
 have V75385:=cat2 snap _ _ _ _ _ _ _ L75385 V75388 V75387.
 have V75381:=cat2 snap _ _ _ _ _ _ _ L75381 V75386 V75385.
 have V75384:=slice snap _ _ _ _ _ _ L75384 V75381.
 have V75383:=slice snap _ _ _ _ _ _ L75383 V75384.
 have V75382:=extend snap _ _ _ _ _ L75382 V75383.
 have V74882:=cat2 snap _ _ _ _ _ _ _ L74882 V75382 V75381.
 exact V74882.
Qed.
Definition term74876 (b:bits) : bits := (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))).
Lemma check74876 : hit 75427%num (ext 12 12 19145%num) &&
 hit 75426%num (ext 6 6 19145%num) &&
 hit 75425%num (bin Bcat (ref 75427%num) (ref 75426%num)) &&
 hit 75424%num (ext 5 5 19145%num) &&
 hit 75419%num (bin Bcat (ref 75425%num) (ref 75424%num)) &&
 hit 75423%num (ext 4 4 19145%num) &&
 hit 75422%num (ext 3 3 19145%num) &&
 hit 75421%num (bin Bcat (ref 75423%num) (ref 75422%num)) &&
 hit 75420%num (ext 2 2 19145%num) &&
 hit 75418%num (bin Bcat (ref 75421%num) (ref 75420%num)) &&
 hit 74876%num (bin Bcat (ref 75419%num) (ref 75418%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74876 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74876%num 6 (term74876 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74876.
 move/andP:H=>[H L74876].
 move/andP:H=>[H L75418].
 move/andP:H=>[H L75420].
 move/andP:H=>[H L75421].
 move/andP:H=>[H L75422].
 move/andP:H=>[H L75423].
 move/andP:H=>[H L75419].
 move/andP:H=>[H L75424].
 move/andP:H=>[H L75425].
 move/andP:H=>[H L75426].
 rename H into L75427.
 have V75427:=raw snap _ _ _ _ L75427.
 have V75426:=raw snap _ _ _ _ L75426.
 have V75425:=cat2 snap _ _ _ _ _ _ _ L75425 V75427 V75426.
 have V75424:=raw snap _ _ _ _ L75424.
 have V75419:=cat2 snap _ _ _ _ _ _ _ L75419 V75425 V75424.
 have V75423:=raw snap _ _ _ _ L75423.
 have V75422:=raw snap _ _ _ _ L75422.
 have V75421:=cat2 snap _ _ _ _ _ _ _ L75421 V75423 V75422.
 have V75420:=raw snap _ _ _ _ L75420.
 have V75418:=cat2 snap _ _ _ _ _ _ _ L75418 V75421 V75420.
 have V74876:=cat2 snap _ _ _ _ _ _ _ L74876 V75419 V75418.
 exact V74876.
Qed.
Definition term74878 (b:bits) : bits := (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))).
Lemma check74878 : hit 75417%num (ext 12 12 19145%num) &&
 hit 75416%num (ext 6 6 19145%num) &&
 hit 75415%num (bin Bcat (ref 75417%num) (ref 75416%num)) &&
 hit 75414%num (ext 5 5 19145%num) &&
 hit 75409%num (bin Bcat (ref 75415%num) (ref 75414%num)) &&
 hit 75413%num (ext 4 4 19145%num) &&
 hit 75412%num (ext 3 3 19145%num) &&
 hit 75411%num (bin Bcat (ref 75413%num) (ref 75412%num)) &&
 hit 75410%num (ext 2 2 19145%num) &&
 hit 75408%num (bin Bcat (ref 75411%num) (ref 75410%num)) &&
 hit 74878%num (bin Bcat (ref 75409%num) (ref 75408%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74878 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74878%num 6 (term74878 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74878.
 move/andP:H=>[H L74878].
 move/andP:H=>[H L75408].
 move/andP:H=>[H L75410].
 move/andP:H=>[H L75411].
 move/andP:H=>[H L75412].
 move/andP:H=>[H L75413].
 move/andP:H=>[H L75409].
 move/andP:H=>[H L75414].
 move/andP:H=>[H L75415].
 move/andP:H=>[H L75416].
 rename H into L75417.
 have V75417:=raw snap _ _ _ _ L75417.
 have V75416:=raw snap _ _ _ _ L75416.
 have V75415:=cat2 snap _ _ _ _ _ _ _ L75415 V75417 V75416.
 have V75414:=raw snap _ _ _ _ L75414.
 have V75409:=cat2 snap _ _ _ _ _ _ _ L75409 V75415 V75414.
 have V75413:=raw snap _ _ _ _ L75413.
 have V75412:=raw snap _ _ _ _ L75412.
 have V75411:=cat2 snap _ _ _ _ _ _ _ L75411 V75413 V75412.
 have V75410:=raw snap _ _ _ _ L75410.
 have V75408:=cat2 snap _ _ _ _ _ _ _ L75408 V75411 V75410.
 have V74878:=cat2 snap _ _ _ _ _ _ _ L74878 V75409 V75408.
 exact V74878.
Qed.
Definition term74880 (b:bits) : bits := (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))).
Lemma check74880 : hit 75405%num (ext 12 12 19145%num) &&
 hit 75404%num (ext 6 6 19145%num) &&
 hit 75403%num (bin Bcat (ref 75405%num) (ref 75404%num)) &&
 hit 75402%num (ext 5 5 19145%num) &&
 hit 75397%num (bin Bcat (ref 75403%num) (ref 75402%num)) &&
 hit 75401%num (ext 4 4 19145%num) &&
 hit 75400%num (ext 3 3 19145%num) &&
 hit 75399%num (bin Bcat (ref 75401%num) (ref 75400%num)) &&
 hit 75398%num (ext 2 2 19145%num) &&
 hit 75396%num (bin Bcat (ref 75399%num) (ref 75398%num)) &&
 hit 74880%num (bin Bcat (ref 75397%num) (ref 75396%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74880 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74880%num 6 (term74880 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74880.
 move/andP:H=>[H L74880].
 move/andP:H=>[H L75396].
 move/andP:H=>[H L75398].
 move/andP:H=>[H L75399].
 move/andP:H=>[H L75400].
 move/andP:H=>[H L75401].
 move/andP:H=>[H L75397].
 move/andP:H=>[H L75402].
 move/andP:H=>[H L75403].
 move/andP:H=>[H L75404].
 rename H into L75405.
 have V75405:=raw snap _ _ _ _ L75405.
 have V75404:=raw snap _ _ _ _ L75404.
 have V75403:=cat2 snap _ _ _ _ _ _ _ L75403 V75405 V75404.
 have V75402:=raw snap _ _ _ _ L75402.
 have V75397:=cat2 snap _ _ _ _ _ _ _ L75397 V75403 V75402.
 have V75401:=raw snap _ _ _ _ L75401.
 have V75400:=raw snap _ _ _ _ L75400.
 have V75399:=cat2 snap _ _ _ _ _ _ _ L75399 V75401 V75400.
 have V75398:=raw snap _ _ _ _ L75398.
 have V75396:=cat2 snap _ _ _ _ _ _ _ L75396 V75399 V75398.
 have V74880:=cat2 snap _ _ _ _ _ _ _ L74880 V75397 V75396.
 exact V74880.
Qed.
Definition term55636 (b:bits) : bits := ((zeros 2++((((extract 6 6 b)++(extract 5 5 b))++((extract 11 11 b)++(extract 12 12 b)))++(((extract 7 7 b)++(extract 8 8 b))++((extract 9 9 b)++(extract 10 10 b)))))++zeros 54).
Lemma check55636 : hit 55644%num (ext 10 10 19145%num) &&
 hit 55643%num (ext 9 9 19145%num) &&
 hit 55642%num (bin Bcat (ref 55644%num) (ref 55643%num)) &&
 hit 55646%num (ext 8 8 19145%num) &&
 hit 55645%num (ext 7 7 19145%num) &&
 hit 55641%num (bin Bcat (ref 55646%num) (ref 55645%num)) &&
 hit 55640%num (bin Bcat (ref 55642%num) (ref 55641%num)) &&
 hit 55650%num (ext 12 12 19145%num) &&
 hit 55649%num (ext 11 11 19145%num) &&
 hit 55648%num (bin Bcat (ref 55650%num) (ref 55649%num)) &&
 hit 55652%num (ext 5 5 19145%num) &&
 hit 55651%num (ext 6 6 19145%num) &&
 hit 55647%num (bin Bcat (ref 55652%num) (ref 55651%num)) &&
 hit 55639%num (bin Bcat (ref 55648%num) (ref 55647%num)) &&
 hit 55638%num (bin Bcat (ref 55640%num) (ref 55639%num)) &&
 hit 55637%num (bin Bcat (ref 55638%num) (num 2 (zeros 2))) &&
 hit 55636%num (bin Bcat (num 54 (zeros 54)) (ref 55637%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload55636 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 55636%num 64 (term55636 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check55636.
 move/andP:H=>[H L55636].
 move/andP:H=>[H L55637].
 move/andP:H=>[H L55638].
 move/andP:H=>[H L55639].
 move/andP:H=>[H L55647].
 move/andP:H=>[H L55651].
 move/andP:H=>[H L55652].
 move/andP:H=>[H L55648].
 move/andP:H=>[H L55649].
 move/andP:H=>[H L55650].
 move/andP:H=>[H L55640].
 move/andP:H=>[H L55641].
 move/andP:H=>[H L55645].
 move/andP:H=>[H L55646].
 move/andP:H=>[H L55642].
 move/andP:H=>[H L55643].
 rename H into L55644.
 have V55644:=raw snap _ _ _ _ L55644.
 have V55643:=raw snap _ _ _ _ L55643.
 have V55642:=cat2 snap _ _ _ _ _ _ _ L55642 V55644 V55643.
 have V55646:=raw snap _ _ _ _ L55646.
 have V55645:=raw snap _ _ _ _ L55645.
 have V55641:=cat2 snap _ _ _ _ _ _ _ L55641 V55646 V55645.
 have V55640:=cat2 snap _ _ _ _ _ _ _ L55640 V55642 V55641.
 have V55650:=raw snap _ _ _ _ L55650.
 have V55649:=raw snap _ _ _ _ L55649.
 have V55648:=cat2 snap _ _ _ _ _ _ _ L55648 V55650 V55649.
 have V55652:=raw snap _ _ _ _ L55652.
 have V55651:=raw snap _ _ _ _ L55651.
 have V55647:=cat2 snap _ _ _ _ _ _ _ L55647 V55652 V55651.
 have V55639:=cat2 snap _ _ _ _ _ _ _ L55639 V55648 V55647.
 have V55638:=cat2 snap _ _ _ _ _ _ _ L55638 V55640 V55639.
 have V55637:=shift snap _ _ _ _ _ L55637 V55638.
 have V55636:=pad snap _ _ _ _ _ L55636 V55637.
 exact V55636.
Qed.
Definition term55675 (b:bits) : bits := ((zeros 4++(((extract 6 6 b)++((extract 2 2 b)++(extract 5 5 b)))++((extract 3 3 b)++((extract 4 4 b)++(extract 12 12 b)))))++(sign 54 (extract 0 0 (extract 9 9 (zeros 4++(((extract 6 6 b)++((extract 2 2 b)++(extract 5 5 b)))++((extract 3 3 b)++((extract 4 4 b)++(extract 12 12 b))))))))).
Lemma check55675 : hit 55686%num (ext 12 12 19145%num) &&
 hit 55685%num (ext 4 4 19145%num) &&
 hit 55684%num (bin Bcat (ref 55686%num) (ref 55685%num)) &&
 hit 55683%num (ext 3 3 19145%num) &&
 hit 55682%num (bin Bcat (ref 55684%num) (ref 55683%num)) &&
 hit 55690%num (ext 5 5 19145%num) &&
 hit 55689%num (ext 2 2 19145%num) &&
 hit 55688%num (bin Bcat (ref 55690%num) (ref 55689%num)) &&
 hit 55687%num (ext 6 6 19145%num) &&
 hit 55681%num (bin Bcat (ref 55688%num) (ref 55687%num)) &&
 hit 55680%num (bin Bcat (ref 55682%num) (ref 55681%num)) &&
 hit 55676%num (bin Bcat (ref 55680%num) (num 4 (zeros 4))) &&
 hit 55679%num (ext 9 9 55676%num) &&
 hit 55678%num (ext 0 0 55679%num) &&
 hit 55677%num (gate (ref 55678%num) (num 54 (ones 54)) (num 54 (zeros 54))) &&
 hit 55675%num (bin Bcat (ref 55677%num) (ref 55676%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload55675 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 55675%num 64 (term55675 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check55675.
 move/andP:H=>[H L55675].
 move/andP:H=>[H L55677].
 move/andP:H=>[H L55678].
 move/andP:H=>[H L55679].
 move/andP:H=>[H L55676].
 move/andP:H=>[H L55680].
 move/andP:H=>[H L55681].
 move/andP:H=>[H L55687].
 move/andP:H=>[H L55688].
 move/andP:H=>[H L55689].
 move/andP:H=>[H L55690].
 move/andP:H=>[H L55682].
 move/andP:H=>[H L55683].
 move/andP:H=>[H L55684].
 move/andP:H=>[H L55685].
 rename H into L55686.
 have V55686:=raw snap _ _ _ _ L55686.
 have V55685:=raw snap _ _ _ _ L55685.
 have V55684:=cat2 snap _ _ _ _ _ _ _ L55684 V55686 V55685.
 have V55683:=raw snap _ _ _ _ L55683.
 have V55682:=cat2 snap _ _ _ _ _ _ _ L55682 V55684 V55683.
 have V55690:=raw snap _ _ _ _ L55690.
 have V55689:=raw snap _ _ _ _ L55689.
 have V55688:=cat2 snap _ _ _ _ _ _ _ L55688 V55690 V55689.
 have V55687:=raw snap _ _ _ _ L55687.
 have V55681:=cat2 snap _ _ _ _ _ _ _ L55681 V55688 V55687.
 have V55680:=cat2 snap _ _ _ _ _ _ _ L55680 V55682 V55681.
 have V55676:=shift snap _ _ _ _ _ L55676 V55680.
 have V55679:=slice snap _ _ _ _ _ _ L55679 V55676.
 have V55678:=slice snap _ _ _ _ _ _ L55678 V55679.
 have V55677:=extend snap _ _ _ _ _ L55677 V55678.
 have V55675:=cat2 snap _ _ _ _ _ _ _ L55675 V55677 V55676.
 exact V55675.
Qed.
Definition term55809 (b:bits) : bits := ((((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b))))++(sign 58 (extract 0 0 (extract 5 5 (((extract 2 2 b)++((extract 3 3 b)++(extract 4 4 b)))++((extract 5 5 b)++((extract 6 6 b)++(extract 12 12 b)))))))).
Lemma check55809 : hit 55851%num (ext 12 12 19145%num) &&
 hit 55850%num (ext 6 6 19145%num) &&
 hit 55849%num (bin Bcat (ref 55851%num) (ref 55850%num)) &&
 hit 55848%num (ext 5 5 19145%num) &&
 hit 55847%num (bin Bcat (ref 55849%num) (ref 55848%num)) &&
 hit 55855%num (ext 4 4 19145%num) &&
 hit 55854%num (ext 3 3 19145%num) &&
 hit 55853%num (bin Bcat (ref 55855%num) (ref 55854%num)) &&
 hit 55852%num (ext 2 2 19145%num) &&
 hit 55846%num (bin Bcat (ref 55853%num) (ref 55852%num)) &&
 hit 55842%num (bin Bcat (ref 55847%num) (ref 55846%num)) &&
 hit 55845%num (ext 5 5 55842%num) &&
 hit 55844%num (ext 0 0 55845%num) &&
 hit 55843%num (gate (ref 55844%num) (num 58 (ones 58)) (num 58 (zeros 58))) &&
 hit 55809%num (bin Bcat (ref 55843%num) (ref 55842%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload55809 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 55809%num 64 (term55809 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check55809.
 move/andP:H=>[H L55809].
 move/andP:H=>[H L55843].
 move/andP:H=>[H L55844].
 move/andP:H=>[H L55845].
 move/andP:H=>[H L55842].
 move/andP:H=>[H L55846].
 move/andP:H=>[H L55852].
 move/andP:H=>[H L55853].
 move/andP:H=>[H L55854].
 move/andP:H=>[H L55855].
 move/andP:H=>[H L55847].
 move/andP:H=>[H L55848].
 move/andP:H=>[H L55849].
 move/andP:H=>[H L55850].
 rename H into L55851.
 have V55851:=raw snap _ _ _ _ L55851.
 have V55850:=raw snap _ _ _ _ L55850.
 have V55849:=cat2 snap _ _ _ _ _ _ _ L55849 V55851 V55850.
 have V55848:=raw snap _ _ _ _ L55848.
 have V55847:=cat2 snap _ _ _ _ _ _ _ L55847 V55849 V55848.
 have V55855:=raw snap _ _ _ _ L55855.
 have V55854:=raw snap _ _ _ _ L55854.
 have V55853:=cat2 snap _ _ _ _ _ _ _ L55853 V55855 V55854.
 have V55852:=raw snap _ _ _ _ L55852.
 have V55846:=cat2 snap _ _ _ _ _ _ _ L55846 V55853 V55852.
 have V55842:=cat2 snap _ _ _ _ _ _ _ L55842 V55847 V55846.
 have V55845:=slice snap _ _ _ _ _ _ L55845 V55842.
 have V55844:=slice snap _ _ _ _ _ _ L55844 V55845.
 have V55843:=extend snap _ _ _ _ _ L55843 V55844.
 have V55809:=cat2 snap _ _ _ _ _ _ _ L55809 V55843 V55842.
 exact V55809.
Qed.
Definition term74894 (b:bits) : bits := ((zeros 2++(((extract 6 6 b)++(extract 10 10 b))++((extract 11 11 b)++((extract 12 12 b)++(extract 5 5 b)))))++zeros 57).
Lemma check74894 : hit 75279%num (ext 5 5 19145%num) &&
 hit 75278%num (ext 12 12 19145%num) &&
 hit 75277%num (bin Bcat (ref 75279%num) (ref 75278%num)) &&
 hit 75276%num (ext 11 11 19145%num) &&
 hit 75273%num (bin Bcat (ref 75277%num) (ref 75276%num)) &&
 hit 75275%num (ext 10 10 19145%num) &&
 hit 75274%num (ext 6 6 19145%num) &&
 hit 75272%num (bin Bcat (ref 75275%num) (ref 75274%num)) &&
 hit 75271%num (bin Bcat (ref 75273%num) (ref 75272%num)) &&
 hit 75270%num (bin Bcat (ref 75271%num) (num 2 (zeros 2))) &&
 hit 74894%num (bin Bcat (num 57 (zeros 57)) (ref 75270%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74894 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74894%num 64 (term74894 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74894.
 move/andP:H=>[H L74894].
 move/andP:H=>[H L75270].
 move/andP:H=>[H L75271].
 move/andP:H=>[H L75272].
 move/andP:H=>[H L75274].
 move/andP:H=>[H L75275].
 move/andP:H=>[H L75273].
 move/andP:H=>[H L75276].
 move/andP:H=>[H L75277].
 move/andP:H=>[H L75278].
 rename H into L75279.
 have V75279:=raw snap _ _ _ _ L75279.
 have V75278:=raw snap _ _ _ _ L75278.
 have V75277:=cat2 snap _ _ _ _ _ _ _ L75277 V75279 V75278.
 have V75276:=raw snap _ _ _ _ L75276.
 have V75273:=cat2 snap _ _ _ _ _ _ _ L75273 V75277 V75276.
 have V75275:=raw snap _ _ _ _ L75275.
 have V75274:=raw snap _ _ _ _ L75274.
 have V75272:=cat2 snap _ _ _ _ _ _ _ L75272 V75275 V75274.
 have V75271:=cat2 snap _ _ _ _ _ _ _ L75271 V75273 V75272.
 have V75270:=shift snap _ _ _ _ _ L75270 V75271.
 have V74894:=pad snap _ _ _ _ _ L74894 V75270.
 exact V74894.
Qed.
Definition term74898 (b:bits) : bits := ((zeros 2++(((extract 4 4 b)++((extract 5 5 b)++(extract 6 6 b)))++((extract 12 12 b)++((extract 2 2 b)++(extract 3 3 b)))))++zeros 56).
Lemma check74898 : hit 75252%num (ext 3 3 19145%num) &&
 hit 75251%num (ext 2 2 19145%num) &&
 hit 75250%num (bin Bcat (ref 75252%num) (ref 75251%num)) &&
 hit 75249%num (ext 12 12 19145%num) &&
 hit 75244%num (bin Bcat (ref 75250%num) (ref 75249%num)) &&
 hit 75248%num (ext 6 6 19145%num) &&
 hit 75247%num (ext 5 5 19145%num) &&
 hit 75246%num (bin Bcat (ref 75248%num) (ref 75247%num)) &&
 hit 75245%num (ext 4 4 19145%num) &&
 hit 75243%num (bin Bcat (ref 75246%num) (ref 75245%num)) &&
 hit 75242%num (bin Bcat (ref 75244%num) (ref 75243%num)) &&
 hit 75241%num (bin Bcat (ref 75242%num) (num 2 (zeros 2))) &&
 hit 74898%num (bin Bcat (num 56 (zeros 56)) (ref 75241%num)).
Proof. vm_compute;reflexivity. Qed.
Theorem payload74898 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 good te (C.current_values state) 74898%num 64 (term74898 (Store.acc 19145%num (C.current_values state))).
Proof.
 have H:=check74898.
 move/andP:H=>[H L74898].
 move/andP:H=>[H L75241].
 move/andP:H=>[H L75242].
 move/andP:H=>[H L75243].
 move/andP:H=>[H L75245].
 move/andP:H=>[H L75246].
 move/andP:H=>[H L75247].
 move/andP:H=>[H L75248].
 move/andP:H=>[H L75244].
 move/andP:H=>[H L75249].
 move/andP:H=>[H L75250].
 move/andP:H=>[H L75251].
 rename H into L75252.
 have V75252:=raw snap _ _ _ _ L75252.
 have V75251:=raw snap _ _ _ _ L75251.
 have V75250:=cat2 snap _ _ _ _ _ _ _ L75250 V75252 V75251.
 have V75249:=raw snap _ _ _ _ L75249.
 have V75244:=cat2 snap _ _ _ _ _ _ _ L75244 V75250 V75249.
 have V75248:=raw snap _ _ _ _ L75248.
 have V75247:=raw snap _ _ _ _ L75247.
 have V75246:=cat2 snap _ _ _ _ _ _ _ L75246 V75248 V75247.
 have V75245:=raw snap _ _ _ _ L75245.
 have V75243:=cat2 snap _ _ _ _ _ _ _ L75243 V75246 V75245.
 have V75242:=cat2 snap _ _ _ _ _ _ _ L75242 V75244 V75243.
 have V75241:=shift snap _ _ _ _ _ L75241 V75242.
 have V74898:=pad snap _ _ _ _ _ L74898 V75241.
 exact V74898.
Qed.
Print Assumptions payload74898.
End RFJointBitsRef.
