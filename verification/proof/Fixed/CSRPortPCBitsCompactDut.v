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
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import CSRPortPCBitsMux RFPortCSRFormat.
Module CSRPortPCBitsCompactDut.
Import CSRRead RFJointBits CSRPortPCBitsMux.CSRPortPCBitsMux RFCSRFormat.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma l85596 p:hit (pick p 85596%num 84211%num) (ext 12 12 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85595 p:hit (pick p 85595%num 84210%num) (ext 6 5 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85594 p:hit (pick p 85594%num 84209%num) (bin Bcat (ref (pick p 85596%num 84211%num)) (ref (pick p 85595%num 84210%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85593 p:hit (pick p 85593%num 84208%num) (ext 2 2 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85592 p:hit (pick p 85592%num 84207%num) (bin Bcat (ref (pick p 85594%num 84209%num)) (ref (pick p 85593%num 84208%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85599 p:hit (pick p 85599%num 84214%num) (ext 11 10 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85598 p:hit (pick p 85598%num 84213%num) (ext 4 3 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85597 p:hit (pick p 85597%num 84212%num) (bin Bcat (ref (pick p 85599%num 84214%num)) (ref (pick p 85598%num 84213%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85591 p:hit (pick p 85591%num 84206%num) (bin Bcat (ref (pick p 85597%num 84212%num)) (num 1 (zeros 1))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85587 p:hit (pick p 85587%num 84202%num) (bin Bcat (ref (pick p 85592%num 84207%num)) (ref (pick p 85591%num 84206%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85590 p:hit (pick p 85590%num 84205%num) (ext 8 8 (pick p 85587%num 84202%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85589 p:hit (pick p 85589%num 84204%num) (ext 0 0 (pick p 85590%num 84205%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85588 p:hit (pick p 85588%num 84203%num) (gate (ref (pick p 85589%num 84204%num)) (num 55 (ones 55)) (num 55 (zeros 55))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85525 p:hit (pick p 85525%num 84140%num) (bin Bcat (ref (pick p 85588%num 84203%num)) (ref (pick p 85587%num 84202%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition term85525 (u:Store.t) (b:bits):bits:=(((zeros 1++((extract 4 3 b)++(extract 11 10 b)))++((extract 2 2 b)++((extract 6 5 b)++(extract 12 12 b))))++(sign 55 (extract 0 0 (extract 8 8 ((zeros 1++((extract 4 3 b)++(extract 11 10 b)))++((extract 2 2 b)++((extract 6 5 b)++(extract 12 12 b)))))))).
Lemma l85611 p:hit (pick p 85611%num 84226%num) (ext 12 12 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85610 p:hit (pick p 85610%num 84225%num) (ext 8 8 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85609 p:hit (pick p 85609%num 84224%num) (bin Bcat (ref (pick p 85611%num 84226%num)) (ref (pick p 85610%num 84225%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85608 p:hit (pick p 85608%num 84223%num) (ext 10 9 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85607 p:hit (pick p 85607%num 84222%num) (bin Bcat (ref (pick p 85609%num 84224%num)) (ref (pick p 85608%num 84223%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85613 p:hit (pick p 85613%num 84228%num) (ext 6 6 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85612 p:hit (pick p 85612%num 84227%num) (ext 7 7 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85606 p:hit (pick p 85606%num 84221%num) (bin Bcat (ref (pick p 85613%num 84228%num)) (ref (pick p 85612%num 84227%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85605 p:hit (pick p 85605%num 84220%num) (bin Bcat (ref (pick p 85607%num 84222%num)) (ref (pick p 85606%num 84221%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85617 p:hit (pick p 85617%num 84232%num) (ext 2 2 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85616 p:hit (pick p 85616%num 84231%num) (ext 11 11 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85615 p:hit (pick p 85615%num 84230%num) (bin Bcat (ref (pick p 85617%num 84232%num)) (ref (pick p 85616%num 84231%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85618 p:hit (pick p 85618%num 84233%num) (ext 5 3 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85614 p:hit (pick p 85614%num 84229%num) (bin Bcat (ref (pick p 85618%num 84233%num)) (num 1 (zeros 1))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85604 p:hit (pick p 85604%num 84219%num) (bin Bcat (ref (pick p 85615%num 84230%num)) (ref (pick p 85614%num 84229%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85600 p:hit (pick p 85600%num 84215%num) (bin Bcat (ref (pick p 85605%num 84220%num)) (ref (pick p 85604%num 84219%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85603 p:hit (pick p 85603%num 84218%num) (ext 11 11 (pick p 85600%num 84215%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85602 p:hit (pick p 85602%num 84217%num) (ext 0 0 (pick p 85603%num 84218%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85601 p:hit (pick p 85601%num 84216%num) (gate (ref (pick p 85602%num 84217%num)) (num 52 (ones 52)) (num 52 (zeros 52))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85527 p:hit (pick p 85527%num 84142%num) (bin Bcat (ref (pick p 85601%num 84216%num)) (ref (pick p 85600%num 84215%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition term85527 (u:Store.t) (b:bits):bits:=((((zeros 1++(extract 5 3 b))++((extract 11 11 b)++(extract 2 2 b)))++(((extract 7 7 b)++(extract 6 6 b))++((extract 10 9 b)++((extract 8 8 b)++(extract 12 12 b)))))++(sign 52 (extract 0 0 (extract 11 11 (((zeros 1++(extract 5 3 b))++((extract 11 11 b)++(extract 2 2 b)))++(((extract 7 7 b)++(extract 6 6 b))++((extract 10 9 b)++((extract 8 8 b)++(extract 12 12 b))))))))).
Local Opaque dictionary.
Theorem values {choices phase states state te} (snap:S.snapshot choices phase states state te) p:
 let u:=C.current_values state in
 good te u (pick p 85525%num 84140%num) 64 (term85525 u (Store.acc (pick p 83858%num 83813%num) u)) /\
 good te u (pick p 85527%num 84142%num) 64 (term85527 u (Store.acc (pick p 83858%num 83813%num) u)).
Proof.
 move=> u.
 have v85596:=raw snap _ _ _ _ (l85596 p).
 have v85595:=raw snap _ _ _ _ (l85595 p).
 have v85594:=cat2 snap _ _ _ _ _ _ _ (l85594 p) v85596 v85595.
 have v85593:=raw snap _ _ _ _ (l85593 p).
 have v85592:=cat2 snap _ _ _ _ _ _ _ (l85592 p) v85594 v85593.
 have v85599:=raw snap _ _ _ _ (l85599 p).
 have v85598:=raw snap _ _ _ _ (l85598 p).
 have v85597:=cat2 snap _ _ _ _ _ _ _ (l85597 p) v85599 v85598.
 have v85591:=shift snap _ _ _ _ _ (l85591 p) v85597.
 have v85587:=cat2 snap _ _ _ _ _ _ _ (l85587 p) v85592 v85591.
 have v85590:=slice snap _ _ _ _ _ _ (l85590 p) v85587.
 have v85589:=slice snap _ _ _ _ _ _ (l85589 p) v85590.
 have v85588:=extend snap _ _ _ _ _ (l85588 p) v85589.
 have v85525:=cat2 snap _ _ _ _ _ _ _ (l85525 p) v85588 v85587.
 have v85611:=raw snap _ _ _ _ (l85611 p).
 have v85610:=raw snap _ _ _ _ (l85610 p).
 have v85609:=cat2 snap _ _ _ _ _ _ _ (l85609 p) v85611 v85610.
 have v85608:=raw snap _ _ _ _ (l85608 p).
 have v85607:=cat2 snap _ _ _ _ _ _ _ (l85607 p) v85609 v85608.
 have v85613:=raw snap _ _ _ _ (l85613 p).
 have v85612:=raw snap _ _ _ _ (l85612 p).
 have v85606:=cat2 snap _ _ _ _ _ _ _ (l85606 p) v85613 v85612.
 have v85605:=cat2 snap _ _ _ _ _ _ _ (l85605 p) v85607 v85606.
 have v85617:=raw snap _ _ _ _ (l85617 p).
 have v85616:=raw snap _ _ _ _ (l85616 p).
 have v85615:=cat2 snap _ _ _ _ _ _ _ (l85615 p) v85617 v85616.
 have v85618:=raw snap _ _ _ _ (l85618 p).
 have v85614:=shift snap _ _ _ _ _ (l85614 p) v85618.
 have v85604:=cat2 snap _ _ _ _ _ _ _ (l85604 p) v85615 v85614.
 have v85600:=cat2 snap _ _ _ _ _ _ _ (l85600 p) v85605 v85604.
 have v85603:=slice snap _ _ _ _ _ _ (l85603 p) v85600.
 have v85602:=slice snap _ _ _ _ _ _ (l85602 p) v85603.
 have v85601:=extend snap _ _ _ _ _ (l85601 p) v85602.
 have v85527:=cat2 snap _ _ _ _ _ _ _ (l85527 p) v85601 v85600.
 split;first exact v85525.
 exact v85527.
Qed.
Print Assumptions values.
End CSRPortPCBitsCompactDut.
