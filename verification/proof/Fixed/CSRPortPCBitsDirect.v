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
Module CSRPortPCBitsDirect.
Import CSRRead RFJointBits CSRPortPCBitsMux.CSRPortPCBitsMux RFCSRFormat.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma l85690 p:hit (pick p 85690%num 84305%num) (ext 31 31 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85689 p:hit (pick p 85689%num 84304%num) (ext 19 12 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85688 p:hit (pick p 85688%num 84303%num) (bin Bcat (ref (pick p 85690%num 84305%num)) (ref (pick p 85689%num 84304%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85687 p:hit (pick p 85687%num 84302%num) (ext 20 20 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85686 p:hit (pick p 85686%num 84301%num) (bin Bcat (ref (pick p 85688%num 84303%num)) (ref (pick p 85687%num 84302%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85691 p:hit (pick p 85691%num 84306%num) (ext 30 21 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85685 p:hit (pick p 85685%num 84300%num) (bin Bcat (ref (pick p 85691%num 84306%num)) (num 1 (zeros 1))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85681 p:hit (pick p 85681%num 84296%num) (bin Bcat (ref (pick p 85686%num 84301%num)) (ref (pick p 85685%num 84300%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85684 p:hit (pick p 85684%num 84299%num) (ext 20 20 (pick p 85681%num 84296%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85683 p:hit (pick p 85683%num 84298%num) (ext 0 0 (pick p 85684%num 84299%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85682 p:hit (pick p 85682%num 84297%num) (gate (ref (pick p 85683%num 84298%num)) (num 43 (ones 43)) (num 43 (zeros 43))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85669 p:hit (pick p 85669%num 84284%num) (bin Bcat (ref (pick p 85682%num 84297%num)) (ref (pick p 85681%num 84296%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition term85669 (u:Store.t) (b:bits):bits:=(((zeros 1++(extract 30 21 b))++((extract 20 20 b)++((extract 19 12 b)++(extract 31 31 b))))++(sign 43 (extract 0 0 (extract 20 20 ((zeros 1++(extract 30 21 b))++((extract 20 20 b)++((extract 19 12 b)++(extract 31 31 b)))))))).
Lemma l85706 p:hit (pick p 85706%num 84321%num) (ext 31 31 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85705 p:hit (pick p 85705%num 84320%num) (ext 7 7 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85704 p:hit (pick p 85704%num 84319%num) (bin Bcat (ref (pick p 85706%num 84321%num)) (ref (pick p 85705%num 84320%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85703 p:hit (pick p 85703%num 84318%num) (ext 30 25 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85702 p:hit (pick p 85702%num 84317%num) (bin Bcat (ref (pick p 85704%num 84319%num)) (ref (pick p 85703%num 84318%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85707 p:hit (pick p 85707%num 84322%num) (ext 11 8 (pick p 83858%num 83813%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85701 p:hit (pick p 85701%num 84316%num) (bin Bcat (ref (pick p 85707%num 84322%num)) (num 1 (zeros 1))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85697 p:hit (pick p 85697%num 84312%num) (bin Bcat (ref (pick p 85702%num 84317%num)) (ref (pick p 85701%num 84316%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85700 p:hit (pick p 85700%num 84315%num) (ext 12 12 (pick p 85697%num 84312%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85699 p:hit (pick p 85699%num 84314%num) (ext 0 0 (pick p 85700%num 84315%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85698 p:hit (pick p 85698%num 84313%num) (gate (ref (pick p 85699%num 84314%num)) (num 51 (ones 51)) (num 51 (zeros 51))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma l85673 p:hit (pick p 85673%num 84288%num) (bin Bcat (ref (pick p 85698%num 84313%num)) (ref (pick p 85697%num 84312%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition term85673 (u:Store.t) (b:bits):bits:=(((zeros 1++(extract 11 8 b))++((extract 30 25 b)++((extract 7 7 b)++(extract 31 31 b))))++(sign 51 (extract 0 0 (extract 12 12 ((zeros 1++(extract 11 8 b))++((extract 30 25 b)++((extract 7 7 b)++(extract 31 31 b)))))))).
Local Opaque dictionary.
Theorem values {choices phase states state te} (snap:S.snapshot choices phase states state te) p:
 let u:=C.current_values state in
 good te u (pick p 85669%num 84284%num) 64 (term85669 u (Store.acc (pick p 83858%num 83813%num) u)) /\
 good te u (pick p 85673%num 84288%num) 64 (term85673 u (Store.acc (pick p 83858%num 83813%num) u)).
Proof.
 move=> u.
 have v85690:=raw snap _ _ _ _ (l85690 p).
 have v85689:=raw snap _ _ _ _ (l85689 p).
 have v85688:=cat2 snap _ _ _ _ _ _ _ (l85688 p) v85690 v85689.
 have v85687:=raw snap _ _ _ _ (l85687 p).
 have v85686:=cat2 snap _ _ _ _ _ _ _ (l85686 p) v85688 v85687.
 have v85691:=raw snap _ _ _ _ (l85691 p).
 have v85685:=shift snap _ _ _ _ _ (l85685 p) v85691.
 have v85681:=cat2 snap _ _ _ _ _ _ _ (l85681 p) v85686 v85685.
 have v85684:=slice snap _ _ _ _ _ _ (l85684 p) v85681.
 have v85683:=slice snap _ _ _ _ _ _ (l85683 p) v85684.
 have v85682:=extend snap _ _ _ _ _ (l85682 p) v85683.
 have v85669:=cat2 snap _ _ _ _ _ _ _ (l85669 p) v85682 v85681.
 have v85706:=raw snap _ _ _ _ (l85706 p).
 have v85705:=raw snap _ _ _ _ (l85705 p).
 have v85704:=cat2 snap _ _ _ _ _ _ _ (l85704 p) v85706 v85705.
 have v85703:=raw snap _ _ _ _ (l85703 p).
 have v85702:=cat2 snap _ _ _ _ _ _ _ (l85702 p) v85704 v85703.
 have v85707:=raw snap _ _ _ _ (l85707 p).
 have v85701:=shift snap _ _ _ _ _ (l85701 p) v85707.
 have v85697:=cat2 snap _ _ _ _ _ _ _ (l85697 p) v85702 v85701.
 have v85700:=slice snap _ _ _ _ _ _ (l85700 p) v85697.
 have v85699:=slice snap _ _ _ _ _ _ (l85699 p) v85700.
 have v85698:=extend snap _ _ _ _ _ (l85698 p) v85699.
 have v85673:=cat2 snap _ _ _ _ _ _ _ (l85673 p) v85698 v85697.
 split;first exact v85669.
 exact v85673.
Qed.
Print Assumptions values.
End CSRPortPCBitsDirect.
