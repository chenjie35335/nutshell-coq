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
From NutFixed Require Import CSRPortReserved CSRPortIRQMasks CSRPortWindow.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortData.CSRPortData
 CSRPortSilent.CSRPortSilent CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow.
From NutFixed Require CSRPortIRQClosure.
Module CSRPortGuardShape.
Definition shape m x:=size m=64 /\ exists z,size z=64 /\ x=andB z m.
Lemma wide m x:shape m x -> size x=64.
Proof. move=> [M [z [Z ->]]]. by rewrite size_andB M Z. Qed.
Lemma stable m x:shape m x -> norm x=x.
Proof. move=> H. exact (dut_fit_at_width _ _ (wide _ _ H)). Qed.
Lemma assoc a b c:size a=size b -> size a=size c ->
 andB (andB a b) c=andB a (andB b c).
Proof.
 elim:a b c=>[|x a IH] [|y b] [|z c] //.
 move=> H K. rewrite !andB_cons. by rewrite andbA (IH b c (Nat.succ_inj _ _ H) (Nat.succ_inj _ _ K)).
Qed.
Lemma same a:andB a a=a.
Proof. elim:a=>[|x a IH];first reflexivity. by rewrite andB_cons andbb IH. Qed.
Lemma opposite a:andB a (invB a)=zeros (size a).
Proof. elim:a=>[|x a IH];first reflexivity. by rewrite invB_cons andB_cons IH;case:x. Qed.
Lemma empty m x y:shape m x -> size y=64 -> andB m y=zeros 64 -> inter x y=zeros 64.
Proof.
 move=> [M [z [Z ->]]] Y Mask. unfold inter.
 rewrite (assoc _ _ _ (Logic.eq_trans Z (Logic.eq_sym M)) (Logic.eq_trans Z (Logic.eq_sym Y))) Mask.
 have H:=andB0 z. rewrite Z in H. by rewrite H.
Qed.
Lemma outside m x:shape m x -> inter x (invert m)=zeros 64.
Proof.
 move=> H. have L:=proj1 H. have S:size (invB m)=64 by rewrite size_invB L.
 rewrite /invert /norm (dut_fit_at_width _ _ S). apply (empty _ _ _ H S). by rewrite opposite L.
Qed.
Lemma retained m x:shape m x -> inter (norm x) m=norm x.
Proof.
 move=> H. rewrite (stable _ _ H). have Len:=wide _ _ H.
 unfold inter. move:H Len=> [M [z [Z ->]]] Len.
 rewrite (assoc _ _ _ (Logic.eq_trans Z (Logic.eq_sym M)) (Logic.eq_trans Z (Logic.eq_sym M))) same.
 exact (dut_fit_at_width _ _ Len).
Qed.
Lemma merged m x z:shape m x -> shape m (merge m x z).
Proof.
 move=> H. have M:=proj1 H.
 rewrite /merge (outside _ _ H) (CSRPortIRQClosure.CSRPortIRQClosure.masked z m M).
 unfold CSRPortIRQClosure.CSRPortIRQClosure.cut,union.
 have Len:size (andB (low 64 z) m)=64 by rewrite size_andB size_low M.
 have Zero:=or0B (andB (low 64 z) m). rewrite Len in Zero.
 rewrite Zero /norm (dut_fit_at_width _ _ Len).
 split;first exact M. exists (low 64 z). by rewrite size_low.
Qed.
Lemma vec x:shape vec_mask x -> nth false x 1=false.
Proof. move=> [_ [[|a [|b z]] [Len ->]]];try discriminate. by rewrite !andB_cons andbF. Qed.
Print Assumptions merged.
Print Assumptions vec.
End CSRPortGuardShape.
