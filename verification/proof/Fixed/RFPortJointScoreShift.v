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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointScoreBits RFPortForwardBank RFPortJointNoAGates.
From NutProof Require MstatusBitProjection.
Module RFJointScoreShift.
Import CSRRead RFJointBits.
Definition index (r:bool):=if r then 81408%num else 81412%num.
Definition shifted (r:bool):=if r then 81409%num else 81413%num.
Definition extract_index r:=ext 0 0 (shifted r).
Lemma probe r : hit (index r) (extract_index r).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma stage r : hit (shifted r) (bin Bdshr (ref 81183%num) (ref (RFForwardBank.src r))).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma bank: check_wire S.table S.base 81183%num 32.
Proof. vm_compute;reflexivity. Qed.
Lemma lsb b:extract 0 0 b=[::nth false b 0].
Proof. rewrite /extract. change (high 1 (low 1 b)=[::nth false b 0]).
 by case:b=>[|a b];rewrite ?low1_cons. Qed.
Lemma range b:size b=5 -> to_nat b<32.
Proof.
 move=> W. have M:all (fun b=>to_nat b<32) (RFJointNoAGates.words 5) by vm_compute;reflexivity.
 exact (allP M b (RFJointNoAGates.listed _ _ W)).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Theorem at_source {choices phase states state te} (snap:S.snapshot choices phase states state te) r :
 let s:=C.current_values state in size (Store.acc 81183%num s)=32 ->
 good te s (index r) 1 [::nth false (Store.acc 81183%num s) (to_nat (Store.acc (RFForwardBank.src r) s))].
Proof.
 move=> s W.
 have H:=raw snap (index r) (shifted r) 0 0 (probe r).
 have [_ A]:=read snap _ _ (stage r) Logic.eq_refl.
 unfold bin,ref in A. rewrite LoExpressionFacts.value_binary !T.value_ref in A.
 cbn [E.type_of_fexpr] in A. rewrite (wire snap _ _ bank) (RFForwardBank.src_t snap r) in A.
 change (Store.acc (shifted r) s=C.fit (Fuint 32) (shrB (to_nat (Store.acc (RFForwardBank.src r) s)) (Store.acc 81183%num s))) in A.
 have N:=range _ (RFForwardBank.index_width snap r).
 rewrite A lsb (MstatusBitProjection.MstatusBitProjection.nth_fit_inside 32 _ 0 Logic.eq_refl)
  (RFJointScoreBits.shifted _ _ W N) in H.
 exact H.
Qed.
Print Assumptions at_source.
End RFJointScoreShift.
