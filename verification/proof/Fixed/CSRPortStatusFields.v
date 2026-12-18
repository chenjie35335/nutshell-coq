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
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import CSRPortReserved PCRegisterCapture.
Module CSRPortStatusFields.
Import CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortArithmetic.CSRPortArithmetic CSRPortReserved.CSRPortReserved.
Definition field te s v w x := TE.vtyp v te = Fuint w /\ Store.acc v s = x.
Definition columns n x := mkseq (nth false x) n.
Lemma packed n x : size x = n -> x = columns n x.
Proof. move=> <-. by rewrite /columns mkseq_nth. Qed.
Lemma expand_field te s v w x :
 field te s v w x -> size x = w -> field te s v w (columns w x).
Proof. move=> H W. by rewrite -(packed _ _ W). Qed.
Lemma input te s v w :
 TE.vtyp v te = Fuint w -> size (Store.acc v s) = w ->
 field te s v w (columns w (Store.acc v s)).
Proof. move=> T W. exact (conj T (packed _ _ W)). Qed.
Section Fields.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (phase:LoFormalExpr.LoFormalExpr.formal_phase) (te:TE.env) (s:Store.t).
Local Notation eqn := (CSRPortDecode.CSRPortDecode.node choices phase te s).
Lemma shaped v e w :
 eqn v e -> TE.vtyp v te = Fuint w -> size (Store.acc v s) = w.
Proof.
 move=> [T [x [_ H]]] Ty. rewrite -T Ty in H. by rewrite H dut_fit_uint_low size_low.
Qed.
Lemma copy_field v x w a :
 eqn v (@Eref VarOrder.T x) -> field te s x w a -> size a = w ->
 field te s v w a.
Proof.
 move=> E [X A] W. have [T V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 change (Store.acc v s = LoCircuit.LoCircuit.fit (TE.vtyp x te) (Store.acc x s)) in V.
 rewrite X A (dut_fit_at_width _ _ W) in V. split; last exact V. by rewrite T.
Qed.
Lemma glue v x y w k a b :
 eqn v (@Eprim_binop VarOrder.T Bcat (Eref x) (Eref y)) ->
 field te s x w a -> field te s y k b -> size a = w -> size b = k ->
 field te s v (w+k) (b ++ a).
Proof.
 move=> E [X A] [Y B] W K. have [T _] := E.
 cbn [LoFirrtl.type_of_fexpr] in T. rewrite X Y in T. split; first exact T.
 have V := CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ E X Y.
 rewrite A B in V.
 change (Store.acc v s = LoCircuit.LoCircuit.fit (Fuint (w+k)) (b ++ a)) in V.
 rewrite V. apply dut_fit_at_width. by rewrite size_cat K W addnC.
Qed.
Lemma cut_field v x w a hi lo :
 eqn v (@Eprim_unop VarOrder.T (Uextr hi lo) (Eref x)) ->
 field te s x w a -> field te s v (hi-lo+1) (LoCircuit.LoCircuit.fit (Fuint (hi-lo+1)) (extract hi lo a)).
Proof.
 move=> E [T A]. have [U V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 split; first exact U.
 change (Store.acc v s = LoCircuit.LoCircuit.fit (Fuint (hi-lo+1)) (extract hi lo (Store.acc x s))) in V.
 by rewrite -A.
Qed.
End Fields.
Definition status_mask := [::false;true;false;false;false;true;false;false;true;false;false;false;false;true;true;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false].
Definition status_keep := zext 44 (invB ([::false;true;false;false;false;true;false;false;true;false;false;false;false;true;true;false;false;false;true;true])).
Definition writeS := direct status_mask status_keep.
Definition referenceS := merge status_mask.
Definition writeM := direct (ones 64) (zeros 64).
Definition referenceM := merge (ones 64).
Lemma size_union x y : size (union x y) = 64.
Proof. exact (width _). Qed.
Lemma or_swap x y : size x = size y -> orB x y = orB y x.
Proof.
 elim: x y => [|a x IH] [|b y] // H.
 have K : size x = size y by injection H.
 by rewrite !orB_cons (IH y K) orbC.
Qed.
Lemma state_write prior source :
 writeM prior source = referenceM prior source.
Proof.
 change (norm (orB (inter source (ones 64)) (inter prior (zeros 64))) =
          norm (orB (inter prior (zeros 64)) (inter source (ones 64)))).
 rewrite or_swap; first reflexivity. by rewrite /inter !width.
Qed.
Print Assumptions glue.
End CSRPortStatusFields.
