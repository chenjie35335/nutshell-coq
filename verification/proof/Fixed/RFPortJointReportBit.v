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

Module RFJointReportBit.
Import CSRRead.
Definition bit te s x b:=TE.vtyp x te=Fuint 1 /\ Store.acc x s=[::b].
Definition pulse te s e b:=E.type_of_fexpr e te=Fuint 1 /\ C.value e s te=[::b].
Definition one:=num 1 [::true].
Definition neg x:=bin (Bcomp Beq) (ref x) blank.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma literal:pulse te s one true.
Proof. by split. Qed.
Lemma via x b: bit te s x b -> pulse te s (ref x) b.
Proof. exact (fun H=>H). Qed.
Lemma source x b: hit x (num 1 [::b]) -> bit te s x b.
Proof.
 move=> H. have [A B]:=read snap _ _ H Logic.eq_refl. split;first exact A. by destruct b.
Qed.
Lemma route x y b:hit x (ref y) -> bit te s y b -> bit te s x b.
Proof.
 move=> H [Ty V]. have [A B]:=read snap _ _ H Logic.eq_refl.
 cbn [E.type_of_fexpr ref] in A,B. rewrite Ty in A B.
 split;first exact A. by rewrite B /ref T.value_ref V.
Qed.
Lemma invert x y b:hit x (neg y) -> bit te s y b -> bit te s x (~~b).
Proof.
 move=> H [Ty V]. have [A B]:=read snap _ _ H Logic.eq_refl.
 split;first exact A. rewrite /neg /bin /ref LoExpressionFacts.value_binary T.value_ref in B.
 cbn [E.type_of_fexpr] in B. by rewrite B Ty V;destruct b.
Qed.
Lemma twin x y z:hit x (neg z) -> hit y (neg z) ->
 exists b, bit te s x b /\ bit te s y b.
Proof.
 move=> H G. have [A B]:=read snap _ _ H Logic.eq_refl. have [D F]:=read snap _ _ G Logic.eq_refl.
 have L:size (Store.acc x s)= 1 by rewrite B T.fit_uint_low size_low.
 have Same:Store.acc y s=Store.acc x s by rewrite F B.
 have [b U]:exists b,Store.acc x s=[::b].
 { move:L. case:(Store.acc x s)=>[|b [|y0 t]];try discriminate. move=> _. by exists b. }
 exists b. exact (conj (conj A U) (conj D (Logic.eq_trans Same U))).
Qed.
Lemma mux x c e f a b:
 hit x (gate (ref c) e f) -> T.F.invalid_free (gate (ref c) e f)=true ->
 pulse te s e a -> pulse te s f b -> bit te s x (if enabled s c then a else b).
Proof.
 move=> H Free [Te Ve] [Tf Vf]. have [A B]:=read snap _ _ H Free.
 unfold gate in A,B.
 rewrite T.value_mux /ref T.value_ref in B.
 cbn [E.type_of_fexpr] in A,B. rewrite Te Tf in A B.
 split;first exact A. by rewrite B Ve Vf /enabled;case:(is_zero _).
Qed.
End Actual.
Print Assumptions mux.
End RFJointReportBit.
