From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoRootInstances LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot.
Module CheckerRowsExact.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma compare_same a b width : size a=width -> size b=width ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint width) (Fuint width) a b)=[::true] -> a=b.
Proof.
 move=> A B. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite A B maxnn subnn !zext0.
 change ([:: a==b]=[::true] -> a=b).
 by move=> [= /eqP E].
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem operands_necessary r : List.In r rows ->
 size (Store.acc (lhs r) s) = width r -> size (Store.acc (rhs r) s) = width r ->
 property r choices phase states -> enabled r choices phase state ->
 Store.acc (lhs r) s = Store.acc (rhs r) s.
Proof.
 move=> Member LeftWidth RightWidth Check On.
 unfold property in Check.
 have Local := proj1 (instance_free_all_instances_at_root 0%num [::lo_module_0]
  lo_module_0_ports lo_module_0_stmts (number r) choices phase (enable r)
  (@Eref VarOrder.T (sink r)) states nutcore_top_lookup nutcore_instance_free) Check.
 rewrite (S.root snap) in Local. have [_ PredValue] := Local On.
 change (Some (Store.acc (sink r) s) = Some [::true]) in PredValue.
 have Predicate := Some_inj PredValue.
 have /andP [_ /andP [Left Right]] := N.all_list_member _ _ _ _ checked Member.
 have [_ [word [Value Fit]]] := S.nodes snap (sink r) (body r) (present r Member).
 rewrite (F.invalid_free_value (body r) choices phase [::] _ s te Logic.eq_refl) in Value.
 rewrite -(Some_inj Value) in Fit.
 unfold body in Fit. rewrite value_binary in Fit.
 cbn [L.type_of_fexpr] in Fit.
 rewrite (wire snap _ _ Left) (wire snap _ _ Right) in Fit.
 change (C.value (@Eref VarOrder.T (lhs r)) s te) with (Store.acc (lhs r) s) in Fit.
 change (C.value (@Eref VarOrder.T (rhs r)) s te) with (Store.acc (rhs r) s) in Fit.
 rewrite Fit in Predicate.
 exact (compare_same _ _ _ LeftWidth RightWidth Predicate).
Qed.
Theorem property_iff r : List.In r rows ->
 size (Store.acc (lhs r) s) = width r -> size (Store.acc (rhs r) s) = width r ->
 (property r choices phase states <->
  (enabled r choices phase state -> Store.acc (lhs r) s = Store.acc (rhs r) s)).
Proof.
 move=> Member LeftWidth RightWidth. split.
 - exact (operands_necessary r Member LeftWidth RightWidth).
 - exact (from_operands snap r Member).
Qed.
End Runtime.
End CheckerRowsExact.
Print Assumptions CheckerRowsExact.operands_necessary.
Print Assumptions CheckerRowsExact.property_iff.
