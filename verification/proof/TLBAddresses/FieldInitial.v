From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require MemoryWidthInitialInactiveValues RFInitializationBase.
From NutTLB Require TLBObservationTypes TLBObservedZeroSemantics TLBObservationBindings.
From NutTLBAddresses Require FieldBindings FieldObservation.
Module FieldInitial.
Import FieldBindings.FieldBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma member k:List.In(reg k,width k)TLBObservationTypes.TLBObservationTypes.fields.
Proof. destruct k;cbn[reg width TLBObservationTypes.TLBObservationTypes.fields List.In];tauto. Qed.
Lemma comparison k:
 List.In (@Snode VarOrder.T (FieldObservation.FieldObservation.predicate k)
    (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (reg k))
      (@Econst VarOrder.T (Fuint 1) [::false])))
    TLBObservationBindings.TLBObservationBindings.statements.
Proof. destruct k;repeat first[left;reflexivity|right]. Qed.
Lemma initial choices inputs states k:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 FieldObservation.FieldObservation.original k choices LoFormalExpr.LoFormalExpr.Initial states.
Proof.
 move=>Init.
 have[view _]:=MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.successful_initial_view choices inputs states Init.
 have[state[Root[Current _]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(reg k)(width k)(clock k)(decl_prefix k)(decl_suffix k)Logic.eq_refl(decl_split k)(decl_after k)(pending_frame k)Init.
 rewrite(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)in Root. injection Root as Same. subst state.
 apply(FieldObservation.FieldObservation.observed k choices _ states _ (MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.root view)).
 have Typ:TE.vtyp(reg k)(MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.types view)=Fuint(width k).
 { apply(MemoryWidthInitialInactiveValues.MemoryWidthInitialInactiveValues.wire_type view).
   - have /eqP Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ TLBObservationTypes.TLBObservationTypes.field_types (member k). exact Initial.
   - unfold LoCircuit.LoCircuit.pending. apply OX_T.all_filter_preserve.
     exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ TLBObservationTypes.TLBObservationTypes.field_frames (member k)). }
 have Size:width k = 1 \/ width k = 7 \/ width k = 64 by destruct k;cbn[width];auto.
 exact(TLBObservedZeroSemantics.TLBObservedZeroSemantics.zero_comparison choices LoFormalExpr.LoFormalExpr.Initial [::] _ _ (reg k)(FieldObservation.FieldObservation.predicate k)(width k)Size Typ Current
  (MemoryWidthInitialInactiveSnapshot.MemoryWidthInitialInactiveSnapshot.nodes view _ _ (TLBObservationBindings.TLBObservationBindings.node_pending _ _ (comparison k)))).
Qed.
End FieldInitial.
