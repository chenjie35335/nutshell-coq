From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion TypeFlowCertificates.
From NutProof Require ReferenceMTrapCSRBindings.
From NutProof Require IMCExceptionReferenceBindings IMCExceptionReferenceEvent.

Module IMCExceptionReferenceHold.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionReferenceBindings.IMCExceptionReferenceBindings.
Import IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.
Local Notation table := ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.statements.

(* Same six decoded choices as MisaNonCSRReferenceStep.no_csr_instruction. *)
Definition no_csr_instruction(store:Store.t):Prop:=
 is_zero(Store.acc 19917%num store)=true /\
 is_zero(Store.acc 18992%num store)=true /\
 is_zero(Store.acc 18066%num store)=true /\
 is_zero(Store.acc 17133%num store)=true /\
 is_zero(Store.acc 16207%num store)=true /\
 is_zero(Store.acc 15276%num store)=true.
Definition ordinary (store:Store.t) : Prop :=
 is_zero (Store.acc 9772%num store)=false ->
 is_zero (Store.acc 14810%num store)=true /\ no_csr_instruction store.

Definition branches : seq VarOrder.T := [::
 20929%num;15952%num;20923%num;20922%num;20916%num;20915%num;
 20910%num;20909%num;20903%num;20902%num;20896%num;20895%num;
 19935%num;14882%num;19026%num;19025%num;18100%num;18099%num;
 17167%num;17166%num;16241%num;16240%num;15310%num;15309%num].
Lemma checked_branches : check_type_targets branches (Fuint 64)
 (propagate_node_types nodes (frontier_type_table fields))=true.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending nodes TE.vtyp Store.acc.
Lemma csr_entry i : i < size table ->
 List.In (nth (@Sskip VarOrder.T) table i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Bound. apply ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending.
 exact (nth_list_member _ _ _ _ Bound).
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Local Notation saved := (LoCircuit.LoCircuit.next_registers (view_state view)).
Lemma branch_type id : List.In id branches -> TE.vtyp id (view_types view)=Fuint 64.
Proof.
 move=> In.
 apply (checked_type_targets_sound fields nodes branches (Fuint 64) (view_types view)).
 - apply List.Forall_forall. move=>[key typ] Member. exact (field_type view key typ Member).
 - apply (formal_node_equations_give_type_equations choices phase [::] (view_types view) wires).
   exact (ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes tags node_pending).
 - exact checked_branches.
 - exact In.
Qed.
Lemma bypass i dst guard a b :
 i < size table ->
 nth (@Sskip VarOrder.T) table i = @Snode VarOrder.T dst
    (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 a \in branches -> b \in branches -> is_zero (Store.acc guard wires)=true ->
 Store.acc dst wires = low 64 (Store.acc b wires).
Proof.
 move=>Bound Entry /seq_In Left /seq_In Right Clear.
 have In:=csr_entry i Bound. rewrite Entry in In.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (branch_type a Left) (branch_type b Right) !zext0 Clear in Value.
 rewrite Value. apply fit_uint_low.
Qed.
Lemma previous_value n m dst middle src :
 n < size table -> m < size table ->
 nth (@Sskip VarOrder.T) table n = @Snode VarOrder.T dst (@Eref VarOrder.T middle) ->
 nth (@Sskip VarOrder.T) table m = @Sfcnct VarOrder.T middle (@Eref VarOrder.T src) ->
 (middle,Fuint 64) \in fields ->
 Store.acc dst wires = low 64 (Store.acc src wires).
Proof.
 move=>N M NE ME /seq_In Member.
 have Node:=csr_entry n N. rewrite NE in Node.
 have Link:=csr_entry m M. rewrite ME in Link.
 have T:=field_type view _ _ Member.
 rewrite (ReferenceEventLocalEffects.ReferenceEventLocalEffects.node_ref view dst middle 64 T
      (view_nodes view _ _ Node))
     (lane_reference_connection view middle src 64 Link T).
 by rewrite fit_idempotent fit_uint_low.
Qed.
Lemma software_hold :
 no_csr_instruction wires ->
 Store.acc 20891%num wires=low 64 (Store.acc 15952%num wires) /\
 Store.acc 14884%num wires=low 64 (Store.acc 14882%num wires).
Proof.
 move=>[A [B [C [D [E F]]]]].
 rewrite (bypass 7 20891%num 15276%num 20896%num 20895%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl F)
         (bypass 6 20895%num 16207%num 20903%num 20902%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl E)
         (bypass 5 20902%num 17133%num 20910%num 20909%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl D)
         (bypass 4 20909%num 18066%num 20916%num 20915%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl C)
         (bypass 3 20915%num 18992%num 20923%num 20922%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl B)
         (bypass 2 20922%num 19917%num 20929%num 15952%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl A)
         (bypass 16 14884%num 15276%num 15310%num 15309%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl F)
         (bypass 15 15309%num 16207%num 16241%num 16240%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl E)
         (bypass 14 16240%num 17133%num 17167%num 17166%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl D)
         (bypass 13 17166%num 18066%num 18100%num 18099%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl C)
         (bypass 12 18099%num 18992%num 19026%num 19025%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl B)
         (bypass 11 19025%num 19917%num 19935%num 14882%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl A).
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Theorem output_hold :
 ordinary wires ->
 Store.acc 8987%num wires=low 64 (Store.acc 9669%num wires) /\
 Store.acc 8984%num wires=low 64 (Store.acc 9667%num wires).
Proof.
 move=>Step.
 have OldPC:=previous_value 0 28 15952%num 9670%num 9669%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have OldCause:=previous_value 1 29 14882%num 9668%num 9667%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 rewrite (wire view 32 8987%num 9820%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire view 31 9820%num 10191%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias view 11 10191%num 20889%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux view 17 20889%num 9772%num 20890%num 15952%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire view 28 8984%num 9818%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire view 27 9818%num 10190%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias view 10 10190%num 14881%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux view 12 14881%num 9772%num 14883%num 14882%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 case Valid:(is_zero (Store.acc 9772%num wires)).
 - by rewrite OldPC OldCause !(low_low _ (leqnn 64)).
 have [NoTrap NoCSR]:=Step Valid.
 have [PC Cause]:=software_hold NoCSR.
 rewrite (mux view 18 20890%num 14810%num 20892%num 20891%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux view 13 14883%num 14810%num 14885%num 14884%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         NoTrap PC Cause OldPC OldCause.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Theorem next_hold :
 is_zero (Store.acc 8902%num wires)=true -> ordinary wires ->
 Store.acc 9669%num saved=low 64 (Store.acc 9669%num wires) /\
 Store.acc 9667%num saved=low 64 (Store.acc 9667%num wires).
Proof.
 move=>Reset Step.
 have EPC:=IMCExceptionReferenceEvent.IMCExceptionReferenceMachine.next_output
   view DUTMTrapCSRBindings.DUTMTrapCSRBindings.MEPC Reset.
 have Cause:=IMCExceptionReferenceEvent.IMCExceptionReferenceMachine.next_output
   view DUTMTrapCSRBindings.DUTMTrapCSRBindings.MCause Reset.
 cbn [ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output] in EPC,Cause.
 rewrite EPC Cause. exact (output_hold Step).
Qed.
End Actual.
Print Assumptions software_hold.
Print Assumptions output_hold.
Print Assumptions next_hold.
End IMCExceptionReferenceHold.
