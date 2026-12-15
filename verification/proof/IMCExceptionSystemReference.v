From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusionBindings ReferenceMemoryInstructionView.
From NutProof Require IMCExceptionReferenceOriginRaw IMCExceptionReferenceOriginWinning.

Module IMCExceptionSystemReference.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Local Opaque TE.vtyp Store.acc.

(* True denotes ordinary EBREAK throughout, with ECALL on the false branch.
   The compressed breakpoint is intentionally outside these two handlers. *)
Definition op (b:bool) := if b then EBREAK else ECALL.
Definition raw (b:bool) := if b then from_N 32 1048691 else from_N 32 115.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Lemma key_active b :
 Store.acc 14936%num s=raw b -> is_zero (Store.acc (key (op b)) s)=false.
Proof.
 move=> Instruction.
 have T := ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view.
 destruct b.
 - have [TM M] := node_legacy choices phase [::] te s _ _
     (node_equation view (selected EBREAK) 40400%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (14936%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]))
       (selected_member EBREAK) (or_introl Logic.eq_refl)) Logic.eq_refl.
   rewrite value_binary value_ref value_literal in M.
   cbn [LoFirrtl.type_of_fexpr] in TM,M. rewrite T in TM,M. rewrite Instruction in M.
   have [_ K] := node_legacy choices phase [::] te s _ _
     (node_equation view (selected EBREAK) 30289%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 21) [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true]) (@Eref VarOrder.T (40400%num)))
       (selected_member EBREAK) (or_intror (or_introl Logic.eq_refl))) Logic.eq_refl.
   rewrite value_binary value_ref value_literal in K.
   cbn [LoFirrtl.type_of_fexpr] in K. rewrite TM M in K.
   change (Store.acc 30289%num s=[::true]) in K.
   change (is_zero (Store.acc 30289%num s)=false). by rewrite K.
 - have [TM M] := node_legacy choices phase [::] te s _ _
     (node_equation view (selected ECALL) 40401%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (14936%num)) (@Econst VarOrder.T (Fuint 32) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]))
       (selected_member ECALL) (or_introl Logic.eq_refl)) Logic.eq_refl.
   rewrite value_binary value_ref value_literal in M.
   cbn [LoFirrtl.type_of_fexpr] in TM,M. rewrite T in TM,M. rewrite Instruction in M.
   have [_ K] := node_legacy choices phase [::] te s _ _
     (node_equation view (selected ECALL) 30276%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 7) [:: true; true; false; false; true; true; true]) (@Eref VarOrder.T (40401%num)))
       (selected_member ECALL) (or_intror (or_introl Logic.eq_refl))) Logic.eq_refl.
   rewrite value_binary value_ref value_literal in K.
   cbn [LoFirrtl.type_of_fexpr] in K. rewrite TM M in K.
   change (Store.acc 30276%num s=[::true]) in K.
   change (is_zero (Store.acc 30276%num s)=false). by rewrite K.
Qed.

Definition reference_result b :=
 is_zero (Store.acc (key (op b)) s)=false /\ event_condition (op b) s /\
 trigger s (op b)=true /\ Store.acc 14810%num s=[::true] /\
 is_zero (Store.acc (reference_guard (op b)) s)=false /\
 reference_clear view (priority_index (op b)).

Theorem ordinary_reference b :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 9772%num s)=false ->
 low 32 (Store.acc 9773%num s)=raw b -> reference_result b.
Proof.
 move=> M V Word.
 have Unblocked := IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.machine_unblocked view M.
 have Normal : Store.acc 14936%num s=raw b
   by rewrite (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)
      V Unblocked Word.
 have Key := key_active b Normal.
 have Cond : event_condition (op b) s.
 { destruct b;[exact I|exact M]. }
 split; first exact Key. split; first exact Cond. split.
 - unfold trigger. rewrite (proj2 (enabled_true view _ ) Key).
   destruct b; first reflexivity.
   have Flag := machine_call_mode view M.
   cbn [op flags]. unfold IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.enabled.
   by rewrite Flag.
 - split; first exact (owner_raises view _ V Key Cond).
   exact (reference_selected view _ M V Key Cond).
Qed.
End Actual.
Print Assumptions key_active.
Print Assumptions ordinary_reference.
End IMCExceptionSystemReference.
