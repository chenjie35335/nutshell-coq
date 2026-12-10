From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTLSUAtomicSelectorBindings DecoderMaskMatchProjection ActualRegisterLane.
Module DUTLSUAtomicSelectors.
Theorem selected_atomic_row_opcode {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) row :
 List.In row DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors ->
 Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 low 7 (Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.source_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 47.
Proof.
 intros Member Selected.
 have [MaskBound [MaskSize [LiteralBound [LiteralSize [LowMask [LowLiteral SourceMember]]]]]]:=
 (proj1(List.Forall_forall _ _) DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_facts) row Member.
 have SourceType:=DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.wire_type
 choices phase previous inputs states view _ _ SourceMember.
 have MaskNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_id row)
 (@Eprim_binop VarOrder.T Band
 (@Eref VarOrder.T (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.source_id row))
 (@Econst VarOrder.T (Fuint (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_width row))
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_bits row)))
 ltac:(apply (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_node_pending row); first exact Member;
 cbn [DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_nodes List.In];tauto).
 have CompareNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (@Eprim_binop VarOrder.T (Bcomp Beq)
 (@Econst VarOrder.T (Fuint (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.literal_width row))
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.literal_bits row))
 (@Eref VarOrder.T (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_id row)))
 ltac:(apply (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_node_pending row); first exact Member;
 cbn [DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_nodes List.In];tauto).
 have Low:=DecoderMaskMatchProjection.DecoderMaskMatchProjection.actual_masked_match_low
 choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_id row)
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.source_id row) 64 7
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_width row)
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_bits row)
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.literal_width row)
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.literal_bits row)
 Logic.eq_refl MaskBound MaskSize LiteralBound LiteralSize SourceType MaskNode CompareNode LowMask Selected.
 rewrite LowLiteral in Low. exact Low.
Qed.
Corollary non_atomic_opcode_excludes_row {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) row :
 List.In row DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors ->
 low 7 (Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.source_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view)<>[::true].
Proof. intros Member Different Selected. exact(Different(selected_atomic_row_opcode view row Member Selected)). Qed.
Print Assumptions selected_atomic_row_opcode.
Print Assumptions non_atomic_opcode_excludes_row.
End DUTLSUAtomicSelectors.
