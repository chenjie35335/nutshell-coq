From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTLSUAtomicSelectors RFWriteCone DUTAdd64Cone.
Module DUTLSUAtomicSelectorDisabled.
Lemma singleton (word:bits) : size word= 1 -> exists bit, word=[::bit].
Proof. destruct word as [|bit [|next tail]]; cbn; intro Width; try discriminate. exists bit. reflexivity. Qed.
Theorem non_atomic_opcode_disables_row {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) row :
 List.In row DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selectors ->
 low 7 (Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.source_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 is_zero(Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 intros Member Different.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (@Eprim_binop VarOrder.T (Bcomp Beq)
 (@Econst VarOrder.T (Fuint (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.literal_width row))
 (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.literal_bits row))
 (@Eref VarOrder.T (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.mask_id row)))
 ltac:(apply (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_node_pending row); first exact Member;
 cbn [DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.selector_nodes List.In];tauto).
 have [_ Value]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 have Width : size(Store.acc (DUTLSUAtomicSelectorBindings.DUTLSUAtomicSelectorBindings.guard_id row)
 (ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { rewrite Value dut_fit_uint_low size_low. reflexivity. }
 have [bit Word]:=singleton _ Width.
 have NotTrue:=DUTLSUAtomicSelectors.DUTLSUAtomicSelectors.non_atomic_opcode_excludes_row view row Member Different.
 rewrite Word. destruct bit; last reflexivity. exfalso. exact(NotTrue Word).
Qed.
Print Assumptions non_atomic_opcode_disables_row.
End DUTLSUAtomicSelectorDisabled.
