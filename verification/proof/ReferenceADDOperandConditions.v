From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone LoSelectedPath LoSelectedPathFacts ReferenceADDOperandPaths.
Theorem reference_add_operand2_conditions choices phase path te store :
 TE.vtyp (21679%num) te = Fuint 5 ->
 Store.acc (21679%num) store = from_nat 5 2 ->
 List.Forall (selected_edge_condition choices phase path te store) reference_add_operand2_edges.
Proof.
 move=> IndexType IndexValue. apply List.Forall_forall. move=> edge Member.
 cbn [reference_add_operand2_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: rewrite IndexType IndexValue; reflexivity.
Qed.
Print Assumptions reference_add_operand2_conditions.
Theorem reference_add_operand3_conditions choices phase path te store :
 TE.vtyp (36247%num) te = Fuint 5 ->
 Store.acc (36247%num) store = from_nat 5 3 ->
 List.Forall (selected_edge_condition choices phase path te store) reference_add_operand3_edges.
Proof.
 move=> IndexType IndexValue. apply List.Forall_forall. move=> edge Member.
 cbn [reference_add_operand3_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: rewrite IndexType IndexValue; reflexivity.
Qed.
Print Assumptions reference_add_operand3_conditions.
