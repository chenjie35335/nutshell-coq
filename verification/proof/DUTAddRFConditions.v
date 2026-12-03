From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone LoSelectedPath LoSelectedPathFacts DUTAddRFPaths.
Theorem dut_add_rf2_conditions choices phase path te store :
 TE.vtyp (8099%num) te = Fuint 5 ->
 Store.acc (8099%num) store = from_nat 5 2 ->
 List.Forall (selected_edge_condition choices phase path te store) dut_add_rf2_edges.
Proof.
 move=> IndexType IndexValue. apply List.Forall_forall. move=> edge Member.
 cbn [dut_add_rf2_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: rewrite IndexType IndexValue; reflexivity.
Qed.
Print Assumptions dut_add_rf2_conditions.
Theorem dut_add_rf3_conditions choices phase path te store :
 TE.vtyp (8098%num) te = Fuint 5 ->
 Store.acc (8098%num) store = from_nat 5 3 ->
 List.Forall (selected_edge_condition choices phase path te store) dut_add_rf3_edges.
Proof.
 move=> IndexType IndexValue. apply List.Forall_forall. move=> edge Member.
 cbn [dut_add_rf3_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: rewrite IndexType IndexValue; reflexivity.
Qed.
Print Assumptions dut_add_rf3_conditions.
