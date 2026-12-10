From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemorySelectedKind DUTMemoryInstructionRows DecoderMaskDisjoint.
Module DUTMemoryFunctionSelectedKind.
Definition compatible_kind a b :=
 (ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind a == ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind b) ||
 (andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal a)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask b) !=
 andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal b)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask a)).
Lemma kind_disjoint_table : all(fun a=>all(compatible_kind a)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors)
 DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma mask_size d : List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 size(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=32.
Proof.
 intros Member. have Facts:=(proj1(List.Forall_forall _ _)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors_facts)d Member.
 by rewrite /ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask size_zext
 (@DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_size d Facts)
 (subnKC(@DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bound32 d Facts)).
Qed.
Lemma literal_low d : List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 low 32(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Proof.
 intros Member. have Facts:=(proj1(List.Forall_forall _ _)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors_facts)d Member.
 have Size:size(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d)=32.
 { by rewrite /ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal size_zext
 (@DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_size d Facts)
 (subnKC(@DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bound32 d Facts)). }
 rewrite -Size. exact(low_size _).
Qed.
Theorem matching_rows_same_kind word a b :
 List.In a DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 List.In b DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask a)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal a ->
 andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask b)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal b ->
 ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind a=ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind b.
Proof.
 intros AM BM MatchA MatchB.
 have Row:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ kind_disjoint_table AM.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row BM.
 unfold compatible_kind in Check. move/orP:Check=>[/eqP Same|Different];first exact Same.
 exfalso.
 have A:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal a == low 32(andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask a)).
 { apply/eqP. by rewrite MatchA(literal_low a AM). }
 have B:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal b == low 32(andB word(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask b)).
 { apply/eqP. by rewrite MatchB(literal_low b BM). }
 have NotBoth:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 word
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask a)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask b)
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal a)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal b)
 (mask_size a AM)(mask_size b BM)Different A.
 rewrite B in NotBoth. discriminate NotBoth.
Qed.
Theorem selected_input_kind {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) d :
 List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d ->
 low 7(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 7 47 ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))3=
 ReferenceMemorySelectedKind.ReferenceMemorySelectedKind.store_kind d.
Proof.
 intros DM Match Different FU.
 destruct(DUTMemoryInstructionRows.DUTMemoryInstructionRows.input_selected_instruction view Different FU) as[row[RM[Active[Function RowMatch]]]].
 have Kind:=matching_rows_same_kind _ row d RM DM RowMatch Match.
 rewrite Function. exact Kind.
Qed.
Print Assumptions matching_rows_same_kind.
Print Assumptions selected_input_kind.
End DUTMemoryFunctionSelectedKind.
