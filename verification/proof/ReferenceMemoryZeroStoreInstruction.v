From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryZeroStoreInstruction ReferenceMemoryStoreMaskDisjoint ReferenceMemoryZeroWriteInstruction.
Module ReferenceMemoryZeroStoreInstruction.
Definition descriptor size:=nth ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors(if size==3 then 10 else size+5).
Definition compressed_rows:=drop 4 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.store_rows.
Lemma descriptors size:size<4 ->
 List.In(descriptor size)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_mask(descriptor size)=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask /\
 ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_literal(descriptor size)=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal size.
Proof.
 do 4(case:size=>[|size];first by move=>_;vm_compute;repeat split;tauto).
 by move=> Bad; rewrite ltnS ltnS ltnS ltnS ltn0 in Bad.
Qed.
Lemma compressed_disjoint:all(fun size=>all(fun r=>
 andB(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_literal(descriptor size))(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.ref_mask r)!=
 andB(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.ref_literal r)(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_mask(descriptor size)))compressed_rows)(iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem normal_store_compressed_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 forall r,List.In r compressed_rows ->is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>[size[Bound Pattern]]r Member.
 have[DM[Mask Literal]]:=descriptors size Bound.
 move/ltP:Bound=>NatBound.
 have Row:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ size compressed_disjoint ltac:(apply List.in_seq;split;[lia|cbn;lia]).
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row Member.
 have RM:List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
 { unfold compressed_rows,ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.store_rows in Member.
   apply List.in_split in Member as[before[after Equal]].
   apply(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.take_member _ 8 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors r).
   rewrite -(cat_take_drop 4(take 8 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors)).
   apply List.in_or_app. right. rewrite Equal. apply List.in_or_app. right. left;reflexivity. }
 apply(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.disjoint_guard_zero view(descriptor size)r DM RM Different).
 rewrite Mask Literal. exact Pattern.
Qed.
Print Assumptions normal_store_compressed_zero.
End ReferenceMemoryZeroStoreInstruction.
