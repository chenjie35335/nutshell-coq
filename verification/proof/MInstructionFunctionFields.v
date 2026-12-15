From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MInstructionFamilyDecode DUTBitwiseFunctionSelection DUTClassInputConditions.
Module MInstructionFunctionFields.





Definition selected op:=nth(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::])(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op).
Definition chosen_row op:=nth(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 0%num 0 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op).
Lemma selected_bound op:NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op<size(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma selected_member op:List.In(selected op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. exact(OriginalX0Assertion.nth_list_member _ _ _ _(selected_bound op)). Qed.
Lemma chosen_mask op:NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64(selected op)=NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.mask.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_literal op:NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64(selected op)=NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.literal op.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_guard op:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(chosen_row op)=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_function op:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag(chosen_row op)=NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.function op.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_fu op:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind(chosen_row op))=from_nat 3 2.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma prefix_certificate op:all(fun e=>(size(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==64)&&
 (andB(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.literal op)(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)!=andB(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.mask))(take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false))=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma prefix_guards op:map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma table_split op:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++chosen_row op::drop(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op).+1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. destruct op;vm_compute;reflexivity. Qed.
Theorem base_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.function op) /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false(selected op)(selected_member op).
 have Match:NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches(selected op)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match chosen_mask chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(prefix_certificate op)Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.mask(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.literal op)(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(chosen_row op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite chosen_guard Selected.
 have[Function FU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (chosen_row op)(drop(NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.row op).+1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)_ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function chosen_function in FValue.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU chosen_fu in UValue.
 exact(conj FValue UValue).
Qed.
Print Assumptions base_fields.
End MInstructionFunctionFields.
