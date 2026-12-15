From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CADDWInstructionClassDecode DUTBitwiseFunctionSelection DUTClassInputConditions.
Module CADDWCaptureFunctionFields.
Definition selected:=nth(DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::])(DUTClassMaskConditions.DUTClassMaskConditions.entries false)83.
Lemma selected_member:List.In selected(DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. do 83 right;left;reflexivity. Qed.
Lemma chosen_mask:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 selected=CADDWInstructionClassDecode.CADDWInstructionClassDecode.mask.
Proof. vm_compute. reflexivity. Qed.
Lemma chosen_literal:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 selected=CADDWInstructionClassDecode.CADDWInstructionClassDecode.literal.
Proof. vm_compute. reflexivity. Qed.
Lemma prefix_certificate:all(fun e=>(size(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==64)&&
 (andB CADDWInstructionClassDecode.CADDWInstructionClassDecode.literal(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)!=andB(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)CADDWInstructionClassDecode.CADDWInstructionClassDecode.mask))(take 83(DUTClassMaskConditions.DUTClassMaskConditions.entries false))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma prefix_guards:map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 83 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take 83(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. vm_compute. reflexivity. Qed.
Lemma table_split:DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take 83 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 50829%num 96 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0::drop 84 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. vm_compute. reflexivity. Qed.
Theorem base_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 CADDWInstructionClassDecode.CADDWInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 96 /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false selected selected_member.
 have Match:DUTClassMaskConditions.DUTClassMaskConditions.matches selected(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match chosen_mask chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 83(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ prefix_certificate Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))CADDWInstructionClassDecode.CADDWInstructionClassDecode.mask(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)CADDWInstructionClassDecode.CADDWInstructionClassDecode.literal(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)CADDWInstructionClassDecode.CADDWInstructionClassDecode.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 83 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 83 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 50829%num 96 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[Function FU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 50829%num 96 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)(drop 84 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FValue.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UValue.
 exact(conj FValue UValue).
Qed.
Print Assumptions base_fields.
End CADDWCaptureFunctionFields.
