From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DecoderMaskExtract CBasicImmediateSelection DUTBitwiseFunctionSelection DUTClassInputConditions CSRRegisterSourceKindDecode DUTMemoryFunctionSelection DUTFunctionPriorityLane0 DUTFUPriorityLane0 DUTBitwiseDestinationControl DUTInstructionClassPriority DecoderMaskProjection ReferenceRFStandardSourceLeaves.
Module CBasicImmediateCaptureDecode.







Definition index op:=match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CADDI=>70|NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLI=>72|NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLUI=>74 end.
Definition selected op:=nth(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::])(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)(index op).
Definition mask op:=RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(NutProof.CBasicImmediateSelection.CBasicImmediateSelection.row op)).
Definition literal op:=RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(NutProof.CBasicImmediateSelection.CBasicImmediateSelection.row op)).
Lemma member op:List.In(selected op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. destruct op;[do 70 right|do 72 right|do 74 right];left;reflexivity. Qed.
Lemma selected_mask op:NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64(selected op)=mask op.
Proof. destruct op;reflexivity. Qed.
Lemma selected_literal op:NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64(selected op)=literal op.
Proof. destruct op;reflexivity. Qed.
Lemma mask_size op:size(mask op)=64.
Proof. exact(RVCInstructionPatterns.RVCInstructionPatterns.mask_width _ (NutProof.CBasicImmediateSelection.CBasicImmediateSelection.row_bound op)). Qed.
Definition overlap op:=match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLI=>false|_=>true end.
Definition excluded_rd op:=match op with NutProof.CBasicImmediateSelection.CBasicImmediateSelection.CLUI=>from_nat 5 2|_=>zeros 5 end.
Definition prefix_check op e:= (size(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==64) &&
 ((andB(literal op)(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)!=andB(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)(mask op)) ||
 (overlap op && ((extract 11 7(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==ones 5)&&(extract 11 7(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)==excluded_rd op)))).
Lemma prefix_certificate op:all(prefix_check op)(take(index op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false))=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma prefix_guards op:map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(index op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(index op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. destruct op;reflexivity. Qed.
Lemma table_split op:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take(index op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0::drop(index op).+1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. destruct op;reflexivity. Qed.
Lemma class_guards op:map fst(take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(index op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. destruct op;reflexivity. Qed.
Lemma class_split op:DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op),4)::drop(index op).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct op;reflexivity. Qed.
Theorem preceding_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 List.Forall(fun e=>is_zero(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(index op)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof.
 move=>Pattern. move/andP:Pattern=>[Pure NZ].
 change ((literal op == low 64 (andB (Store.acc 3388%num (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (mask op))) = true) in Pure.
 have Nonzero:overlap op=true ->extract 11 7(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=excluded_rd op.
 { destruct op;[move=>_;exact NZ|discriminate|move=>_;exact NZ]. }
 apply List.Forall_forall. move=>e Member.
 have EM:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
 have /andP[/eqP Width /orP[Different|/andP[Overlap /andP[/eqP FieldMask /eqP FieldLiteral]]]]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (prefix_certificate op)Member.
 - have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(mask op)(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)(literal op)(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)(mask_size op)Width(elimT eqP Pure)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different.
 - have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 11 7 64 _ _ _ (erefl true) FieldMask (elimT eqP OtherMatch).
   rewrite FieldLiteral in Field.
   have NZField:=Nonzero Overlap. rewrite Field eqxx in NZField. discriminate NZField.

Qed.
Theorem base_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.CBasicImmediateSelection.CBasicImmediateSelection.pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 /\Store.acc 50655%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 /\Store.acc 50658%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 4.
Proof.
 move=>Pattern. have Earlier:=preceding_zero view op Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false(selected op)(member op).
 have Match:NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches(selected op)(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match selected_mask selected_literal. exact(proj1(elimT andP Pattern)). }
 rewrite Match in Selected.
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(index op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(index op)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[Function FU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))64 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)(drop(index op).+1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FValue.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UValue.
 split;first exact FValue. split;first exact UValue.
 have PrefixClass:List.Forall(fun r:VarOrder.T*nat=>is_zero(Store.acc r.1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map fst _ _ Member.
   change(List.In r.1(map fst(take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)))in GM. rewrite class_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have ClassOn:is_zero(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Selected.
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)(class_split op).
 by rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op),4) _ _ PrefixClass ClassOn).
Qed.
End CBasicImmediateCaptureDecode.
