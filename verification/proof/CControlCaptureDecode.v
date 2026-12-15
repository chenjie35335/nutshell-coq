From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DecoderMaskExtract RVCFamilyGuards RVCGuardLow32 DUTBitwiseFunctionSelection DUTClassInputConditions CSRRegisterSourceKindDecode DUTMemoryFunctionSelection DUTFunctionPriorityLane0 DUTFUPriorityLane0 DUTBitwiseDestinationControl DUTInstructionClassPriority DecoderMaskProjection ReferenceRFStandardSourceLeaves.
Module CControlCaptureDecode.
Module O.
Inductive operation:=CJ|CBEQZ|CBNEZ|CJR|CJALR.
Definition family op:=match op with CJ=>RVCFamilyGuards.RVCFamilyGuards.C_J|CBEQZ=>RVCFamilyGuards.RVCFamilyGuards.C_BEQZ|CBNEZ=>RVCFamilyGuards.RVCFamilyGuards.C_BNEZ|CJR=>RVCFamilyGuards.RVCFamilyGuards.C_JR|CJALR=>RVCFamilyGuards.RVCFamilyGuards.C_JALR end.
Definition row op:=RVCFamilyGuards.RVCFamilyGuards.row(family op).
Definition pattern op word:=RVCFamilyGuards.RVCFamilyGuards.guard(family op)word.
Lemma row_bound op:row op<33.
Proof. destruct op;reflexivity. Qed.
End O.
Definition index op:=match op with O.CJ=>84|O.CBEQZ=>85|O.CBNEZ=>86|O.CJR=>90|O.CJALR=>93 end.
Definition code op:=match op with O.CJ=>88|O.CBEQZ=>16|O.CBNEZ=>17|O.CJR|O.CJALR=>90 end.
Definition class_code op:=match op with O.CJ=>7|O.CBEQZ|O.CBNEZ=>1|O.CJR|O.CJALR=>4 end.
Definition selected op:=nth(DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::])(DUTClassMaskConditions.DUTClassMaskConditions.entries false)(index op).
Definition mask op:=RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(O.row op)).
Definition literal op:=RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(O.row op)).
Lemma member op:List.In(selected op)(DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. destruct op;[do 84 right|do 85 right|do 86 right|do 90 right|do 93 right];left;reflexivity. Qed.
Lemma selected_mask op:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64(selected op)=mask op.
Proof. destruct op;reflexivity. Qed.
Lemma selected_literal op:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64(selected op)=literal op.
Proof. destruct op;reflexivity. Qed.
Lemma mask_size op:size(mask op)=64.
Proof. exact(RVCInstructionPatterns.RVCInstructionPatterns.mask_width _ (O.row_bound op)). Qed.
Definition overlap op:=match op with O.CJR|O.CJALR=>true|_=>false end.
Definition excluded_rd (_:O.operation):=zeros 5.
Definition prefix_check op e:= (size(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==64) &&
 ((andB(literal op)(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)!=andB(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)(mask op)) ||
 (overlap op && ((extract 11 7(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==ones 5)&&(extract 11 7(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)==excluded_rd op)))).
Lemma prefix_certificate op:all(prefix_check op)(take(index op)(DUTClassMaskConditions.DUTClassMaskConditions.entries false))=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma prefix_guards op:map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(index op)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(index op)(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. destruct op;reflexivity. Qed.
Lemma table_split op:DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take(index op)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))(code op) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0::drop(index op).+1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. destruct op;reflexivity. Qed.
Lemma class_guards op:map fst(take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)=map DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take(index op)(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. destruct op;reflexivity. Qed.
Lemma class_split op:DUTInstructionClassPriority.DUTInstructionClassPriority.rows0=take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0++(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op),class_code op)::drop(index op).+1 DUTInstructionClassPriority.DUTInstructionClassPriority.rows0.
Proof. destruct op;reflexivity. Qed.
Theorem preceding_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 List.Forall(fun e=>is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(index op)(DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof.
 move=>Pattern. move/andP:Pattern=>[Pure NZ].
 change ((literal op == low 64 (andB (Store.acc 3388%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) (mask op))) = true) in Pure.
 have Nonzero:overlap op=true ->extract 11 7(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=excluded_rd op.
 { destruct op;try discriminate;move=>_;exact NZ. }
 apply List.Forall_forall. move=>e Member.
 have EM:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
 have /andP[/eqP Width /orP[Different|/andP[Overlap /andP[/eqP FieldMask /eqP FieldLiteral]]]]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (prefix_certificate op)Member.
 - have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(mask op)(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)(literal op)(CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)(mask_size op)Width(elimT eqP Pure)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different.
 - have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Field:=DecoderMaskExtract.DecoderMaskExtract.fitted_masked_match_field 11 7 64 _ _ _ (erefl true) FieldMask (elimT eqP OtherMatch).
   rewrite FieldLiteral in Field.
   have NZField:=Nonzero Overlap. rewrite Field eqxx in NZField. discriminate NZField.

Qed.
Theorem base_fields {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code op) /\Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 /\Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(class_code op).
Proof.
 move=>Pattern. have Earlier:=preceding_zero view op Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false(selected op)(member op).
 have Match:DUTClassMaskConditions.DUTClassMaskConditions.matches(selected op)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match selected_mask selected_literal. exact(proj1(elimT andP Pattern)). }
 rewrite Match in Selected.
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(index op)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take(index op)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))(code op) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[Function FU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))(code op) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)(drop(index op).+1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FValue.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UValue.
 split;first exact FValue. split;first exact UValue.
 have PrefixClass:List.Forall(fun r:VarOrder.T*nat=>is_zero(Store.acc r.1(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map fst _ _ Member.
   change(List.In r.1(map fst(take(index op)DUTInstructionClassPriority.DUTInstructionClassPriority.rows0)))in GM. rewrite class_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have ClassOn:is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Selected.
 rewrite(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view)(class_split op).
 by rewrite(DUTBitwiseDestinationControl.DUTBitwiseDestinationControl.first_class _ (DUTClassMaskConditions.DUTClassMaskConditions.condition_node(selected op),class_code op) _ _ PrefixClass ClassOn).
Qed.
End CControlCaptureDecode.
