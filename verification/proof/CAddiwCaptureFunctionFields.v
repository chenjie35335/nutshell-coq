From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CAddiwInstructionClassDecode CaptureFunction96Fault DUTBitwiseFunctionSelection DUTClassInputConditions.
Module CAddiwCaptureFunctionFields.





Definition selected:=nth(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.Entry 0%num 0%num 0[::]0[::])(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)71.
Lemma selected_member:List.In selected(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof. do 71 right;left;reflexivity. Qed.
Lemma chosen_mask:NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 selected=NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.mask.
Proof. vm_compute. reflexivity. Qed.
Lemma chosen_literal:NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 selected=NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.literal.
Proof. vm_compute. reflexivity. Qed.
Lemma prefix_certificate:all(fun e=>(size(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)==64)&&
 (andB NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.literal(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)!=andB(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.mask))(take 71(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma prefix_guards:map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 71 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)=map NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node(take 71(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
Proof. vm_compute. reflexivity. Qed.
Lemma table_split:NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table=take 71 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table++NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 50805%num 96 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0::drop 72 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. vm_compute. reflexivity. Qed.
Theorem base_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 96 /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false selected selected_member.
 have Match:NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches selected(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match chosen_mask chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 71(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ prefix_certificate Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.mask(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.mask64 e)NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.literal(NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.literal64 e)NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 71 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard _ _ Member.
   change(List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(take 71 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 50805%num 96 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[Function FU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.first_hit _ (NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.Row 50805%num 96 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU0)(drop 72 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table) _ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FSize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold Function in FValue.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ USize)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold FU in UValue.
 exact(conj FValue UValue).
Qed.
Theorem fitted_input_fu_zero_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 96.
Proof. move=>Pattern. exact(CaptureFunction96Fault.CaptureFunction96Fault.fitted_input_fu_zero_function view(base_fields view Pattern)). Qed.
Print Assumptions base_fields.
Print Assumptions fitted_input_fu_zero_function.
End CAddiwCaptureFunctionFields.
