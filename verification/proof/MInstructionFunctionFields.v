From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MInstructionFamilyDecode DUTBitwiseFunctionSelection DUTClassInputConditions.
Module MInstructionFunctionFields.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module E:=DUTClassMaskConditions.DUTClassMaskConditions.
Module G:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module M:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.
Module S:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Definition selected op:=nth(E.Entry 0%num 0%num 0[::]0[::])(E.entries false)(D.row op).
Definition chosen_row op:=nth(M.Row 0%num 0 M.FU0)M.table(D.row op).
Lemma selected_bound op:D.row op<size(E.entries false).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma selected_member op:List.In(selected op)(E.entries false).
Proof. exact(OriginalX0Assertion.nth_list_member _ _ _ _(selected_bound op)). Qed.
Lemma chosen_mask op:G.mask64(selected op)=D.mask.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_literal op:G.literal64(selected op)=D.literal op.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_guard op:M.guard(chosen_row op)=E.condition_node(selected op).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_function op:M.function_tag(chosen_row op)=D.function op.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma chosen_fu op:M.fu_bits(M.kind(chosen_row op))=from_nat 3 2.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma prefix_certificate op:all(fun e=>(size(G.mask64 e)==64)&&
 (andB(D.literal op)(G.mask64 e)!=andB(G.literal64 e)D.mask))(take(D.row op)(E.entries false))=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma prefix_guards op:map M.guard(take(D.row op)M.table)=map E.condition_node(take(D.row op)(E.entries false)).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma table_split op:M.table=take(D.row op)M.table++chosen_row op::drop(D.row op).+1 M.table.
Proof. destruct op;vm_compute;reflexivity. Qed.
Theorem base_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 D.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(D.function op) /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false(selected op)(selected_member op).
 have Match:E.matches(selected op)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite G.normalized_match chosen_mask chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(E.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(D.row op)(E.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=S.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(prefix_certificate op)Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(E.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite G.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))D.mask(G.mask64 e)(D.literal op)(G.literal64 e)D.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(M.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(D.row op)M.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map M.guard _ _ Member.
   change(List.In(M.guard r)(map M.guard(take(D.row op)M.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(M.guard(chosen_row op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite chosen_guard Selected.
 have[Function FU]:=S.first_hit _ (chosen_row op)(drop(D.row op).+1 M.table)_ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(S.low_from_size _ _ FSize)M.function_table_fold Function chosen_function in FValue.
 rewrite(S.low_from_size _ _ USize)M.fu_table_fold FU chosen_fu in UValue.
 exact(conj FValue UValue).
Qed.
Print Assumptions base_fields.
End MInstructionFunctionFields.
