From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CSRRegisterSourceKindDecode DUTBitwiseFunctionSelection DUTClassInputConditions.
Module CSRFunctionPriorityFields.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module E:=DUTClassMaskConditions.DUTClassMaskConditions.
Module M:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.
Module S:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Definition selected op:=nth(E.Entry 0%num 0%num 0[::]0[::])(E.entries false)(D.selected_index op).
Definition chosen_row op:=nth(M.Row 0%num 0 M.FU0)M.table(D.selected_index op).
Lemma selected_bound op:List.In op D.operations ->D.selected_index op<size(E.entries false).
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma chosen_mask op:List.In op D.operations ->D.mask64(selected op)=D.mask.
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma chosen_literal op:List.In op D.operations ->D.literal64(selected op)=D.literal op.
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma chosen_guard op:List.In op D.operations ->M.guard(chosen_row op)=E.condition_node(selected op).
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma chosen_function op:List.In op D.operations ->M.function_tag(chosen_row op)=op.
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma chosen_fu op:List.In op D.operations ->M.fu_bits(M.kind(chosen_row op))=from_nat 3 3.
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma prefix_certificate op:List.In op D.operations ->all(fun e=>(size(D.mask64 e)==64)&&
 (andB(D.literal op)(D.mask64 e)!=andB(D.literal64 e)D.mask))(take(D.selected_index op)(E.entries false))=true.
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma prefix_guards op:List.In op D.operations ->map M.guard(take(D.selected_index op)M.table)=map E.condition_node(take(D.selected_index op)(E.entries false)).
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma table_split op:List.In op D.operations ->M.table=take(D.selected_index op)M.table++chosen_row op::drop(D.selected_index op).+1 M.table.
Proof.
 cbn[D.operations List.In]. move=>[Same|[Same|[Same|[Same|[Same|[Same|Impossible]]]]]];
 try contradiction;subst op;vm_compute;reflexivity.
Qed.
Lemma selected_member op:List.In op D.operations ->List.In(selected op)(E.entries false).
Proof. move=>Class. exact(OriginalX0Assertion.nth_list_member _ _ _ _(selected_bound op Class)). Qed.
Theorem base_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 List.In op D.operations ->
 D.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3.
Proof.
 move=>Class Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false(selected op)(selected_member op Class).
 have Match:E.matches(selected op)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite D.normalized_match(chosen_mask op Class)(chosen_literal op Class). exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(E.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(D.selected_index op)(E.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=S.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(prefix_certificate op Class)Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(E.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite D.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))D.mask(D.mask64 e)(D.literal op)(D.literal64 e)(size_from_nat _ _)Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(M.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take(D.selected_index op)M.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map M.guard _ _ Member.
   change(List.In(M.guard r)(map M.guard(take(D.selected_index op)M.table)))in GM. rewrite(prefix_guards op Class)in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(M.guard(chosen_row op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(chosen_guard op Class)Selected.
 have[Function FU]:=S.first_hit _ (chosen_row op)(drop(D.selected_index op).+1 M.table)_ Prefix Active.
 rewrite -(table_split op Class)in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(S.low_from_size _ _ FSize)M.function_table_fold Function(chosen_function op Class)in FValue.
 rewrite(S.low_from_size _ _ USize)M.fu_table_fold FU(chosen_fu op Class)in UValue.
 exact(conj FValue UValue).
Qed.
Print Assumptions base_fields.
End CSRFunctionPriorityFields.
