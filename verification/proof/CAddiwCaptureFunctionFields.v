From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CAddiwInstructionClassDecode CaptureFunction96Fault DUTBitwiseFunctionSelection DUTClassInputConditions.
Module CAddiwCaptureFunctionFields.
Module D:=CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.
Module E:=DUTClassMaskConditions.DUTClassMaskConditions.
Module G:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module M:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.
Module S:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Definition selected:=nth(E.Entry 0%num 0%num 0[::]0[::])(E.entries false)71.
Lemma selected_member:List.In selected(E.entries false).
Proof. do 71 right;left;reflexivity. Qed.
Lemma chosen_mask:G.mask64 selected=D.mask.
Proof. vm_compute. reflexivity. Qed.
Lemma chosen_literal:G.literal64 selected=D.literal.
Proof. vm_compute. reflexivity. Qed.
Lemma prefix_certificate:all(fun e=>(size(G.mask64 e)==64)&&
 (andB D.literal(G.mask64 e)!=andB(G.literal64 e)D.mask))(take 71(E.entries false))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma prefix_guards:map M.guard(take 71 M.table)=map E.condition_node(take 71(E.entries false)).
Proof. vm_compute. reflexivity. Qed.
Lemma table_split:M.table=take 71 M.table++M.Row 50805%num 96 M.FU0::drop 72 M.table.
Proof. vm_compute. reflexivity. Qed.
Theorem base_fields {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 50652%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 96 /\
 Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
Proof.
 move=>Pattern.
 have Selected:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false selected selected_member.
 have Match:E.matches selected(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite G.normalized_match chosen_mask chosen_literal. exact Pattern. }
 rewrite Match in Selected.
 have Earlier:List.Forall(fun e=>is_zero(Store.acc(E.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 71(E.entries false)).
 { apply List.Forall_forall. move=>e Member.
   have EM:=S.in_take _ _ _ _ Member.
   have /andP[/eqP Width Different]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ prefix_certificate Member.
   have Value:=DUTClassInputConditions.DUTClassInputConditions.actual_input_condition view false e EM.
   case Other:(E.matches e(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last by rewrite Value Other.
   have OtherMatch:=Other. rewrite G.normalized_match in OtherMatch.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.matching_cross 64(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))D.mask(G.mask64 e)D.literal(G.literal64 e)D.mask_size Width(elimT eqP Pattern)(elimT eqP OtherMatch).
   by rewrite Cross eqxx in Different. }
 have Prefix:List.Forall(fun r=>is_zero(Store.acc(M.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true)(take 71 M.table).
 { apply List.Forall_forall. move=>r Member. have GM:=List.in_map M.guard _ _ Member.
   change(List.In(M.guard r)(map M.guard(take 71 M.table)))in GM. rewrite prefix_guards in GM.
   apply List.in_map_iff in GM as[e[Same EM]]. have Off:=proj1(List.Forall_forall _ _)Earlier e EM. by rewrite Same in Off. }
 have Active:is_zero(Store.acc(M.guard(M.Row 50805%num 96 M.FU0))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite /= Selected.
 have[Function FU]:=S.first_hit _ (M.Row 50805%num 96 M.FU0)(drop 72 M.table) _ Prefix Active.
 rewrite -table_split in Function,FU.
 have[_[FSize FValue]]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[_[USize UValue]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 rewrite(S.low_from_size _ _ FSize)M.function_table_fold Function in FValue.
 rewrite(S.low_from_size _ _ USize)M.fu_table_fold FU in UValue.
 exact(conj FValue UValue).
Qed.
Theorem fitted_input_fu_zero_function {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 D.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 7 96.
Proof. move=>Pattern. exact(CaptureFunction96Fault.CaptureFunction96Fault.fitted_input_fu_zero_function view(base_fields view Pattern)). Qed.
Print Assumptions base_fields.
Print Assumptions fitted_input_fu_zero_function.
End CAddiwCaptureFunctionFields.
