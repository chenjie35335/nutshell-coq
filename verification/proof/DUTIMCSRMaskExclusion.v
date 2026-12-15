From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DUTClassMaskConditions DUTMemoryFunctionSelection DecoderMaskProjection DecoderMaskDisjoint ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone DUTRawRegisterIndex.
Module DUTIMCSRMaskExclusion.








(* Exactly the normal table rows selecting FU3 with nonzero function:
   FENCE.I and six software CSR opcodes. ECALL/EBREAK default function0 stay. *)
Definition bad_guards:seq VarOrder.T:=[::50761%num;50897%num;50899%num;50901%num;50903%num;50905%num;50907%num].
Definition bad_entries:=filter(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e \in bad_guards)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Definition mask64 e:=zext(64-NutProof.DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.mask_word e).
Definition literal64 e:=zext(64-NutProof.DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.literal_word e).
Lemma entry_coverage:all(fun guard=>has(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)bad_entries)bad_guards=true.
Proof. vm_compute;reflexivity. Qed.
Lemma disjoint:all(fun r=>all(fun e=>andB(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)(low 32(mask64 e))!=andB(low 32(literal64 e))(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r))bad_entries)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma has_list_exists (T0:Type)(predicate:T0->bool)items:
 has predicate items=true ->exists item,List.In item items /\predicate item=true.
Proof.
 induction items as[|head tail IH];cbn[has];first discriminate.
 case Head:(predicate head);cbn.
 - move=>_. exists head. split;[left;reflexivity|exact Head].
 - move=>Tail. have[item[Member Selected]]:=IH Tail.
   exists item. split;[right;exact Member|exact Selected].
Qed.
Lemma filtered_member (T0:Type)(predicate:T0->bool)items item:
 List.In item(filter predicate items)->List.In item items.
Proof.
 induction items as[|head tail IH];cbn[filter];first contradiction.
 case Head:(predicate head);cbn[List.In].
 - move=>[Same|Member];[left;exact Same|right;exact(IH Member)].
 - move=>Member. right. exact(IH Member).
Qed.
(* Keep the concrete filtered table behind a named, opaque certificate.
   Call sites must not ask conversion to rediscover its filter expression. *)
Lemma bad_entry_original (e:NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry):
 List.In e bad_entries ->List.In e(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Proof.
 exact(@filtered_member NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry (fun x=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node x \in bad_guards)
   (NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false) e).
Qed.
Lemma match_false word e:NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->List.In e bad_entries ->NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word=false.
Proof.
 move=>[r[IM Match]]Member.
 have Row:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.members r IM.
 have[Width _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Row.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint IM.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Member.
 case Selected:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e word);last reflexivity.
 move/eqP:Selected=>Selected. change(literal64 e=LoCircuit.LoCircuit.fit(Fuint 64)(andB word(mask64 e)))in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)(low 32(mask64 e))(size_low _ _)Width(size_low _ _).
 rewrite Match -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Theorem actual_disabled {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 forall guard,List.In guard bad_guards ->is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>IM guard Member.
 have Coverage:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ entry_coverage Member.
 have[e[Entry Same]]:=@has_list_exists NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry (fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard) bad_entries Coverage. move/eqP:Same=>Same.
 have Original:List.In e(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
 { exact(bad_entry_original e Entry). }
 have RawIM:NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { move:IM. rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64. exact(fun H=>H). }
 have Value:=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e Original.
 change(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite(match_false _ e RawIM Entry)Same in Value. rewrite Value. reflexivity.
Qed.
Lemma table_classified:List.Forall(fun r=>NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag r=0 \/List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)bad_guards)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof.
 unfold NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table. repeat(apply List.Forall_cons;[cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard bad_guards List.In];intros K;try discriminate K;intuition congruence|]);constructor.
Qed.
Lemma fold_fu3_zero rows store:
 List.Forall(fun r=>NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag r=0 \/List.In(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)bad_guards)rows ->
 (forall guard,List.In guard bad_guards ->is_zero(Store.acc guard store)=true) ->
 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold rows store=from_nat 3 3 ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold rows store=from_nat 7 0.
Proof.
 induction rows as[|r rest IH];move=>Rows Disabled.
 - cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold]. move=>_. reflexivity.
 - inversion Rows as[|head tail Head Tail];subst head tail.
 cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold]. case Active:(is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)).
   + exact(IH Tail Disabled).
   + destruct(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r)eqn:Kind;cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits];try discriminate.
   move=>_. destruct(Head (Logic.eq_refl NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3))as[Zero|Bad].
     * by rewrite Zero.
     * have Clear:=Disabled _ Bad. rewrite Clear in Active. discriminate Active.
Qed.
Theorem actual_normal_fu3_function_zero {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 move=>IM. rewrite NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold.
 exact(fold_fu3_zero NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)table_classified(actual_disabled view IM)).
Qed.
Print Assumptions actual_normal_fu3_function_zero.
End DUTIMCSRMaskExclusion.
