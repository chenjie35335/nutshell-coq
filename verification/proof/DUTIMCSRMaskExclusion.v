From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DUTClassMaskConditions DUTMemoryFunctionSelection DecoderMaskProjection DecoderMaskDisjoint ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone DUTRawRegisterIndex.
Module DUTIMCSRMaskExclusion.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module R:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module B:=DUTClassMaskConditions.DUTClassMaskConditions.
Module T:=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Exactly the normal table rows selecting FU3 with nonzero function:
   FENCE.I and six software CSR opcodes. ECALL/EBREAK default function0 stay. *)
Definition bad_guards:seq VarOrder.T:=[::50761%num;50897%num;50899%num;50901%num;50903%num;50905%num;50907%num].
Definition bad_entries:=filter(fun e=>B.condition_node e \in bad_guards)(B.entries false).
Definition mask64 e:=zext(64-B.mask_width e)(B.mask_word e).
Definition literal64 e:=zext(64-B.literal_width e)(B.literal_word e).
Lemma entry_coverage:all(fun guard=>has(fun e=>B.condition_node e==guard)bad_entries)bad_guards=true.
Proof. vm_compute;reflexivity. Qed.
Lemma disjoint:all(fun r=>all(fun e=>andB(R.literal32 r)(low 32(mask64 e))!=andB(low 32(literal64 e))(R.mask32 r))bad_entries)G.im_rows=true.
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
Lemma bad_entry_original (e:B.entry):
 List.In e bad_entries ->List.In e(B.entries false).
Proof.
 exact(@filtered_member B.entry (fun x=>B.condition_node x \in bad_guards)
   (B.entries false) e).
Qed.
Lemma match_false word e:D.im_word word ->List.In e bad_entries ->B.matches e word=false.
Proof.
 move=>[r[IM Match]]Member.
 have Row:=proj1(List.Forall_forall _ _)G.members r IM.
 have[Width _]:=proj1(List.Forall_forall _ _)R.padded r Row.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ disjoint IM.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Member.
 case Selected:(B.matches e word);last reflexivity.
 move/eqP:Selected=>Selected. change(literal64 e=LoCircuit.LoCircuit.fit(Fuint 64)(andB word(mask64 e)))in Selected.
 have Other:=f_equal(low 32)Selected.
 rewrite P.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(R.mask32 r)(low 32(mask64 e))(size_low _ _)Width(size_low _ _).
 rewrite Match -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Theorem actual_disabled {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 forall guard,List.In guard bad_guards ->is_zero(Store.acc guard(A.lane_store view))=true.
Proof.
 move=>IM guard Member.
 have Coverage:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ entry_coverage Member.
 have[e[Entry Same]]:=@has_list_exists B.entry (fun e=>B.condition_node e==guard) bad_entries Coverage. move/eqP:Same=>Same.
 have Original:List.In e(B.entries false).
 { exact(bad_entry_original e Entry). }
 have RawIM:D.im_word(Store.acc 48390%num(A.lane_store view)).
 { move:IM. rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)D.im_word_fit64. exact(fun H=>H). }
 have Value:=B.actual_condition view false e Original.
 change(Store.acc(B.condition_node e)(A.lane_store view)=[::B.matches e(Store.acc 48390%num(A.lane_store view))])in Value.
 rewrite(match_false _ e RawIM Entry)Same in Value. rewrite Value. reflexivity.
Qed.
Lemma table_classified:List.Forall(fun r=>T.kind r=T.FU3 ->T.function_tag r=0 \/List.In(T.guard r)bad_guards)T.table.
Proof.
 unfold T.table. repeat(apply List.Forall_cons;[cbn[T.kind T.function_tag T.guard bad_guards List.In];intros K;try discriminate K;intuition congruence|]);constructor.
Qed.
Lemma fold_fu3_zero rows store:
 List.Forall(fun r=>T.kind r=T.FU3 ->T.function_tag r=0 \/List.In(T.guard r)bad_guards)rows ->
 (forall guard,List.In guard bad_guards ->is_zero(Store.acc guard store)=true) ->
 T.fu_fold rows store=from_nat 3 3 ->T.function_fold rows store=from_nat 7 0.
Proof.
 induction rows as[|r rest IH];move=>Rows Disabled.
 - cbn[T.function_fold]. move=>_. reflexivity.
 - inversion Rows as[|head tail Head Tail];subst head tail.
 cbn[T.fu_fold T.function_fold]. case Active:(is_zero(Store.acc(T.guard r)store)).
   + exact(IH Tail Disabled).
   + destruct(T.kind r)eqn:Kind;cbn[T.fu_bits];try discriminate.
   move=>_. destruct(Head (Logic.eq_refl T.FU3))as[Zero|Bad].
     * by rewrite Zero.
     * have Clear:=Disabled _ Bad. rewrite Clear in Active. discriminate Active.
Qed.
Theorem actual_normal_fu3_function_zero {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(A.lane_store view)=from_nat 3 3 ->
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652(A.lane_store view)=from_nat 7 0.
Proof.
 move=>IM. rewrite T.fu_table_fold T.function_table_fold.
 exact(fold_fu3_zero T.table(A.lane_store view)table_classified(actual_disabled view IM)).
Qed.
Print Assumptions actual_normal_fu3_function_zero.
End DUTIMCSRMaskExclusion.
