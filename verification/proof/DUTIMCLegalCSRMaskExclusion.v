From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTIMCSRMaskExclusion FrontendIMCLegalInstructionDomain ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DUTClassMaskConditions DUTMemoryFunctionSelection DecoderMaskProjection DecoderMaskDisjoint ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone DUTRawRegisterIndex.
Module DUTIMCLegalCSRMaskExclusion.
Lemma compressed_bad_low:
 all(fun e=>(low 2(DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.mask64 e)==ones 2) &&
 (low 2(DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.literal64 e)==ones 2))DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_entries=true.
Proof. vm_compute;reflexivity. Qed.
Lemma match_false word e:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word ->List.In e DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_entries ->DUTClassMaskConditions.DUTClassMaskConditions.matches e word=false.
Proof.
 move=>[IM|Compressed] Member.
 - exact(DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.match_false word e IM Member).
 - have Different:=FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low_two word Compressed.
   have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ compressed_bad_low Member.
   move/andP:Cert=>[/eqP Mask /eqP Literal].
   case Selected:(DUTClassMaskConditions.DUTClassMaskConditions.matches e word);last reflexivity.
   move/eqP:Selected=>Selected.
   change(DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.literal64 e=LoCircuit.LoCircuit.fit(Fuint 64)(andB word(DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.mask64 e)))in Selected.
   have Low:=f_equal(low 2)Selected.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (Logic.eq_refl true:2<=64))
    DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
   have One:=andB1(low 2 word). rewrite size_low in One.
   rewrite One in Low. by rewrite -Low eqxx in Different.
Qed.
Theorem actual_disabled {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 forall guard,List.In guard DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_guards ->is_zero(Store.acc guard(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>IM guard Member.
 have Coverage:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.entry_coverage Member.
 have[e[Entry Same]]:=@DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists DUTClassMaskConditions.DUTClassMaskConditions.entry (fun e=>DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard) DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_entries Coverage. move/eqP:Same=>Same.
 have Original:List.In e(DUTClassMaskConditions.DUTClassMaskConditions.entries false).
 { exact(DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_entry_original e Entry). }
 have RawIM:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { move:IM. rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view)FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_fit64. exact(fun H=>H). }
 have Value:=DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e Original.
 change(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite(match_false _ e RawIM Entry)Same in Value. rewrite Value. reflexivity.
Qed.
Lemma table_classified:List.Forall(fun r=>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag r=0 \/List.In(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_guards)DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof.
 unfold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table. repeat(apply List.Forall_cons;[cbn[DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_guards List.In];intros K;try discriminate K;intuition congruence|]);constructor.
Qed.
Lemma fold_fu3_zero rows store:
 List.Forall(fun r=>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3 ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_tag r=0 \/List.In(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_guards)rows ->
 (forall guard,List.In guard DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.bad_guards ->is_zero(Store.acc guard store)=true) ->
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold rows store=from_nat 3 3 ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold rows store=from_nat 7 0.
Proof.
 induction rows as[|r rest IH];move=>Rows Disabled.
 - cbn[DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold]. move=>_. reflexivity.
 - inversion Rows as[|head tail Head Tail];subst head tail.
 cbn[DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_fold]. case Active:(is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)).
   + exact(IH Tail Disabled).
   + destruct(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r)eqn:Kind;cbn[DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits];try discriminate.
   move=>_. destruct(Head (Logic.eq_refl DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU3))as[Zero|Bad].
     * by rewrite Zero.
     * have Clear:=Disabled _ Bad. rewrite Clear in Active. discriminate Active.
Qed.
Theorem actual_normal_fu3_function_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.value_50652(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 move=>IM. rewrite DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.function_table_fold.
 exact(fold_fu3_zero DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table(ActualRegisterLane.ActualRegisterLane.lane_store view)table_classified(actual_disabled view IM)).
Qed.

End DUTIMCLegalCSRMaskExclusion.
