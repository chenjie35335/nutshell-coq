From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryFURowSemantics DUTMemoryFunctionSelection DUTDecoderSourceFault DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTRawRegisterIndex MemoryProofSupportDomain ReferenceMemoryWidthFromMask.
Module DUTMemoryRawFUSelection.
Definition is_lsu r:=match DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r with DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.LSU=>true|_=>false end.
Definition paired:=zip DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Lemma pairs_left:map fst paired=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. vm_compute;reflexivity. Qed.
Lemma pairs_right:map snd paired=DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Proof. vm_compute;reflexivity. Qed.
Lemma pairs_guards:all(fun p=>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard p.1==DUTClassMaskConditions.DUTClassMaskConditions.condition_node p.2)paired=true.
Proof. vm_compute;reflexivity. Qed.
Lemma memory_selected:all(fun d=>has(fun p=>(DUTClassMaskConditions.DUTClassMaskConditions.condition_node p.2==DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id d)&&
 (DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 p.2==ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)&&(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 p.2==ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d)&&is_lsu p.1)paired)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute;reflexivity. Qed.
Lemma non_lsu_disjoint:all(fun d=>all(fun p=>is_lsu p.1 ||
 (andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 p.2)!=andB(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.literal32 p.2)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)))paired)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute;reflexivity. Qed.
Lemma list_has_witness {A:Type}(f:A->bool)xs:has f xs=true ->exists x,List.In x xs /\ f x=true.
Proof.
 induction xs as[|x xs IH];first discriminate.
 cbn[has]. move/orP=>[Head|Tail].
 - exists x. exact(conj(or_introl(erefl _))Head).
 - have[y[Member Hit]]:=IH Tail. exists y. exact(conj(or_intror Member)Hit).
Qed.
Lemma paired_left p:List.In p paired ->List.In p.1 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Proof. move=> Member. rewrite -pairs_left. exact(List.in_map fst _ _ Member). Qed.
Lemma paired_right p:List.In p paired ->List.In p.2 DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Proof. move=> Member. rewrite -pairs_right. exact(List.in_map snd _ _ Member). Qed.
Lemma fold_one rows store:
 (forall r,List.In r rows ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r<>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.LSU ->is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)=true) ->
 (exists r,List.In r rows /\DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.LSU /\is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)=false) ->
 DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold rows store=from_nat 3 1.
Proof.
 induction rows as[|r rows IH];move=> Zero[chosen[Member[Kind Active]]];first contradiction.
 cbn[DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold]. case Head:(is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)).
 - apply IH.
   + move=> other Other Different. exact(Zero other(or_intror Other)Different).
   + exists chosen. split.
     * destruct Member as[Same|Rest];last exact Rest. subst chosen. rewrite Head in Active. discriminate Active.
     * exact(conj Kind Active).
 - destruct(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r)eqn:HeadKind;try reflexivity;
   have Clear:=Zero r(or_introl(erefl _))ltac:(rewrite HeadKind;discriminate);
   rewrite Head in Clear;discriminate Clear.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem ordinary_memory_fold d:List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 move=> Member Pattern.
 have DF:=proj1(List.Forall_forall _ _)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors_facts d Member.
 have MaskSize:size(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=32.
 { by rewrite /ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask size_zext(@DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_size d DF)(subnKC(@DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bound32 d DF)). }
 have NonLSU:forall r,List.In r DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table ->DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r<>DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.LSU ->is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=> r RM Different. rewrite -pairs_left in RM.
   apply List.in_map_iff in RM as[p[Same PM]]. destruct p as[rf re]. cbn in Same. subst rf.
   have RMember:=paired_right(r,re)PM.
   have Guard:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pairs_guards PM. move/eqP:Guard=>Guard.
   have Checks:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ non_lsu_disjoint Member.
   have Disjoint:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checks PM.
   have NotLsu:is_lsu r=false.
   { unfold is_lsu. destruct(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r)eqn:Kind;try reflexivity. exfalso. apply Different. reflexivity. }
   rewrite NotLsu orFb in Disjoint.
   case Active:(is_zero(Store.acc(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)) );first reflexivity.
   have Other:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.selected_pattern view re RMember ltac:(rewrite -Guard;exact Active).
   have[_[_[_[_[RSize _]]]]]:=proj1(List.Forall_forall _ _)DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.all_padded re RMember.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)(DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.mask32 re)(size_low _ _)MaskSize RSize.
   rewrite Pattern Other in Cross. rewrite Cross eqxx in Disjoint. discriminate Disjoint. }
 have Has:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ memory_selected Member.
 have[p[PM Hit]]:=list_has_witness _ _ Has. move/andP:Hit=>[Plan Lsu]. move/andP:Plan=>[/andP[/eqP Guard /eqP Mask]/eqP Literal].
 have Selected:=DUTMemoryFURowSemantics.DUTMemoryFURowSemantics.pattern_selected view p.2(paired_right p PM)ltac:(rewrite Mask Literal;exact Pattern).
 have SameGuard:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pairs_guards PM. move/eqP:SameGuard=>SameGuard.
 apply fold_one;first exact NonLSU.
 exists p.1. split;first exact(paired_left p PM). split.
 - unfold is_lsu in Lsu. destruct(DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind p.1);try discriminate Lsu;reflexivity.
 - by rewrite SameGuard Selected.
Qed.
Theorem raw_memory_fu_one d:List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d ->
 MemoryProofSupportDomain.MemoryProofSupportDomain.decode_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1.
Proof.
 move=> Member Pattern[IRQ[PF Access]].
 have Fault:=DUTDecoderSourceFault.DUTDecoderSourceFault.fault_clear_characterization view.
 have Clear59:is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Fault IRQ PF /=. apply/orP. destruct Access as[Address|VM];[left;exact Address|right;by rewrite VM]. }
 have[_ Copy]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have Clear:is_zero(Store.acc 50656%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Copy Clear59.
 have Fold:=ordinary_memory_fold d Member Pattern.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have [_ [_ Value]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite Value /DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 Clear DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold Fold. reflexivity.
Qed.
End Actual.
Print Assumptions raw_memory_fu_one.
End DUTMemoryRawFUSelection.
