From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Actual DUTMemoryFunctionSelection DUTClassMaskConditions DecoderMaskProjection DUTIMCSRMaskExclusion DUTRawRegisterIndex MInstructionCaptureFUCause DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0.
Module DUTCompressedNoMOUFU.







Definition guards:=map NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard(filter(fun r=>match NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r with NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU4=>true|_=>false end)NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table).
Definition entries:=filter(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in guards)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false).
Lemma coverage:all(fun guard=>has(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)entries)guards=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ordinary_masks:all(fun e=>(low 2(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)==ones 2)&&(low 2(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e)==ones 2))entries=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_fu4 rows store:
 (forall r,List.In r rows ->NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r=NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.FU4 ->is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)=true) ->
 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold rows store<>from_nat 3 4.
Proof.
 elim:rows=>[|r rest IH]Off;first discriminate.
 cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_fold]. case Active:(is_zero(Store.acc(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.guard r)store)).
 - apply IH. move=>other Member Kind. exact(Off other(or_intror Member)Kind).
 - destruct(NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.kind r)eqn:Kind;cbn[NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_bits];try discriminate.
   have Clear:=Off r(or_introl Logic.eq_refl)Kind. by rewrite Active in Clear.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp Store.acc NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries0 NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries1 NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.table.
Theorem actual_normal {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 4.
Proof.
 move=>Compressed.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawC:low 2(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2.
 { move:Compressed. by rewrite Raw NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(Logic.eq_refl true:2<=64)). }
 have Disabled:forall guard,List.In guard guards ->is_zero(Store.acc guard(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { move=>guard Member.
   have Cover:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ coverage Member.
   have[e[Entry Same]]:=@DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.has_list_exists NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e==guard)entries Cover.
   move/eqP:Same=>Same.
   have/andP[/eqP Mask /eqP Literal]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ordinary_masks Entry.
   have Original:=DUTIMCSRMaskExclusion.DUTIMCSRMaskExclusion.filtered_member NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entry(fun e=>NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e\in guards)(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.entries false)e Entry.
   have Actual:=NutProof.DUTClassMaskConditions.DUTClassMaskConditions.actual_condition view false e Original.
   change(Store.acc(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Actual.
   case Match:(NutProof.DUTClassMaskConditions.DUTClassMaskConditions.matches e(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Actual.
   - move/eqP:Match=>Match.
     change(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.literal64 e=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(andB(Store.acc 48390%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(NutProof.DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.mask64 e)))in Match.
     have Low:=f_equal(low 2)Match.
     rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _(Logic.eq_refl true:2<=64))(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 2 _ _ Mask) Literal in Low.
     by rewrite -Low eqxx in RawC.
   - by rewrite -Same Actual. }
 rewrite NutProof.DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.fu_table_fold. apply no_fu4. move=>r Member Kind. apply Disabled.
 unfold guards. apply List.in_map_iff. exists r. split;first reflexivity.
 apply List.filter_In. split;first exact Member. by rewrite Kind.
Qed.
Theorem actual_input {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))<>from_nat 3 4.
Proof.
 move=>Compressed Clear.
 have Not4:=actual_normal view Compressed.
 have [_ Copy]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have [_[Size Expr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size)/DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 Copy Zero in Expr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Size)Expr. exact Not4.
Qed.
End DUTCompressedNoMOUFU.
Print Assumptions DUTCompressedNoMOUFU.actual_normal.
