From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineInitialFaultClear DUTMemoryRequestPipelineFrame DUTMemoryRequestPipelineTransition EffectiveWriteIntent.
Module CSRRetainedPageFaultQueryWords.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem execution_words q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 exists query_bit load_bit store_bit,
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::query_bit] /\
 Store.acc 4302%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::load_bit] /\
 Store.acc 4300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::store_bit].
Proof.
 move=>E.
 destruct E as[initial_inputs first_inputs first_states first_view First Prefix FirstHistory|n older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Prior Prefix NextHistory].
 - have Query:=DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.first_edge_idle choices initial_inputs initial _ first_inputs first_states first_view DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query First.
   have[Load Store]:=DUTMemoryRequestPipelineInitialFaultClear.DUTMemoryRequestPipelineInitialFaultClear.first_fault_clear choices initial_inputs initial _ first_inputs first_states first_view First.
   exists false,false,false. exact(conj Query(conj Load Store)).
 - have QWidth:size(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store v1))= 1.
   { rewrite(DUTMemoryRequestPipelineFrame.DUTMemoryRequestPipelineFrame.current_carry choices _ _ _ _ _ _ _ v0 v1 DUTMemoryRequestPipelineBindings.DUTMemoryRequestPipelineBindings.Query).
     exact(DUTMemoryRequestPipelineTransition.DUTMemoryRequestPipelineTransition.query_next_width_one v0). }
   have LW:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices _ _ _ _ _ _ _ v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.LoadFault.
   have SW:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices _ _ _ _ _ _ _ v0 v1 DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.StoreFault.
   have[bit Q]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ QWidth.
   have[l LF]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ LW.
   have[t SF]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ SW.
   exists bit,l,t. exact(conj Q(conj LF SF)).
Qed.
Theorem active_query_word q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>E Active.
 have[bit[l[t[Q[LF SF]]]]]:=execution_words q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output E.
 rewrite Q in Active. destruct bit;first exact Q. discriminate Active.
Qed.
Print Assumptions execution_words.
Print Assumptions active_query_word.
End CSRRetainedPageFaultQueryWords.
