From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineReturnActual.
From NutProof Require DUTMemoryProductiveWalkerMath DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineControl DUTMemoryQueryAlreadyOutObserve DUTLSUPFRoute.
From NutProof Require DUTMemoryWalkerMissPhaseMath DUTMemorySuccessfulIdleStep.
Module DUTMemoryWalkerMissPredecessor.
Definition miss(word:bits):bool:=DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.miss3(nth false word 0)(nth false word 1)(nth false word 2).
Theorem actual_next_miss_predecessor {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 b&&c=false ->
 miss(Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 miss(Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true \/
 (Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 /\ is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true).
Proof.
 move=>Need Out Mode Good Entered.
 have[Raw Rest]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c Need Out Mode.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw in Entered.
 case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Entered;last discriminate Entered.
 change(DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.miss3(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_1[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_2[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))=true)in Entered.
 case OldMiss:(DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.miss3 a b c).
 - left. by rewrite Mode.
 - case NonIdle:(a||(b||c)).
   + have NoNext:=DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.other_phase_no_miss a b c(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Good OldMiss NonIdle.
     rewrite NoNext in Entered. discriminate Entered.
   + have IdleBits:a=false /\ b=false /\ c=false by destruct a,b,c;try discriminate NonIdle;repeat split.
     destruct IdleBits as[A[B C]]. subst a b c.
     right. split;first exact Mode.
     have RawFalse:=DUTMemoryWalkerMissPhaseMath.DUTMemoryWalkerMissPhaseMath.idle_enters_miss(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Entered.
     unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values in RawFalse.
     have HitZero:is_zero(Store.acc 5440%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
     { rewrite -(DUTMemorySuccessfulIdleStep.DUTMemorySuccessfulIdleStep.raw_hits_equal view).
       case Bit:(is_zero(Store.acc 5439%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in RawFalse;first exact Bit. discriminate RawFalse. }
     have N5440:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5440%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 5425%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 2(erefl true)).
     have RawWord:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5440%positive(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 5425%num))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(erefl true)N5440.
     unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values in RawWord. rewrite HitZero in RawWord.
     have NHit:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4936%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 5440%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3(erefl true)).
     have ZeroHit:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::] _ _ 4936%num 3622%num 5440%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_3622 view)(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(or_intror RawWord)NHit.
     by rewrite ZeroHit.
Qed.
Print Assumptions actual_next_miss_predecessor.
End DUTMemoryWalkerMissPredecessor.
