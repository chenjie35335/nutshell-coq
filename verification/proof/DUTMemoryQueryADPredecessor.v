From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineReturnActual DUTMemoryRequestPipelineReturnStep DUTMemoryQueryADPhaseMath.
Module DUTMemoryQueryADPredecessor.
Lemma ad_field {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 Store.acc 5382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_5382_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)].
Proof.
 have H5388:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5388 view a b c .
 have H4909:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_4909 view a b c H5388.
 have H5384:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5384 view a b c H4909.
 have H5387:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5387 view a b c .
 have H4910:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_4910 view a b c H5387.
 have H5386:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5386 view a b c H4910.
 have H5385:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5385 view a b c .
 have H5383:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5383 view a b c H5386 H5385.
 have H5382:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5382 view a b c H5384 H5383.
 exact H5382.
Qed.
Theorem next_ad_predecessor {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 3 ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 \/
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2 \/
 (Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 /\ Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\ Store.acc 5382%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]).
Proof.
 move=>Need Out Mode Entered.
 have[Raw[Load[Store Hit]]]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view a b c Need Out Mode.
 have AD:=ad_field view a b c.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw in Entered.
 case Reset:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Entered;last discriminate Entered.
 have Rule:=DUTMemoryQueryADPhaseMath.DUTMemoryQueryADPhaseMath.next_ad_predecessor a b c(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view).
 have N0:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true.
 { injection Entered. move=>C B A. exact A. }
 have N1:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_1[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true.
 { injection Entered. move=>C B A. exact B. }
 have N2:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_2[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { injection Entered. move=>C B A. exact C. }
 rewrite N0 N1 N2 in Rule. cbn in Rule.
 move/orP:Rule=>[Old|New].
 - move/orP:Old=>[Old|Old].
   + left. destruct a,b,c;try discriminate Old;exact Mode.
   + right;left. destruct a,b,c;try discriminate Old;exact Mode.
 - move/andP:New=>[New ADOne]. move/andP:New=>[Idle HitOne].
   have Bits:a=false /\ b=false /\ c=false by destruct a,b,c;try discriminate Idle;repeat split.
   destruct Bits as[A[B C]]. subst a b c.
   right;right. split;first exact Mode. split.
   + by rewrite Hit HitOne.
   + by rewrite AD ADOne.
Qed.
Print Assumptions next_ad_predecessor.
End DUTMemoryQueryADPredecessor.
