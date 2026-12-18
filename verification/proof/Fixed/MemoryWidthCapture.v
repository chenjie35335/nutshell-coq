From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortJointZeroPath RFPortJointPipeHistory
 RFPortJointPipeCone MemoryQueueOccupancyCone MemoryDataQueuePorts MemoryWidthSignal MemoryWidthQueue.
Module MemoryWidthCapture.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes CSRRead
 MscratchWriteOwnerZero.MscratchWriteOwnerZero RFJointZeroPath MemoryWidthSignal.
Definition src (load:bool):=if load then 989%num else 981%num.
Lemma transfer load:
 CheckerWiring.chain S.table S.base regs 1 (RFJointPipeCone.valid load) (src load)
 (if load then [::92355;92669;93327;93005;94490;102488] else [::92362;92673;93331;93009;94494;102492]).
Proof. destruct load;vm_compute;reflexivity. Qed.
Lemma nodes :
 [&&hit 989%num (ref 1798%num),hit 1798%num (ref 1799%num),
 hit 1799%num (gate (ref 1808%num) (ref 1817%num) blank),
 hit 1817%num (gate (ref 13%num) (num 1 [::true]) blank),
 hit 981%num (ref 1790%num),hit 1790%num (ref 1791%num),
 hit 1791%num (gate (ref 1808%num) (ref 1811%num) blank),
 hit 1811%num (gate (ref 13%num) blank (ref 1823%num)) &
 hit 1823%num (gate (ref 11%num) (num 1 [::true]) blank)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma push load: MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.push load=MemoryDataQueuePorts.MemoryDataQueuePorts.fire (MemoryWidthQueue.port load).
Proof. by destruct load. Qed.
Section Runtime.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation s:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
Lemma bool_false x c:hit x (gate (ref c) (num 1 [::true]) blank) ->
 is_zero (Store.acc c s)=true -> cold s x.
Proof.
 move=> Hit No. have [_ V]:=CSRRead.read snap _ _ Hit Logic.eq_refl.
 unfold cold. rewrite V. apply zero_fit. apply RFJointZeroPath.mux.
 - rewrite value_ref No. discriminate.
 by move=> _.
Qed.
Lemma absent load:current load s=false -> cold s (src load).
Proof.
 have /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H /andP[I /andP[J K]]]]]]]]:=nodes.
 rewrite /current /enabled. destruct load;move=> Off.
 - apply (RFJointZeroPath.alias snap _ _ A). apply (RFJointZeroPath.alias snap _ _ B).
   apply (silence v _ _ _ D). move=> Fire. apply (bool_false _ _ E).
   by rewrite Fire /= in Off;exact (negbFE Off).
 apply (RFJointZeroPath.alias snap _ _ G). apply (RFJointZeroPath.alias snap _ _ H).
 apply (silence v _ _ _ I). move=> Fire. apply (denied v _ _ _ J). move=> Read.
 apply (bool_false _ _ K). by rewrite Fire Read /= in Off;exact (negbFE Off).
Qed.
Theorem accepted load init start xs:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 enabled s (MemoryDataQueuePorts.MemoryDataQueuePorts.fire (MemoryWidthQueue.port load))=true ->
 current load s=true.
Proof.
 move=> Init Exec On. case C0:(current load s);first reflexivity.
 have Z:=absent load C0.
 have Hi:RFJointPipeHistory.high s (RFJointPipeCone.valid load)=false.
 { rewrite /RFJointPipeHistory.high (path_value snap _ _ _ _ (transfer load)).
   by rewrite (zero_fit _ _ Z). }
 have [Push _]:=RFJointPipeHistory.actual v load init start xs Init Exec.
 unfold RFJointPipeCone.captured in Push. rewrite Hi (push load) in Push.
 change (Store.acc (MemoryDataQueuePorts.MemoryDataQueuePorts.fire (MemoryWidthQueue.port load)) s=[::false]) in Push.
 rewrite /enabled Push in On. discriminate On.
Qed.
End Runtime.
Print Assumptions accepted.
End MemoryWidthCapture.
