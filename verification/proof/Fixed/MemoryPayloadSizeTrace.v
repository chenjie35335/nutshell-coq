From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 EventPortCommit CheckerWiring MemoryLaneReference CSRPortResetFacts CSRPortResetWarm
 RFPortObservation ForwardNodes MemoryDataQueuePorts MemoryWidthQueue MemoryWidthHistory
 MemoryWidthSignal MemoryWidthMatch MemoryWidthLaunch MemoryWidthSame MemoryWidthEX MemoryWidthScope MemoryWidthReference MemoryDataSizes.
From NutFixed Require Import MemoryWidthOwner RFPortJointWindow RFPortCSRHistory CSRPortQueueRead CSRPortQueuePush
 CSRPortIssueRegisters CSRPortIssueCapture CSRPortLoggedUnit CSRPortEventTrace CSRPortHistoryExtras.
Module MemoryPayloadSizeTrace.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 MemoryDataQueuePorts.MemoryDataQueuePorts MemoryWidthQueue MemoryWidthSignal
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation sent:=MemoryWidthLaunch.sent.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Local Notation code:=MemoryWidthEX.code.
Definition issue past:=low 2 (match origin past with Some(pkt,p)=>decoded Op p pkt |None=>zeros 7 end).
Fixpoint request stores:option bits:=
 match stores with
 |[::]=>None
 |x::past=>if sent x then Some (issue past) else request past end.
Definition answer load x past:=if current load x then request past else None.
Fixpoint queue load stores:option bits:=
 match stores with
 |[::]=>None
 |x::past=>if active x (fire (port load)) then answer load x past else queue load past end.
Definition observed load stores:=
 match stores with
 |[::]=>None
 |x::past=>if active x (empty load) then answer load x past else queue load past end.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma packet xs final x past rest:
 RFObservation.logged choices initial xs final (x::past) ->
 samples inputs=xs++rest ->sent x ->code x=issue past.
Proof.
 move=> Log Split Hit.
 have [_ [_ [_ [_ U]]]]:=MemoryWidthOwner.source choices inputs Along initial xs final (x::past) x
    Init Log rest Split (or_introl Logic.eq_refl) Hit.
 have [q [before [j [v [Old [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x.
 have Live:RFCSRIssue.L.held RFCSRIssue.G.Unit (lane_store v)<>zeros 3.
 { change (Store.acc 8367%num (lane_store v)<>zeros 3). rewrite U. discriminate. }
 have [_ [i [_ [f [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedUnit.CSRPortLoggedUnit.origin _ _ _ _ _ _ Init Old _ _ _ v Live.
 have Present:origin past=Some(pkt,p).
 { unfold CSRPortEventTrace.CSRPortEventTrace.origin.
   by rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push. }
 have Fields:=RFLoadDispatch.fields choices initial _ _ _ _ _ Issued Push Pos _ _ Old Op.
 have Cmd:=RFCSRIssue.history choices initial _ _ Issued _ _ _ _ _ v Old RFCSRIssue.G.Func.
 change (Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (output Op) i)) in Cmd.
 by rewrite /MemoryWidthEX.code Cmd Fields fit_uint_low (low_low _ (Logic.eq_refl true:2<=7)) /issue Present.
Qed.
Theorem actual load xs final stores:
 RFObservation.logged choices initial xs final stores ->
 forall rest,samples inputs=xs++rest ->
 option_map code (MemoryWidthOwner.newest stores)=request stores /\
 option_map code (MemoryWidthOwner.buffered load stores)=queue load stores /\
 option_map code (MemoryWidthOwner.owner load stores)=observed load stores.
Proof.
 move=> Log. induction Log as [|p prev past i states st Log IH Eval At];move=> rest Split.
 - exact (conj Logic.eq_refl (conj Logic.eq_refl Logic.eq_refl)).
 have Full:samples inputs=p++i::rest by rewrite Split -cats1 -catA.
 have [Recent [Waiting _]]:=IH _ Full.
 pose x:=C.current_values st.
 have Response:option_map code (MemoryWidthOwner.response load x past)=answer load x past.
 { unfold MemoryWidthOwner.response,answer. case:(current load x);[exact Recent|reflexivity]. }
 split.
 - change (option_map code (if sent x then Some x else MemoryWidthOwner.newest past)=
      (if sent x then Some (issue past) else request past)).
   case H:(sent x);last exact Recent.
   have Whole:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval At.
   exact (f_equal (@Some bits) (packet _ _ _ _ _ Whole Split H)).
 split.
 - cbn [MemoryWidthOwner.buffered queue].
   case:(active (C.current_values st) (fire (port load)));[exact Response|exact Waiting].
 cbn [MemoryWidthOwner.owner observed].
 case:(active (C.current_values st) (empty load));[exact Response|exact Waiting].
Qed.
End Run.
Print Assumptions actual.
End MemoryPayloadSizeTrace.
