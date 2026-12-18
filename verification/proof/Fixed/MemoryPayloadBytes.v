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
From NutFixed Require Import MemoryPayloadQueue MemoryPayloadOrigin MemoryPayloadHeld MemoryPayloadSizeTrace RFPortLoadHistoryIssue
 MemoryDataRequest MemoryDataQueueDataCapture MemoryDataQueueDataFormat MemoryDataAddressRoute.
Module MemoryPayloadBytes.
Import MemoryPayloadQueue.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 MemoryDataQueuePorts.MemoryDataQueuePorts MemoryWidthQueue MemoryWidthSignal
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation sent:=MemoryWidthLaunch.sent.
Local Notation origin:=CSRPortEventTrace.CSRPortEventTrace.origin.
Local Notation code:=MemoryWidthEX.code.
Local Notation fit64:=(C.fit (Fuint 64)).
Local Notation fit39:=(C.fit (Fuint 39)).
Definition operands past:=match RFCSRIssue.issued past,origin past with
 | Some issue,Some(pkt,p)=> C.fit (Fuint 64) (LoFirrtl.addB_ext
   (C.fit (Fuint 64) (Store.acc 8926%num issue)) (C.fit (Fuint 64) (decoded Immediate p pkt)))
 | _,_=>zeros 64 end.
Definition data past:=match RFCSRIssue.issued past with
 | Some issue=>MemoryDataQueueDataCapture.MemoryDataQueueDataCapture.sent
    (nth false (MemoryPayloadSizeTrace.issue past) 0) (nth false (MemoryPayloadSizeTrace.issue past) 1)
    (fit64 (Store.acc 8925%num issue))
 | None=>zeros 64 end.
Definition issue f past:=if f is StoreValue then data past else
 MemoryDataAddressRoute.MemoryDataAddressRoute.address_format (fit39 (operands past)).
Section Field.
Variable f:item.
Local Notation load:=(direction f).
Fixpoint request stores:option bits:=
 match stores with
 |[::]=>None
 |x::past=>if sent x then Some (issue f past) else request past end.
Definition answer x past:=if current load x then request past else None.
Fixpoint queue stores:option bits:=
 match stores with
 |[::]=>None
 |x::past=>if active x (fire (port load)) then answer x past else queue past end.
Definition observed stores:=
 match stores with
 |[::]=>None
 |x::past=>if active x (empty load) then answer x past else queue past end.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma packet xs final x past rest:
 RFObservation.logged choices initial xs final (x::past) ->
 samples inputs=xs++rest ->sent x ->MemoryPayloadQueue.source f x=issue f past.
Proof.
 move=> Log Split Hit.
 have Size:=MemoryPayloadSizeTrace.packet choices inputs initial Init Along _ _ _ _ _ Log Split Hit.
 have [_ [_ [_ [_ U]]]]:=MemoryWidthOwner.source choices inputs Along initial xs final (x::past) x
    Init Log rest Split (or_introl Logic.eq_refl) Hit.
 have [q [before [j [v [Old [X [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x xs. rewrite -cats1 -catA in Split.
 have Live:RFCSRIssue.L.held RFCSRIssue.G.Unit (lane_store v)<>zeros 3.
 { change (Store.acc 8367%num (lane_store v)<>zeros 3). rewrite U. discriminate. }
 have [_ [i [_ [idx [pkt [p [_ [Issued [Push Pos]]]]]]]]]:=
   CSRPortLoggedUnit.CSRPortLoggedUnit.origin _ _ _ _ _ _ Init Old _ _ _ v Live.
 have Present:origin past=Some(pkt,p).
 { unfold CSRPortEventTrace.CSRPortEventTrace.origin.
   by rewrite Issued (CSRPortEventTrace.CSRPortEventTrace.positioned _ _ Pos) Push. }
 have Shape:=MemoryPayloadHeld.edge choices inputs initial Init Along q (j::rest) _ _ _ v Split
     (MemoryWidthHistory.execute _ _ _ _ _ Old).
 have Right:MemoryPayloadHeld.payload (lane_store v)=fit64 (Store.acc 8925%num i):=
   RFCSRIssue.history choices initial _ _ Issued _ _ _ _ _ v Old RFCSRIssue.G.Right.
 have Val:MemoryPayloadOrigin.data (lane_store v)=data past.
 { have W:size (code (lane_store v)) = 2 by rewrite /MemoryWidthEX.code size_low.
   have Bits:code (lane_store v)=[::nth false (MemoryPayloadSizeTrace.issue past) 0;
        nth false (MemoryPayloadSizeTrace.issue past) 1].
   { rewrite -Size. move:W. case:(code (lane_store v))=>[|a [|b [|z tail]]];by [].
   }
   by rewrite /data Issued /MemoryPayloadOrigin.data (proj2 Shape _ _ Bits) Right. }
 have Base:MemoryPayloadHeld.base (lane_store v)=fit64 (Store.acc 8926%num i):=
   RFCSRIssue.history choices initial _ _ Issued _ _ _ _ _ v Old RFCSRIssue.G.Left.
 have Offset:=RFLoadIssue.history choices initial _ _ Issued _ _ _ _ _ v Old.
 have Fields:=RFLoadDispatch.fields choices initial _ _ _ _ _ Issued Push Pos _ _ Old Immediate.
 change (Store.acc 8488%num i=decoded Immediate p pkt) in Fields.
 have Addr:MemoryPayloadOrigin.addr (lane_store v)=issue LoadLocation past.
 { rewrite /MemoryPayloadOrigin.addr (proj1 Shape) fit_idempotent Base /MemoryPayloadHeld.offset Offset.
   by rewrite /issue /operands Issued Present MemoryDataRequest.MemoryDataRequest.fit39_over64
     /RFLoadIssue.fresh Fields. }
 destruct f;[exact Addr|exact Addr|exact Val].
Qed.
Theorem actual xs final stores:
 RFObservation.logged choices initial xs final stores ->
 forall rest,samples inputs=xs++rest ->
 option_map (MemoryPayloadQueue.source f) (MemoryWidthOwner.newest stores)=request stores /\
 option_map (MemoryPayloadQueue.source f) (MemoryWidthOwner.buffered load stores)=queue stores /\
 option_map (MemoryPayloadQueue.source f) (MemoryWidthOwner.owner load stores)=observed stores.
Proof.
 move=> Log. induction Log as [|p prev past i states st Log IH Eval At];move=> rest Split.
 - exact (conj Logic.eq_refl (conj Logic.eq_refl Logic.eq_refl)).
 have Full:samples inputs=p++i::rest by rewrite Split -cats1 -catA.
 have [Recent [Waiting _]]:=IH _ Full.
 pose x:=C.current_values st.
 have Response:option_map (MemoryPayloadQueue.source f) (MemoryWidthOwner.response load x past)=answer x past.
 { unfold MemoryWidthOwner.response,answer. case:(current load x);[exact Recent|reflexivity]. }
 split.
 - change (option_map (MemoryPayloadQueue.source f) (if sent x then Some x else MemoryWidthOwner.newest past)=
      (if sent x then Some (issue f past) else request past)).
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
End Field.
Print Assumptions actual.
End MemoryPayloadBytes.
