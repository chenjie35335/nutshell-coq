From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortStorage RFPortCSRHistory RFPortCSRPush.
From NutUpdated Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutUpdated Require Import RFPortForwardDecode RFPortCSRInputs RFPortCSRInstruction RFPortLoadHistoryDispatch
 RFPortForwardQueueFields RFPortForwardCSR RFPortForwardSchedule.
From NutUpdated Require CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderFault CSRPortDecoderOverride
 CSRPortOperands CSRPortDecode CSRPortQueueRead CSRPortQueuePush CSRPortRS1Prior.
From NutUpdated Require Import CSRPortNonzero CSRPortLoggedPacket CSRPortLoggedIssue RFPortForwardHazard.
Module CSRPortLoggedGrant.
Import RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueuePush.RFPortForwardQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault.
From NutUpdated Require Import EventPortHistory CSRPortResetFacts CSRPortTransaction CSRPortOwnedOperation.
Lemma reset_path :
 chain S.table S.base regs 1 8544%num 2%num [::93906;102316].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
(* The low 32-bit instruction contains the same rs1 field through every
   64-bit queue and execution capture. *)
Lemma projection x :
 extract 19 15 (C.fit (Fuint 64) (C.fit (Fuint 64) x))=extract 19 15 x.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /extract.
 by rewrite !(low_low _ (Logic.eq_refl true : 20<=64)).
Qed.
Lemma packet {choices phase states st te} (snap:S.snapshot choices phase states st te) p op :
 let s:=C.current_values st in
 pattern op (Store.acc (word p) s) -> C.fit (Fuint 7) (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Op p s) <> zeros 7 ->
 decoded Kind1 p s=[::false] /\
 decoded Src1 p s=CSRPortDecode.CSRPortDecode.immediate (C.fit (Fuint 64)
  (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Instruction p s)).
Proof.
 move=> s Code Operating.
 have [Kind _]:=CSRPortNonzero.CSRPortNonzero.operating snap p op Code Operating.
 have [K I]:=RFForwardDecode.packet snap p Kind (RFCSRInputs.bottom op _ Code).
 change (C.fit (Fuint 1) (Store.acc (if p then 3349%num else 2921%num) s)=[::false] /\
  C.fit (Fuint 5) (Store.acc (if p then 3345%num else 2913%num) s)=CSRPortDecode.CSRPortDecode.immediate (C.fit (Fuint 64)
  (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Instruction p s))).
 rewrite (word_value snap p) /CSRPortDecode.CSRPortDecode.immediate.
 change (Store.acc (if p then 3349%num else 2921%num) s=[::false]) in K.
 change (Store.acc (if p then 3345%num else 2913%num) s=extract 19 15 (Store.acc (word p) s)) in I.
 rewrite K I. split;first reflexivity.
 change (C.fit (Fuint 5) (extract 19 15 (Store.acc (word p) s))=C.fit (Fuint 5) (extract 19 15 (C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc (word p) s))))).
 by rewrite projection.
Qed.
Theorem source choices start xs final x past issue f pkt p op :
 logged choices start xs final (x::past) ->
 RFCSRIssue.issued past=Some issue -> RFCSRPush.issued f past=Some (pkt,p) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 pattern op (Store.acc (word p) pkt) -> C.fit (Fuint 7) (CSRPortQueuePush.CSRPortQueuePush.decoded CSRPortQueueRead.CSRPortQueueRead.Op p pkt) <> zeros 7 ->
 Store.acc 8503%num issue=[::false] /\ Store.acc 8499%num issue=CSRPortOperands.CSRPortOperands.index x.
Proof.
 move=> Log Issued Push Pos Code Operating.
 have [px [sx [ix [v [Tail [Eq _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst x.
 have [Ex _]:=RFCSRIssue.ports _ _ _ _ _ _ _ _ _ v Tail Issued.
 have [phase [st [te [states [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail. subst pkt.
 have [K I]:=packet snap p op Code Operating.
 have F:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail.
 have D:=RFLoadDispatch.fields choices start _ _ _ _ _ Issued Push Pos _ _ Tail CSRPortQueueRead.CSRPortQueueRead.Instruction.
 cbn [CSRPortQueueRead.CSRPortQueueRead.output] in D.
 split; first exact (Logic.eq_trans (F Kind1) K).
 rewrite /CSRPortOperands.CSRPortOperands.index Ex /RFCSRIssue.inst D.
 exact (Logic.eq_trans (F Src1) I).
Qed.

(* The prefix log is derived from actual evaluation. The remaining scheduling
   condition refers only to the most recent pulse and its hold interval. *)
Definition ready accept choices start samples final x :=
 forall u w past, logged choices start samples final (u::w::x::past) ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (u::w::x::past) /\
 (forall stalls issue tail,
    past=cat stalls (issue::tail) ->
    List.Forall (fun z=>is_zero (Store.acc 8924%num z) = true) stalls ->
    RFCSRIssue.issued past=Some issue ->
    RFForwardHazard.eligible false issue (x::stalls)).
Theorem resolve accept choices init start samples final u w x past op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start samples final (u::w::x::past) ->
 CSRPortDecode.CSRPortDecode.opcode (instruction (Store.acc 76023%num x)) = literal32 op ->
 Store.acc 8366%num x <> zeros 7 ->
 is_zero (Store.acc 8544%num w)=true ->
 ready accept choices start samples final x ->
 CSRPortOperands.CSRPortOperands.forwarded accept choices start samples final x.
Proof.
 move=> Init Log Code NZ Live H.
 have [Earlier Grant]:=H u w past Log.
 have [ys [prior Prefix]]:=RFProduct.suffix _ _ _ _ _ Log [::u;w] (x::past) Logic.eq_refl.
 have [_ [issue [_ [f [pkt [p [_ [_ [Issued [Push [Pos [Pattern Operating]]]]]]]]]]]]:=
   CSRPortLoggedPacket.CSRPortLoggedPacket.ownership _ _ _ _ _ _ _ op Init Prefix Code NZ.
 have [stalls [tail [Split Quiet]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
 have Control:=Grant stalls issue tail Split Quiet Issued.
 have [Kind Addr]:=source _ _ _ _ _ _ _ _ _ _ _ Prefix Issued Push Pos Pattern Operating.
 subst past.
 have Grant0:=RFForwardHazard.resolve _ _ _ _ (x::stalls) issue tail false Prefix Control.
 exact (RFForwardCSR.derive _ _ _ _ _ _ _ _ _ _ _ _ Init
  (CSRPortLoggedIssue.CSRPortLoggedIssue.run _ _ _ _ _ Log) Log Earlier
  (conj Issued (conj Kind (conj Addr (conj Live Grant0))))).
Qed.
Definition needs accept choices start path states x op :=
 match op with RW | RS | RC => ready accept choices start path states x | _ => True end.
Theorem window accept choices init start (xs:seq C.sample) older i0 s0 i1 s1 i2 s2
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0)
 (w:edge_view choices (F.Cycle (size xs).+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle (size xs).+2) s1 i2 s2) op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs older ->
 C.lookup 2%num i1 = Some [::false] ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 CSRPortTransaction.CSRPortTransaction.fetched op (lane_store u) ->
 Store.acc 8366%num (lane_store v) <> zeros 7 ->
 needs accept choices start (rcons (rcons (rcons xs i0) i1) i2) s2 (lane_store v) op ->
 CSRPortOperands.CSRPortOperands.required accept choices start (rcons (rcons (rcons xs i0) i1) i2) s2 (lane_store v) op.
Proof.
 move=> Init Trace Low EX Mid WB Fetch NZ H.
 have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Log EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ i1 s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ i2 s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have [state [Root [Reset _]]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Mid Low.
 rewrite (view_root w) in Root. have Eq:=Some_inj Root. subst state.
 have Live:is_zero (Store.acc 8544%num (lane_store w))=true.
 { change (~~is_zero (Store.acc 76030%num (C.current_values (view_state w))) = false) in Reset.
   have Snap:=RFStorage.snapshot w.
   rewrite (path_value Snap _ _ _ _ EventPortHistory.EventPortHistory.master) in Reset.
   unfold lane_store. rewrite (path_value Snap _ _ _ _ reset_path). exact (negbFE Reset). }
 have [Word _]:=CSRPortTransaction.CSRPortTransaction.align v w u op (CSRPortOwnedOperation.CSRPortOwnedOperation.operands u WB) Fetch.
 have Code:=proj2 Fetch. rewrite Word in Code.
 have Build:=resolve accept _ _ _ _ _ (lane_store u) (lane_store w) (lane_store v) past op Init D Code NZ Live.
 destruct op;try exact Logic.I;exact (Build H).
Qed.
Print Assumptions resolve.
Print Assumptions window.
End CSRPortLoggedGrant.
