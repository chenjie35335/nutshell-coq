From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortCSRHistory RFPortJointFormatRef CSRPortPCBitsControl CSRPortPCOffsetHistory CSRPortPCOffsetPair
 CSRPortPCOffsetWord CSRPortPCResident CSRPortHistoryExtras CSRPortPCObserved CSRPortPCPulse PCPortQueue.
From NutFixed Require Import CSRPortPCPattern CSRPortPCPatternGate CSRPortPCPatternKind
 CSRPortPCOperands CSRPortDecoderFault CSRPortPCCompactBits CSRPortPCCompactPath
 CSRPortQueueRead CSRPortQueuePush CSRPortPCOffsetControl.
Module CSRPortPCPatternCodec.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortPCPattern.CSRPortPCPattern CSRPortPCPatternKind.CSRPortPCPatternKind.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition clean past:=forall issue f pkt,
 RFCSRIssue.issued past=Some issue ->RFCSRPush.issued f past=Some (pkt,true) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt.
Definition code u past (b:bool):=clean past /\ exists f,branch f=b /\ RFJointFormatRef.arm_at u 64 (slot f).
Theorem derived choices start xs final u w x past (b:bool):
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false -> is_zero (Store.acc 75730%num u)=false ->
 code u past b ->CSRPortPCOffsetControl.CSRPortPCOffsetControl.encoding u past b.
Proof.
 move=> Log Live Normal [No [a [Sel Pick]]]. subst b.
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 have Row:forall issue f pkt,RFCSRIssue.issued past=Some issue ->RFCSRPush.issued f past=Some (pkt,true) ->
   Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
   Store.acc 85433%num pkt=from_nat 4 (if branch a then 1 else 7) /\
   extract 1 0 (Store.acc 83858%num pkt)=[::true;~~compressed a] /\
   (compressed a=true ->Store.acc 85546%num pkt=CSRPortPCCompactPath.CSRPortPCCompactPath.value (branch a)) /\
   (branch a=false ->CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.direct issue).
 { move=> issue f pkt Issued Push Index. have Clear:=No issue f pkt Issued Push Index.
   have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
   subst pkt.
   have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
   have Pattern:=CSRPortPCPatternGate.CSRPortPCPatternGate.mask (ActualEdgeSnapshot.snap uv) a _ Pick Word.
   have [Kind [Bits Format]]:=CSRPortPCPatternKind.CSRPortPCPatternKind.actual Snap _ Clear Pattern.
   split;first exact Kind. split;first exact Bits. split;first exact Format.
   move=> Jump. rewrite Jump in Kind.
   have [Src Reg]:=CSRPortPCOperands.CSRPortPCOperands.packet Snap true true Kind.
   have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Pre.
   exact (conj (Logic.eq_trans (Fields SrcKind) Src) (Logic.eq_trans (Fields RfSrc) Reg)). }
 case Small:(compressed a).
 - have [Id Br]:=compact _ Small. rewrite -Br.
   apply CSRPortPCOffsetControl.CSRPortPCOffsetControl.Compact.
   + by rewrite Id.
   rewrite Br. move=> issue f pkt I P D.
   have [_ [Bits [K Right]]]:=Row issue f pkt I P D.
   rewrite Small in Bits. exact (conj Bits (conj (K Small) Right)).
 have [Valid Br]:=standard _ Small. rewrite -Br.
 apply CSRPortPCOffsetControl.CSRPortPCOffsetControl.Standard;[exact Valid|exact Pick|].
 rewrite Br. move=> issue f pkt I P D.
 have [K [Bits [_ Right]]]:=Row issue f pkt I P D.
 rewrite Small in Bits. exact (conj Bits (conj K Right)).
Qed.
Print Assumptions derived.
End CSRPortPCPatternCodec.
