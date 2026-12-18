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
From NutFixed Require Import CSRPortPCCompactReg CSRPortPCShortKind CSRPortPCSmallFormat CSRPortPCOverride
 CSRPortPCBlankLink CSRPortPCBlankPath CSRPortPCIndirectSlot CSRPortPCSubstitute CSRPortPCDestination.
Module CSRPortPCCompactDecode.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortPCCompactReg.CSRPortPCCompactReg CSRPortPCDestination.CSRPortPCDestination.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition short k:=match k with Call|Jump=>true|_=>false end.
Theorem blank choices start xs final u w x past:
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->Store.acc 8367%num x=zeros 3 ->
 short (route u)=true ->
 CSRPortPCBlankLink.CSRPortPCBlankLink.coded past.
Proof.
 move=> Log Live Unit0 Tiny.
 have [b On]:exists b,~~is_zero (Store.acc (port b) u).
 { have D:=CSRPortPCIndirectSlot.CSRPortPCIndirectSlot.actual u.
   case:(route u) in D Tiny;try discriminate Tiny;[exists true|exists false];exact D. }
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x.
 have SnapU:=ActualEdgeSnapshot.snap uv.
 have Normal:is_zero (Store.acc 75730%num (lane_store uv))=false.
 { case E:(is_zero (Store.acc 75730%num (lane_store uv)));last reflexivity.
   have N:=CSRPortPCSubstitute.CSRPortPCSubstitute.substituted SnapU Live E.
   have [Hit _]:=CSRPortPCCompactReg.CSRPortPCCompactReg.actual SnapU b (from_nat 32 19) On N.
   have B:=CSRPortPCShortKind.CSRPortPCShortKind.length _ _ Hit. destruct b;discriminate B. }
 have No:=CSRPortPCOverride.CSRPortPCOverride.clean _ _ _ _ _ _ Old ltac:(by rewrite Unit0).
 move=> issue f pkt Issued Push Index. have Clear:=No issue f pkt Issued Push Index.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
    (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 have [Hit NZ]:=CSRPortPCCompactReg.CSRPortPCCompactReg.actual SnapU b _ On Word.
 have B:=CSRPortPCShortKind.CSRPortPCShortKind.length _ _ Hit.
 have Format:=CSRPortPCShortKind.CSRPortPCShortKind.actual Snap _ Hit (fun _=>NZ).
 have Kind:=CSRPortPCSmallFormat.CSRPortPCSmallFormat.actual Snap _ Clear Hit (fun _=>NZ).
 have K:Store.acc 85433%num (C.current_values st)=from_nat 4 4 by destruct b;exact Kind.
 have [Src Reg]:=CSRPortPCOperands.CSRPortPCOperands.packet Snap true false K.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Pre.
 split;first (destruct b;exact B). split;first (destruct b;exact Format).
 exact (conj (Logic.eq_trans (Fields SrcKind) Src) (Logic.eq_trans (Fields RfSrc) Reg)).
Qed.
Print Assumptions blank.
End CSRPortPCCompactDecode.
