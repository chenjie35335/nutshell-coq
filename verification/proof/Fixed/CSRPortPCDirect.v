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
From NutFixed Require Import CSRPortPCPattern CSRPortPCPatternKind CSRPortPCPatternGate
 CSRPortPCPatternCodec CSRPortPCJumpLeft CSRPortPCBaseKind RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueFields.
Module CSRPortPCDirect.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCPattern.CSRPortPCPattern CSRPortPCPatternKind.CSRPortPCPatternKind.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem pc choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false -> is_zero (Store.acc 75730%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->
 CSRPortPCPatternCodec.CSRPortPCPatternCodec.code u past false ->
 CSRPortPCJumpLeft.CSRPortPCJumpLeft.from_pc past.
Proof.
 move=> Init Log Live Normal Fire [Clean [a [Jump Pick]]].
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 have Pattern:=CSRPortPCPatternGate.CSRPortPCPatternGate.mask (ActualEdgeSnapshot.snap uv) a _ Pick Word.
 have [Kind _]:=CSRPortPCPatternKind.CSRPortPCPatternKind.actual Snap _ (Clean _ _ _ Issued Push Index) Pattern.
 rewrite Jump in Kind.
 have D:=CSRPortPCBaseKind.CSRPortPCBaseKind.packet Snap a Kind Jump Pattern.
 have K:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Index _ _ Pre RFPortForwardQueueRead.RFPortForwardQueueRead.Kind1.
 change (Store.acc 8503%num issue=C.fit (Fuint 1) (Store.acc 3349%num (C.current_values st))) in K.
 move=> z Z. rewrite Issued in Z. injection Z as Eq. subst z.
 exact (Logic.eq_trans K D).
Qed.
Print Assumptions pc.
End CSRPortPCDirect.
