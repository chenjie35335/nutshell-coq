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
From NutFixed Require Import CSRPortPCIndirectHit CSRPortPCIndirectKind CSRPortPCIndirectWord CSRPortPCIndirectSlot
 CSRPortPCOverride CSRPortPCOperands CSRPortQueueRead CSRPortQueuePush CSRPortPCSubstitute CSRPortPCDestination.
Module CSRPortPCIndirectDispatch.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush CSRPortPCDestination.CSRPortPCDestination.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem aligned choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->Store.acc 8367%num x=zeros 3 ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->route u=Indirect ->
 low 39 (Store.acc 52564%num u)=low 39 (Store.acc 76116%num x).
Proof.
 move=> Init Log Live Unit0 Fire Ind.
 have Gate:=CSRPortPCIndirectSlot.CSRPortPCIndirectSlot.actual u. rewrite Ind in Gate.
 change (~~is_zero (Store.acc 65038%num u)=true) in Gate.
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have SnapU:=ActualEdgeSnapshot.snap uv.
 have Normal:is_zero (Store.acc 75730%num (lane_store uv))=false.
 { case E:(is_zero (Store.acc 75730%num (lane_store uv)));last reflexivity.
   have N:=CSRPortPCSubstitute.CSRPortPCSubstitute.substituted SnapU Live E.
   have Hit:=CSRPortPCIndirectHit.CSRPortPCIndirectHit.lift SnapU (from_nat 32 19) Gate N. discriminate Hit. }
 have No:=CSRPortPCOverride.CSRPortPCOverride.clean _ _ _ _ _ _ Old ltac:(by rewrite Unit0).
 have Clear:=No _ _ _ Issued Push Index.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 have [K Eq]:=CSRPortPCIndirectWord.CSRPortPCIndirectWord.pair Snap SnapU (negbT Live) Gate Clear Word.
 have [Src Reg]:=CSRPortPCOperands.CSRPortPCOperands.packet Snap true false K.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Index _ _ Pre.
 have Direct:CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.direct issue:=
  conj (Logic.eq_trans (Fields SrcKind) Src) (Logic.eq_trans (Fields RfSrc) Reg).
 have [_ Path]:=CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.actual _ _ _ _ _ _ _ _ _ _ Old Issued Push Index.
 unfold lane_store in Path |- *.
 by rewrite Eq (Path Direct) (low_low _ (Logic.eq_refl true:39<=64)).
Qed.
Print Assumptions aligned.
End CSRPortPCIndirectDispatch.
