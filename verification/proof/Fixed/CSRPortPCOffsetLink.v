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
Module CSRPortPCOffsetLink.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane CSRPortPCBitsControl.CSRPortPCBitsControl.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition decoded past (b:bool):=forall issue f pkt,
 RFCSRIssue.issued past=Some issue ->RFCSRPush.issued f past=Some (pkt,true) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 extract 1 0 (Store.acc 83858%num pkt)=[::true;true] /\
 Store.acc 85433%num pkt=from_nat 4 (if b then 1 else 7) /\
 (b=false ->CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.direct issue).
Theorem aligned choices init start xs final u w x past v:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false -> is_zero (Store.acc 75730%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->
 eligible v ->RFJointFormatRef.arm_at u 64 v ->decoded past (branch v) ->
 low 39 (Store.acc 52564%num u)=low 39 (Store.acc (if branch v then 76074%num else 76116%num) x).
Proof.
 move=> Init Log Live Normal Fire Good Pick Mode.
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have [Bits [Kind Gate]]:=Mode issue f _ Issued Push Index.
 have Word:=CSRPortPCOffsetWord.CSRPortPCOffsetWord.actual xv wv uv Snap _ _ _ _ _ _ Pre Issued Push Index Live Normal.
 have Eq:=CSRPortPCOffsetPair.CSRPortPCOffsetPair.pair Snap (ActualEdgeSnapshot.snap uv) true v Good Pick Word Bits Kind.
 have [Cond Direct]:=CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.actual _ _ _ _ _ _ _ _ _ _ Old Issued Push Index.
 unfold lane_store in Cond,Direct |- *.
 rewrite Eq. case C0:(branch v).
 - by rewrite Cond (low_low _ (Logic.eq_refl true:39<=64)).
 by rewrite (Direct (Gate C0)) (low_low _ (Logic.eq_refl true:39<=64)).
Qed.
Print Assumptions aligned.
End CSRPortPCOffsetLink.
