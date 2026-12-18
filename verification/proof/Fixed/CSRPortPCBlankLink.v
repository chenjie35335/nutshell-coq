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
 RFPortCSRHistory RFPortJointFormatRef CSRPortPCBlankPath CSRPortPCOffsetHistory RFPortCSRInputs CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush
 CSRPortPCOffsetWord CSRPortPCResident CSRPortHistoryExtras CSRPortPCObserved CSRPortPCPulse PCPortQueue.
Module CSRPortPCBlankLink.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition coded past:=forall issue f pkt,
 RFCSRIssue.issued past=Some issue ->RFCSRPush.issued f past=Some (pkt,true) ->
 Store.acc 312%num issue=PCPortQueue.PCPortQueue.index f ->
 extract 1 0 (Store.acc 83858%num pkt)=[::false;true] /\
 Store.acc 85546%num pkt=CSRPortPCBlankPath.CSRPortPCBlankPath.value /\
 CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.direct issue.
Theorem aligned choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->
 coded past ->
 low 39 (Store.acc 76116%num x)=zeros 39.
Proof.
 move=> Init Log Live Fire Mode.
 have [p [s1 [i2 [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [i1 [wv [Old [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [older [i0 [xv [Pre [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Old.
 subst u w x. have Ready:=proj1 (CSRPortPCObserved.CSRPortPCObserved.entry xv wv uv Fire).
 have [issue [f [pkt [Issued [Push Index]]]]]:=CSRPortPCResident.CSRPortPCResident.actual _ _ _ _ Init _ _ _ Old Ready.
 have [ph [st [te [ss [Snap Same]]]]]:=RFCSRInstruction.logged_snap _ _ _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Pre.
 subst pkt.
 have [Bits [Kind Gate]]:=Mode issue f _ Issued Push Index.
 have K:=CSRPortPCBlankPath.CSRPortPCBlankPath.port Snap Bits Kind.
 have D:=path_value Snap _ _ _ _ (RFCSRInputs.rimm true).
 unfold CSRPortDecoderPaths.CSRPortDecoderPaths.entry in D.
 change (Store.acc (inputA Immediate) (C.current_values st)=C.fit (Fuint 64) (Store.acc 85368%num (C.current_values st))) in D.
 have Direct:=proj2 (CSRPortPCOffsetHistory.CSRPortPCOffsetHistory.actual _ _ _ _ _ _ _ _ _ _ Old Issued Push Index).
 have E:decoded Immediate true (C.current_values st)=zeros 64.
 { change (C.fit (Fuint 64) (Store.acc (inputA Immediate) (C.current_values st))=zeros 64).
   by rewrite D K. }
 by rewrite (Direct Gate) E.
Qed.
Print Assumptions aligned.
End CSRPortPCBlankLink.
