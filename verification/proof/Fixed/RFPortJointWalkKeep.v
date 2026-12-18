From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 LSUResponseTransition LSUResponseStateCone LSUResponsePredecessor LSURequestCapture.
From NutFixed Require Import RFPortJointTokenLaw RFPortJointTokenEquation.
From NutFixed Require Import RFPortJointTokenReady RFPortJointExitBuffer RFPortJointWalkOutput RFPortJointWalkSelect
 RFPortJointTokenHistory RFPortJointPageToken RFPortJointPageAlready RFPortJointWalkWait.
Module RFJointWalkKeep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointTokenLaw.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem keep choices init start xs phase previous sample states next sample' states'
 (view:edge_view choices phase previous sample states) (w:edge_view choices next states sample' states'):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 80175%num (lane_store view))=true ->
 Store.acc 3566%num (lane_store view)=[::true] ->
 Store.acc 3542%num (lane_store view)=[::false] ->
 Store.acc 4936%num (lane_store view)=[::false] ->
 Store.acc 80464%num (lane_store view)=[::false] ->
 Store.acc 4298%num (lane_store view)<>from_nat 3 4 ->
 Store.acc 3566%num (lane_store w)=[::true] /\ Store.acc 3542%num (lane_store w)=[::false].
Proof.
 move=> Init Exec Warm T M Miss PF Other.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Step]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Exec.
 have Valid:Store.acc 80196%num (lane_store view)=[::reqvalid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Ready:Store.acc 80162%num (lane_store view)=[::reqready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Enabled:Store.acc 80157%num (lane_store view)=[::enable].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Done:Store.acc 80154%num (lane_store view)=[::finish].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have [r [out [p [Exit [Token Mark]]]]]:=RFJointTokenEquation.step view _ _ _ _ _ T M Valid Ready Enabled.
 have Snap:=PCPortRegisters.PCPortRegisters.snap view.
 have Off:finish=false.
 { destruct finish;last reflexivity. exfalso. apply Other.
   have Out:=RFJointTokenReady.ready Snap PF Done.
   exact (RFJointWalkSelect.detects4953 Snap
      (RFJointWalkWait.width choices init start xs _ _ _ _ view Init Exec)
      (RFJointWalkOutput.wait Snap Out Miss)). }
 rewrite Off in Done.
 have Fin:=Logic.eq_trans (Logic.eq_sym Done) Exit.
 rewrite (RFJointPageToken.current_carry w _ (view_root view))
         (RFJointPageAlready.current_carry w _ (view_root view)) Token Mark Warm.
 have NoFlush:Store.acc 76%num (lane_store view)=[::false]:=RFJointExitBuffer.low Snap.
 rewrite NoFlush.
 destruct out,p;try discriminate Fin.
 by destruct r,reqvalid,reqready,enable; split; reflexivity.
Qed.
Print Assumptions keep.
End RFJointWalkKeep.
