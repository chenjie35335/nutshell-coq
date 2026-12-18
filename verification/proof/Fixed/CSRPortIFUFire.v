From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUOffsets CSRPortIFURequests
 CSRPortIFUCursor CSRPortPCFetchFrontier CSRPortIFUPull CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUAlignment CSRPortIFUGoCases CSRPortIFUAddress
 CSRPortPCIBFResult CSRPortPCIBFForecast CSRPortPCIBFOffset.
Module CSRPortIFUFire.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake CSRPortIFUOffsets.CSRPortIFUOffsets
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortPCIBFResult.CSRPortPCIBFResult
 ActualFlatEdgeView ActualRegisterLane.
Definition fragments m x:=match m with
 | Idle | Extra => more x=true ->deq x=true ->
     region (Store.acc 81779%num x)=region (Store.acc 81781%num x)
 | Wait => put (CSRPortPCIBFForecast.CSRPortPCIBFForecast.inc (Store.acc 86756%num x) 4)
    =slice [::false;true;false] (Store.acc 81781%num x)
 | Jump => Store.acc 86754%num x=Store.acc 81779%num x
 end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma here_finish m x:here m=true ->routing m x ->finish x=true ->deq x=true.
Proof.
 move=> H R Done. have [Fire End]:=andP Done.
 rewrite R Fire /CSRPortIFUPull.CSRPortIFUPull.gate.
 unfold CSRPortIFUPull.CSRPortIFUPull.flag. by destruct m;try discriminate;rewrite End.
Qed.
Lemma finished m x y past:here m=true -> jumping x=false -> special x=false ->
 finish x=true -> more x=false -> routing m x ->
 successor m x=Store.acc 81779%num x ->
 forecast x=pc (put (successor m x)) ->
 cold x=false ->clear x=false ->state (evolve m x) y (x::past).
Proof.
 move=> H J S0 Fin More Route Next Emit Warm Clean.
 have Fire:=proj1 (andP Fin). unfold fire in Fire.
 have Pop:=here_finish _ _ H Route Fin. unfold deq in Pop.
 have Mode:evolve m x=Idle by destruct m;try discriminate;rewrite /evolve /ordinary J S0 More Fin.
 rewrite Mode /state /queued. cbn [end_pc CSRPortIFURequests.CSRPortIFURequests.address].
 by rewrite Warm Clean Fire Pop Emit Next.
Qed.
Lemma extra m x y past:here m=true -> jumping x=false ->special x=false ->
 more x=true ->transfer m x y ->fragments m x ->
 put (successor m x)=slice (CSRPortPCIBFOffset.CSRPortPCIBFOffset.advance x) (Store.acc 81781%num x) ->
 forecast x=pc (put (successor m x)) ->
 cold x=false ->clear x=false ->queued past=Store.acc 81781%num x ->
 state (evolve m x) y (x::past).
Proof.
 move=> H J S0 More [_ [Offset _]] Region Next Emit Warm Clean Head.
 have Fire:=proj1 (andP More). unfold fire in Fire.
 have Mode:evolve m x=Extra by destruct m;try discriminate;rewrite /evolve /ordinary J S0 More.
 have Save:tag m x=CSRPortPCIBFOffset.CSRPortPCIBFOffset.advance x by destruct m;try discriminate;rewrite /tag More.
 have Keep:deq x=true ->region (Store.acc 81779%num x)=region (Store.acc 81781%num x)
   by destruct m;try discriminate;exact (Region More).
 rewrite Mode /state Offset Save.
 have Width q p:put (slice (C.fit (Fuint 3) q) p)=slice q p
   by exact (Logic.eq_trans (trim (C.fit (Fuint 3) q) p) (same q p)).
 rewrite Width /queued. cbn [end_pc CSRPortIFURequests.CSRPortIFURequests.address].
 unfold queued in Head. rewrite Warm Clean Fire Emit Next Head.
 unfold deq in Keep. case E:(CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.deq x);last reflexivity.
 by rewrite /slice (Keep E).
Qed.
Lemma stalled m x y past:here m=false ->fire x=true ->transfer m x y ->routing m x ->fragments m x ->
 forecast x=pc (put (successor m x)) ->
 cold x=false ->clear x=false ->queued past=Store.acc 81781%num x ->
 state (evolve m x) y (x::past).
Proof.
 move=> H Active [_ [Offset _]] Route Frag Emit Warm Clean Head.
 have Take:=Active. unfold fire in Take.
 unfold routing,deq in Route. rewrite Active /CSRPortIFUPull.CSRPortIFUPull.cross /CSRPortIFUPull.CSRPortIFUPull.normal H in Route.
 unfold queued in Head.
 destruct m;try discriminate.
 - rewrite /evolve Active /state Offset /tag Active /queued.
   cbn [end_pc CSRPortIFURequests.CSRPortIFURequests.address].
   rewrite Warm Clean Take Emit /successor Route /CSRPortIFUPull.CSRPortIFUPull.gate Head.
   unfold fragments in Frag. rewrite Frag.
   exact (f_equal pc (Logic.eq_sym (trim [::false;true;false] (Store.acc 81781%num x)))).
 - rewrite /evolve Active /state /queued. cbn [end_pc CSRPortIFURequests.CSRPortIFURequests.address].
   unfold fragments in Frag.
   by rewrite Warm Clean Take Emit /successor Route /CSRPortIFUPull.CSRPortIFUPull.gate Frag.
Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation s:=(lane_store v).
Theorem step m y past:
 Store.acc 86762%num s=code m ->cold s=false ->clear s=false ->fire s=true ->
 transfer m s y ->routing m s ->fragments m s ->
 queued past=Store.acc 81781%num s ->size (Store.acc 81781%num s)= 39 ->
 state (evolve m s) y (s::past).
Proof.
 move=> Mode Warm Clean Active Carry Route Frag Head Size.
 have Snap:=ActualEdgeSnapshot.snap v.
 have Out:=proj2 (CSRPortPCIBFResult.CSRPortPCIBFResult.pair Snap m Mode Clean).
 have Emit:forecast s=pc (put (successor m s)).
 { unfold lane_store,forecast,put. unfold put in Out. by rewrite Out fitted_twice. }
 case Here:(here m);last exact (stalled m _ _ _ Here Active Carry Route Frag Emit Warm Clean Head).
 have No:jumping s || special s=false.
 { case X:(jumping s || special s);last reflexivity.
   by rewrite (exclusive Snap m Mode Here Clean X) in Active. }
 have Z:=negbT No. rewrite negb_or in Z. have [J S0]:=andP Z.
 have [Done|Next]:=CSRPortIFUGoCases.CSRPortIFUGoCases.ordinary v m Mode Here Clean Active.
 - exact (finished m _ _ _ Here (negbTE J) (negbTE S0) (proj1 Done) (proj2 Done) Route
   (CSRPortIFUAddress.CSRPortIFUAddress.finish_next v m Mode Here (proj1 Done)) Emit Warm Clean).
 exact (extra m _ _ _ Here (negbTE J) (negbTE S0) (proj2 Next) Carry Frag
   (CSRPortIFUAddress.CSRPortIFUAddress.more_next v m Mode Here Size (proj1 Next) (proj2 Next)) Emit Warm Clean Head).
Qed.
End Edge.
Print Assumptions step.
End CSRPortIFUFire.
