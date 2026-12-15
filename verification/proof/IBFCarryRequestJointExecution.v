From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFCarryPCOwnerHistory FetchRequestQueueJointHistory IBFExtraWaitingPCSources IBFCarryPCWaitingEmission ActualFlatEdgeView ActualRegisterLane LoExecuteSamplesInversion.
Module IBFCarryRequestJointExecution.







Definition supported choices initial whole(source:IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.origin):Prop:=forall id store,
 source=Some(id,store)->
 exists prefix future previous inputs states cache relay queue,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle id)previous inputs states,
 whole=(prefix++[::inputs])++future /\size prefix=id /\
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some previous /\
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices id previous cache relay queue /\store=ActualRegisterLane.ActualRegisterLane.lane_store view /\IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite store=true.
Lemma advance_supported choices initial whole k prefix remaining previous inputs states cache relay queue source
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 supported choices initial whole source ->whole=(prefix++[::inputs])++remaining ->size prefix=k ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some previous ->FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices k previous cache relay queue ->
 supported choices initial whole(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)source).
Proof.
 move=>Old Whole Length Run Joint id store At. unfold IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.advance in At.
 case Enabled:(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite(ActualRegisterLane.ActualRegisterLane.lane_store view))in At.
 - inversion At;subst id store.
   exists prefix,remaining,previous,inputs,states,cache,relay,queue,view.
   exact(conj Whole(conj Length(conj Run(conj Joint(conj Logic.eq_refl Enabled))))).
 - exact(Old id store At).
Qed.
Lemma execute_tail choices initial whole remaining:forall prefix k previous final cache relay queue carry,
 whole=prefix++remaining ->size prefix=k ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some previous ->
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices k previous cache relay queue ->IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k previous carry ->supported choices initial whole carry ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k[::lo_module_0]0%num remaining previous=Some final ->
 exists final_cache final_relay final_queue final_carry,
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices(size whole)final final_cache final_relay final_queue /\
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices(size whole)final final_carry /\supported choices initial whole final_carry.
Proof.
 induction remaining as[|sample remaining IH];move=>prefix k previous final cache relay queue carry Whole Length Prefix Joint Carry Support Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final.
   have Count:size whole=k by rewrite Whole cats0 Length.
   exists cache,relay,queue,carry. rewrite Count. exact(conj Joint(conj Carry Support)).
 - have[states[Evaluate Rest]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have[head[enq[reset[_[_[_[_ After]]]]]]]:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.actual_step choices k previous sample states cache relay queue view Joint.
   have NextCarry:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.step choices k previous sample states carry view Carry.
   have NewWhole:whole=(prefix++[::sample])++remaining by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+1 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(prefix++[::sample])initial=Some states.
   { rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append Prefix add0n Length. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have NextSupport:=advance_supported choices initial whole k prefix remaining previous sample states cache relay queue carry view Support NewWhole Length Prefix Joint.
   exact(IH(prefix++[::sample])k.+1 states final _ _ _ _ NewWhole NewLength NewRun After NextCarry NextSupport Rest).
Qed.
(* Cache/ring and carry are replayed TOGETHER from this exact initialization
   and sample sequence. The old carry source retains a witness of the joint
   prefix at its original overwrite edge, including output-invalid captures. *)
Theorem execute_sources choices reset_sample initial samples final:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num samples initial=Some final ->
 exists cache relay queue carry,
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices(size samples)final cache relay queue /\IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices(size samples)final carry /\
 supported choices initial samples carry.
Proof.
 move=>Initialize Run.
 apply(execute_tail choices initial samples samples[::]0 initial final None None FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared None).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact(FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.initialized choices reset_sample initial Initialize).
 - exact(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.initialized choices reset_sample initial Initialize).
 - move=>id store At. discriminate At.
 - exact Run.
Qed.
Theorem waiting_value choices k previous inputs states carry
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.history choices k previous carry ->
 (Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 \/Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3)->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 51299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.value carry.
Proof.
 move=>History[Waiting2|Waiting3]Mask.
 - by rewrite(IBFExtraWaitingPCSources.IBFExtraWaitingPCSources.waiting2_pc view Waiting2 Mask)(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.current_value choices k previous inputs states carry view History)IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.fitted.
 - by rewrite(IBFCarryPCWaitingEmission.IBFCarryPCWaitingEmission.waiting3_first_pc view Waiting3 Mask)(IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.current_value choices k previous inputs states carry view History)IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.fitted.
Qed.
Print Assumptions execute_sources.
Print Assumptions waiting_value.
End IBFCarryRequestJointExecution.
