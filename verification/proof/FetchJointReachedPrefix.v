From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FetchRequestQueueJointHistory DUTFrontendPipelineExecution ActualFlatEdgeView ActualRegisterLane.
Module FetchJointReachedPrefix.







Local Opaque LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma split_last choices prefix initial final id:
 size prefix=id.+1 ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some final ->
 exists before sample previous,
 prefix=before++[::sample] /\size before=id /\
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num before initial=Some previous /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle id)1[::lo_module_0]0%num[::]previous sample false=Some final.
Proof.
 induction prefix as[|sample before IH]using List.rev_ind;move=>Length Run.
 - discriminate Length.
 - have Before:size before=id.
   { rewrite seq.size_cat /= addn1 in Length. lia. }
   rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append in Run.
   case Prefix:(LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num before initial)=>[previous|]in Run;last discriminate Run.
   rewrite add0n Before in Run. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run.
   case Evaluate:(LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle id)1[::lo_module_0]0%num[::]previous sample false)=>[after|]in Run;last discriminate Run.
   inversion Run;subst after. exists before,sample,previous. exact(conj Logic.eq_refl(conj Before(conj Prefix Evaluate))).
Qed.
(* Reached is the existing source-event membership in THIS initialized run,
   not equality of cycle numbers from two unrelated existential histories.
   Recover exactly the state BEFORE that source edge, replay the joint fetch
   invariant there, and recover the very same actual store. *)
Theorem reached_joint_before choices reset_sample initial whole id source:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.reached choices initial whole id source ->
 exists before sample future previous states cache relay queue,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle id)previous sample states,
 whole=(before++[::sample])++future /\size before=id /\
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num before initial=Some previous /\
 FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.joint choices id previous cache relay queue /\source=ActualRegisterLane.ActualRegisterLane.lane_store view.
Proof.
 move=>Initialize[prefix[future[states[root[Whole[Length[Run[Root Source]]]]]]]].
 have[before[sample[previous[Split[Before[Prefix Evaluate]]]]]]:=split_last choices prefix initial states id Length Run.
 have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have[cache[relay[queue Joint]]]:=FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.execute_joint choices before 0 initial previous None None FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.cleared
 (FetchRequestQueueJointHistory.FetchRequestQueueJointHistory.initialized choices reset_sample initial Initialize)Prefix.
 rewrite add0n Before in Joint.
 have Equal:root=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual. reflexivity. }
 subst root.
 exists before,sample,future,previous,states,cache,relay,queue,view.
 split;first by rewrite Whole Split. split;first exact Before. split;first exact Prefix.
 split;first exact Joint. exact Source.
Qed.
Print Assumptions split_last.
Print Assumptions reached_joint_before.
End FetchJointReachedPrefix.
