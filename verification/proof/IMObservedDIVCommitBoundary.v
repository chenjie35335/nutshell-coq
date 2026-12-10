From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMWeakJointRFComponent IMKnownDispatchPolicy ReferenceDIVOverflowCompatibility ReferenceMInstructionFields.
Module IMObservedDIVCommitBoundary.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module M:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module MF:=ReferenceMInstructionFields.ReferenceMInstructionFields.
Module K:=IMKnownDispatchPolicy.IMKnownDispatchPolicy.
Module Pair:=ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.
Module Component:=IMWeakJointRFComponent.IMWeakJointRFComponent.
Module PC:=IMWeakPCFrontier.IMWeakPCFrontier.
Module RF:=RFPhaseCorrespondence.RFPhaseCorrespondence.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Definition store {choices}(point:P.point choices):=A.lane_store(P.actual choices point).
(* This is an actual valid, nonreset DIV observation with a nonzero destination.
   A separate actual-history lemma recovers the qualified hardware WEN/rd;
   those internal signals are conclusions, not extra caller restrictions. *)
Definition commit_event {choices}(point:P.point choices):Prop:=
 is_zero(Store.acc 1297%num(store point))=true /\
 is_zero(Store.acc(MF.guard M.OpDIV)(store point))=false /\
 Store.acc 15936%num(store point)<>zeros 5.
Definition local_boundary {choices}(point:P.point choices):Prop:=
 commit_event point ->Pair.exceptional_pair(Store.acc 20102%num(store point))(Store.acc 22466%num(store point))=false.
Definition observed_boundary choices inputs initial:Prop:=forall point records,
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)point records ->local_boundary point.
Lemma zero_rd:from_nat 5 0=zeros 5.
Proof. vm_compute;reflexivity. Qed.
Lemma local_boundary_iff {choices}(point:P.point choices):
 local_boundary point <->
 (is_zero(Store.acc 1297%num(store point))=true ->K.div_boundary(store point)).
Proof.
 split.
 - move=>Boundary Reset Active. case Zero:(Store.acc 15936%num(store point)==zeros 5).
   + left. rewrite zero_rd. exact(eqP Zero).
   + right. apply Boundary. split;first exact Reset. split;first exact Active.
     move=>Same. rewrite Same eqxx in Zero. discriminate Zero.
 - move=>Boundary[Reset[Active Nonzero]].
   have Cases:=Boundary Reset Active. destruct Cases as[Zero|Outside];last exact Outside.
   rewrite zero_rd in Zero. exfalso. exact(Nonzero Zero).
Qed.
Theorem observed_boundary_iff choices inputs initial:
 observed_boundary choices inputs initial <->Component.div_admissible choices inputs initial.
Proof.
 split.
 - move=>Boundary point records Execution. exact(proj1(local_boundary_iff point)(Boundary point records Execution)).
 - move=>Boundary point records Execution. exact(proj2(local_boundary_iff point)(Boundary point records Execution)).
Qed.
(* Pure local necessity, not a constructed reachable counterexample.  It says
   that full64 equality cannot survive this exact submitted result pair. *)
Theorem bad_pair_disagrees left right:
 Pair.exceptional_pair left right=true ->Pair.isa_calculate left right<>Pair.reference_calculate left right.
Proof.
 move=>Bad. have[Left Right]:=proj1(Pair.pair_test_exact left right)Bad.
 rewrite /Pair.isa_calculate /Pair.reference_calculate Bad Left Right.
 vm_compute. discriminate.
Qed.
Theorem full_compatibility_iff left right:
 Pair.isa_calculate left right=Pair.reference_calculate left right <->Pair.exceptional_pair left right=false.
Proof.
 split.
 - move=>Equal. case Bad:(Pair.exceptional_pair left right);last reflexivity.
   exfalso. exact(bad_pair_disagrees left right Bad Equal).
 - move=>Outside. symmetry. exact(Pair.outside_exact_pair left right Outside).
Qed.
Theorem actual_next_rf choices inputs initial before after records events:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 P.link Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 ledger_history choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)events ->
 PC.weak_joint(P.actual choices before)(P.tokens choices before) ->local_boundary after ->Component.canonical_writes after ->
 is_zero(Store.acc 1297%num(store after))=true ->RF.state_relation(V.view_state(P.actual choices after)).
Proof.
 move=>Init Along Domain Past Link Evaluate Ledger Joint Boundary Canonical Reset.
 exact(Component.actual_next_rf choices inputs initial before after records events Init Along Domain Past Link Evaluate Ledger Joint
  (proj1(local_boundary_iff after)Boundary Reset)Canonical Reset).
Qed.
End IMObservedDIVCommitBoundary.
Print Assumptions IMObservedDIVCommitBoundary.actual_next_rf.
Print Assumptions IMObservedDIVCommitBoundary.full_compatibility_iff.
