From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemorySavedCPUSelectorCarry LoExecuteSamplesInversion DUTMemoryReportWidthOwnerExecution.
Module DUTMemorySavedCPUSelectorWidthRun.






Local Opaque lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma execute_tail_width choices samples :
 forall k older inputs states final (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) older inputs states),
 size(Store.acc 7276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1 [::lo_module_0] 0%num samples states=Some final ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] final=Some state /\ size(Store.acc 7276%num(firrtl.LoCircuit.LoCircuit.current_values state))= 2.
Proof.
 induction samples as [|sample samples IH];intros k older inputs states final view Width Run.
 - cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run;subst final.
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). exact(conj(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)Width).
 - have [next [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices k.+1 [::lo_module_0] 0%num sample samples states final Run.
   have [after _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) states sample next Evaluate.
   have NextWidth:=NutProof.DUTMemorySavedCPUSelectorCarry.DUTMemorySavedCPUSelectorCarry.current_width choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1) older inputs states sample next view after DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.SavedSelector.
   exact(IH k.+1 states sample next final after NextWidth Tail).
Qed.
Theorem execute_nonempty_width choices initial_inputs initial k sample samples final :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] final=Some state /\ size(Store.acc 7276%num(firrtl.LoCircuit.LoCircuit.current_values state))= 2.
Proof.
 intros Initialize Run.
 have [first [Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv choices k [::lo_module_0] 0%num sample samples initial final Run.
 have [view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) initial sample first Evaluate.
 have Zero:=DUTMemorySavedCPUSelectorCarry.DUTMemorySavedCPUSelectorCarry.first_edge_idle choices initial_inputs initial (firrtl.LoFormalExpr.LoFormalExpr.Cycle k) sample first view DUTMemorySavedCPUSelectorBindings.DUTMemorySavedCPUSelectorBindings.SavedSelector Initialize.
 have Width:size(Store.acc 7276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Zero.
 exact(execute_tail_width choices samples k initial sample first final view Width Tail).
Qed.
Theorem actual_run_width choices initial_inputs initial k sample samples final phase previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs final) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] 0%num(sample::samples)initial=Some final ->
 size(Store.acc 7276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2.
Proof.
 intros Initialize Run.
 have [state [Root Width]]:=execute_nonempty_width choices initial_inputs initial k sample samples final Initialize Run.
 have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state. exact Width.
Qed.
Theorem reached_width choices initial_inputs initial whole id source:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole id source ->
 size(Store.acc 7276%num source)= 2.
Proof.
 move=> Initialize[prefix[suffix[final[state[Whole[Length[Run[Root Same]]]]]]]].
 destruct prefix as[|sample rest];first discriminate Length.
 have[actual[Actual Width]]:=execute_nonempty_width choices initial_inputs initial 0 sample rest final Initialize Run.
 rewrite Root in Actual. injection Actual as Equal. subst actual.
 rewrite Same. exact Width.
Qed.
Print Assumptions reached_width.
Print Assumptions actual_run_width.
End DUTMemorySavedCPUSelectorWidthRun.
