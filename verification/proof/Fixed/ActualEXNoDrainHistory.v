From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutFixed Require Import EventPortRegisters MemorySource MemoryObservation X0Logic CSRZero CSRPortTrapPulse.
From NutFixed Require Import ActualEXNoDrain ActualEventInitial.
Module ActualEXNoDrainHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem observed choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->is_zero(Store.acc 8409%num(lane_store view))=false ->
 (~~is_zero(Store.acc 9943%num(lane_store view)) && ~~is_zero(Store.acc 9942%num(lane_store view)))=false.
Proof.
 move=> Init. case:xs /lastP=>[|prefix last] Trace Entry.
 - change(Some start=Some previous)in Trace. injection Trace as Same. subst previous.
   have Zero:=ActualEventInitial.ActualEventInitial.first choices init start phase sample states view Init.
   rewrite Zero. case:(is_zero(Store.acc 9943%num(lane_store view)));reflexivity.
 - have[before[Earlier Eval]]:=ProtocolRun.split_last choices start prefix last previous Trace.
   have[v _]:=successful_edge_view _ _ _ _ _ Eval.
   clear Trace. move: Eval v. case:prefix /lastP Earlier=>[|q prior] Earlier Eval v.
   + change(Some start=Some before)in Earlier. injection Earlier as Same. subst before.
     have Zero:=ActualEventInitial.ActualEventInitial.second choices init start _ _ _ _ _ _ v view Init.
     rewrite Zero. case:(is_zero(Store.acc 9943%num(lane_store view)));reflexivity.
   + have[old[Older EvalOld]]:=ProtocolRun.split_last choices start q prior before Earlier.
     have[w _]:=successful_edge_view _ _ _ _ _ EvalOld.
     exact(ActualEXNoDrain.ActualEXNoDrain.current w v view Entry).
Qed.
Print Assumptions observed.
End ActualEXNoDrainHistory.
