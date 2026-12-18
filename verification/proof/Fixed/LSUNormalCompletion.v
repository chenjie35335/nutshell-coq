From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseTransition LSUResponsePredecessor LSUResponseStateCone LSUResponseOutput.
Module LSUNormalCompletion.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem clears choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 80464%num(lane_store view)=[::false] ->
 Store.acc 80187%num(lane_store view)=[::false] ->
 Store.acc 80186%num(lane_store view)=[::false] ->
 Store.acc 80472%num(lane_store view)=[::true] ->
 Store.acc 80458%num(LoCircuit.LoCircuit.next_registers(view_state view))=zeros 2.
Proof.
 move=> Init Trace PF LMA SMA Live.
 have[finish[enable[valid[reqready[ready[reqvalid[pf[partial[a[b[Front Next]]]]]]]]]]]:=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have State:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80458%num(Fuint 2)[::a;b]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 8 right; by left).
 have Part:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80519%num(Fuint 1)[::partial]Front
 ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 7 right; by left).
 have Normal:=LSUResponseOutput.LSUResponseOutput.normal choices init start xs phase previous sample states view partial Init Trace PF LMA SMA Part Live.
 destruct partial.
 - rewrite Normal in State. injection State as A B. subst a b.
   rewrite Next. case:(is_zero(Store.acc 80175%num(lane_store view)));reflexivity.
 - destruct Normal as[V[R S]]. rewrite S in State. injection State as A B. subst a b.
   have VF:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80161%num(Fuint 1)[::valid]Front
    ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 2 right; by left).
   have RF:=LSUResponsePredecessor.LSUResponsePredecessor.frontier_value _ _ _ 80190%num(Fuint 1)[::ready]Front
    ltac:(unfold LSUResponseStateCone.LSUResponseStateCone.frontier; do 4 right; by left).
   rewrite V in VF. injection VF as VE. subst valid.
   rewrite R in RF. injection RF as RE. subst ready.
   rewrite Next. case:(is_zero(Store.acc 80175%num(lane_store view)));reflexivity.
Qed.
Print Assumptions clears.
End LSUNormalCompletion.
