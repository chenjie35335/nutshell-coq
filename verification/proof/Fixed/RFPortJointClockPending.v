From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 LSUResponseStateCone LSUResponseTransition.
From NutFixed Require Import LSUResponsePredecessor LSUResponseOutput.
Module RFJointClockPending.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := LSUResponseStateCone.LSUResponseStateCone.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem consumed choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->

 Store.acc 80464%num (lane_store view) = [::false] ->
 Store.acc 80187%num (lane_store view) = [::false] ->
 Store.acc 80186%num (lane_store view) = [::false] ->
 Store.acc 80472%num (lane_store view) = [::true] ->
 Store.acc 80458%num (C.next_registers (view_state view)) = zeros 2.
Proof.
 move=> Init Trace PF LMA SMA Live.
 have [finish [enable [valid [reqready [ready [reqvalid [pf [partial [a [b [Front Next]]]]]]]]]]] :=
 LSUResponseTransition.LSUResponseTransition.actual choices init start xs phase previous sample states view Init Trace.
 have Part:Store.acc 80519%num (lane_store view)=[::partial].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have State:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Valid:Store.acc 80161%num (lane_store view)=[::valid].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Ready:Store.acc 80190%num (lane_store view)=[::ready].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have Done:=LSUResponseOutput.LSUResponseOutput.normal choices init start xs phase previous sample states view
   partial Init Trace PF LMA SMA Part Live.
 rewrite Next. case:(is_zero _); last reflexivity.
 destruct partial;cbn in Done.
 - rewrite State in Done. injection Done as A B. subst a b. reflexivity.
 - have [V0 [R0 S0]]:=Done. rewrite Valid in V0. rewrite Ready in R0. rewrite State in S0.
   injection S0 as A B. injection V0 as V1. injection R0 as R1. subst a b valid ready. reflexivity.
Qed.
Print Assumptions consumed.
End RFJointClockPending.
