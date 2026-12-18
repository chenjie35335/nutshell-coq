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
Module RFJointTokenStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointTokenLaw.
Definition coherent s:=
 exists t m:bool, Store.acc 3566%num s=[::t] /\ Store.acc 3542%num s=[::m] /\
 linked t m (Store.acc 80458%num s).
Lemma low t m x y state:linked t m state ->
 linked (x && y && t) (x && m) (if x then state else zeros 2).
Proof.
 move=> L. by destruct x,y;unfold linked in *;cbn;intros;try discriminate;auto.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem advance choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 coherent (lane_store view) ->
 coherent (C.next_registers (view_state view)).
Proof.
 move=> Init Exec [token [mark [T [M Prior]]]].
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
 have Curr:Store.acc 80458%num (lane_store view)=[::a;b].
 { eapply LSUResponsePredecessor.LSUResponsePredecessor.frontier_value;first exact Front.
   unfold K.frontier;cbn [List.In];tauto. }
 have [r [out [p [Exit [Token Mark]]]]]:=RFJointTokenEquation.step view _ _ _ _ _ T M Valid Ready Enabled.
 have Fin:finish=((out && ~~mark) || p) by injection (Logic.eq_trans (Logic.eq_sym Done) Exit).
 have Z:reqvalid=true -> [::a;b]=[::false;false].
 { move=> Req. rewrite Req in Valid.
   have [_ [_ [_ S0]]]:=LSURequestCapture.LSURequestCapture.source choices init start xs phase previous sample states view Init Exec Valid.
   exact (Logic.eq_trans (Logic.eq_sym Curr) S0). }
 rewrite Curr in Prior.
 have L:=law token mark r out p enable valid reqready ready reqvalid pf partial a b Prior Z.
 eexists; eexists. split;first exact Token. split;first exact Mark.
 rewrite Step Fin. exact (low _ _ _ _ _ L).
Qed.
Print Assumptions advance.
End RFJointTokenStep.
