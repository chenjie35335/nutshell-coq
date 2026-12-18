From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutFixed Require Import RFPortObservation.
Module CSRPortLog.
Import ActualFlatEdgeView CheckerRows.CheckerRows RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Definition advance choices (a:option (nat * C.circuit_state * seq Store.t)) sample :=
 match a with
 | None => None
 | Some (index,previous,prior) =>
   match R.eval_module choices (F.Cycle index) 1 [::lo_module_0] 0%num [::] previous sample false with
   | None => None
   | Some states => match C.state_at [::] states with
     | None => None
     | Some st => Some (index.+1,states,C.current_values st :: prior)
     end
   end
 end.
Definition replay choices initial xs :=
 foldl (advance choices) (Some (0,initial,[::])) xs.
Lemma replayed choices initial xs states stores :
 logged choices initial xs states stores ->
 replay choices initial xs = Some (size xs,states,stores).
Proof.
 move=> Trace. unfold replay.
 induction Trace as [|prefix previous past sample states st Old IH Eval Root]; first reflexivity.
 by rewrite foldl_rcons IH /advance Eval Root size_rcons.
Qed.
Theorem unique choices initial xs s t a b :
 logged choices initial xs s a ->
 logged choices initial xs t b -> a = b.
Proof.
 move=> X Y. have H:=replayed _ _ _ _ _ X. rewrite (replayed _ _ _ _ _ Y) in H.
 injection H;intros;congruence.
Qed.
Print Assumptions unique.
End CSRPortLog.
