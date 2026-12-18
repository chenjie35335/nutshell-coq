From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import PCPortQueue.
From NutUpdated Require Import CSRPortQueueBanks CSRPortQueueRead CSRPortQueuePushTypes.
From NutUpdated Require Import CSRPortQueuePush.
From NutUpdated Require Import CSRPortQueueStep CSRPortQueueCursor.
Module CSRPortQueueOrigin.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueueBanks.CSRPortQueueBanks.
Import CSRPortQueuePush.CSRPortQueuePush.
Import CSRPortQueueStep.CSRPortQueueStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma initialized f choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg (Instruction,f)) (C.current_values st) = zeros 64 /\
 Store.acc (reg (Instruction,f)) (C.next_registers st) = zeros 64.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed (Instruction,f)).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared (Instruction,f)) Q Frame Init).
Qed.
Definition execute choices start xs :=
 R.execute_samples choices 0 [::lo_module_0] (0%num) xs start.
Definition pushed choices start xs f port packet :=
 exists prefix sample suffix before after (v:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs = prefix ++ sample :: suffix /\ execute choices start prefix = Some before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] (0%num) [::] before sample false = Some after /\
 is_zero (Store.acc 2%num (lane_store v)) = true /\
 select_source f (lane_store v) (view_types v) = Some port /\ packet = lane_store v.
Lemma extend choices start xs f p packet a :
 pushed choices start xs f p packet -> pushed choices start (rcons xs a) f p packet.
Proof.
 move=> [prefix [sample [suffix [before [after [v [E H]]]]]]].
 exists prefix,sample,(rcons suffix a),before,after,v. split; last exact H.
 by rewrite E rcons_cat.
Qed.
Lemma origin choices init start xs f :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 execute choices start xs = Some prev ->
 retained (Instruction,f) (lane_store u) <> zeros 64 ->
 exists p packet, pushed choices start xs f p packet /\
   forall z, retained (z,f) (lane_store u) = decoded z p packet.
Proof.
 move=> Init. elim/last_ind: xs => [|xs x IH] phase prev sample states u Trace Nonzero.
 - have [st [Root [_ Z]]] := initialized f _ _ _ Init.
   change (Some start = Some prev) in Trace. have Same := Some_inj Trace. subst prev.
   exfalso. apply Nonzero. rewrite /retained /fitted (carry u _ _ Root) Z. reflexivity.
 - unfold execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] (0%num) xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] before x false) => [next|] in Trace; last discriminate.
   change (Some next = Some prev) in Trace. have Same := Some_inj Trace. subst next.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   case Rst:(is_zero (Store.acc 2%num (lane_store v))); last exact (False_rect _ (Nonzero (cleared v u f Rst))).
   have Saved := step v u f Rst.
   case Fire:(select_source f (lane_store v) (view_types v)) => [p|] in Saved.
   + exists p,(lane_store v). split; last exact Saved.
     exists xs,x,[::],before,prev,v. split; first by rewrite cats1.
     exact (conj Pre (conj Ev (conj Rst (conj Fire Logic.eq_refl)))).
   + have Prior : retained (Instruction,f) (lane_store v) <> zeros 64 by rewrite -(Saved Instruction).
     have [p [packet [Found Eq]]] := IH _ _ _ _ v Pre Prior.
     exists p,packet. split; first exact (extend _ _ _ _ _ _ _ Found).
     move=> z. exact (Logic.eq_trans (Saved z) (Eq z)).
Qed.
Theorem provenance choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 execute choices start xs = Some prev ->
 Store.acc 8978%num (lane_store u) <> zeros 64 ->
 exists f p packet, Store.acc 312%num (lane_store u) = index f /\
   pushed choices start xs f p packet /\
   forall z, Store.acc (output z) (lane_store u) = decoded z p packet.
Proof.
 move=> Init phase prev sample states u Trace Nonzero.
 have [f Pos] := CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ xs Init _ _ _ _ u Trace.
 have Fields z : Store.acc (output z) (lane_store u) = retained (z,f) (lane_store u) :=
   joint (PCPortRegisters.PCPortRegisters.snap u) f Pos z.
 have NZ : retained (Instruction,f) (lane_store u) <> zeros 64 by rewrite -(Fields Instruction).
 have [p [packet [Found Saved]]] := origin _ _ _ xs f Init _ _ _ _ u Trace NZ.
 exists f,p,packet. split; first exact Pos. split; first exact Found.
 move=> z. exact (Logic.eq_trans (Fields z) (Saved z)).
Qed.
Print Assumptions provenance.
End CSRPortQueueOrigin.
