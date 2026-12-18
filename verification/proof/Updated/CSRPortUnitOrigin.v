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
From NutUpdated Require Import CSRPortIssueRegisters CSRPortIssueCapture.
Module CSRPortUnitIssue.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module G := CSRPortIssueRegisters.CSRPortIssueRegisters.
Module Lock := CSRPortIssueCapture.CSRPortIssueCapture.
Module A := LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma initial choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (G.reg G.Unit) (C.current_values st) = zeros 3 /\
 Store.acc (G.reg G.Unit) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ G.checked (G.listed G.Unit).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (G.declared G.Unit) Q Frame Init).
Qed.
Definition execute choices start xs :=
 R.execute_samples choices 0 [::lo_module_0] (0%num) xs start.
Definition captured choices start xs issue :=
 exists prefix sample suffix before after (v:edge_view choices (F.Cycle (size prefix)) before sample after),
 xs = prefix ++ sample :: suffix /\ execute choices start prefix = Some before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] (0%num) [::] before sample false = Some after /\
 is_zero (Store.acc 8924%num (lane_store v)) = false /\ issue = lane_store v.
Lemma extend choices start xs issue a :
 captured choices start xs issue -> captured choices start (rcons xs a) issue.
Proof.
 move=> [prefix [sample [suffix [before [after [v [E H]]]]]]].
 exists prefix,sample,(rcons suffix a),before,after,v. split; last exact H.
 by rewrite E rcons_cat.
Qed.
Theorem origin choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 execute choices start xs = Some prev ->
 Lock.held G.Unit (lane_store u) <> zeros 3 ->
 exists issue, captured choices start xs issue /\
   forall b, Lock.held b (lane_store u) = Lock.fresh b issue.
Proof.
 move=> Init. elim/last_ind: xs => [|xs x IH] phase prev sample states u Trace Nonzero.
 - have [st [Root [_ Z]]] := initial _ _ _ Init.
   change (Some start = Some prev) in Trace. have Same := Some_inj Trace. subst prev.
   have P := N.all_list_member _ _ _ _ Lock.paths (G.listed G.Unit).
   have Eq := path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ P.
   have Carry := G.carry u G.Unit st Root.
   exfalso. apply Nonzero. unfold Lock.held,lane_store. unfold lane_store in Carry. by rewrite Eq Carry Z.
 - unfold execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] (0%num) xs start) => [before|] in Trace; last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] (0%num) [::] before x false) => [next|] in Trace; last discriminate.
   change (Some next = Some prev) in Trace. have Same := Some_inj Trace. subst next.
   have [v _] := successful_edge_view _ _ _ _ _ Ev.
   have [Hold Fire] := Lock.locked v u.
   case En:(is_zero (Store.acc 8924%num (lane_store v))).
   + have Prior : Lock.held G.Unit (lane_store v) <> zeros 3 by rewrite -(Hold En G.Unit).
     have [source [Found Saved]] := IH _ _ _ _ v Pre Prior.
     exists source. split; first exact (extend _ _ _ _ _ Found).
     move=> b. exact (Logic.eq_trans (Hold En b) (Saved b)).
   + exists (lane_store v). split; last exact (Fire En).
     exists xs,x,[::],before,prev,v. split; first by rewrite cats1.
     exact (conj Pre (conj Ev (conj En Logic.eq_refl))).
Qed.
Print Assumptions origin.
End CSRPortUnitIssue.
From NutUpdated Require Import PCPortQueue.
From NutUpdated Require Import CSRPortQueueBanks CSRPortQueueRead CSRPortQueuePushTypes.
From NutUpdated Require Import CSRPortQueuePush.
From NutUpdated Require Import CSRPortQueueStep CSRPortQueueCursor.
Module CSRPortUnitOrigin.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueueBanks.CSRPortQueueBanks.
Import CSRPortQueuePush.CSRPortQueuePush.
Import CSRPortQueueStep.CSRPortQueueStep.
Definition constant f := match f with A=>1699%num|B=>1644%num|D=>1589%num|E=>1534%num end.
Definition positions f := match f with A=>[::101748;101968]|B=>[::101803;102023]|D=>[::101858;102078]|E=>[::101913;102133] end.
Definition statements f := [:: @Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 3) (zeros 3));
 @Snode VarOrder.T (initial (FunctionalUnit,f)) (ref (constant f))].
Lemma locations f : CheckerWiring.select (positions f) = statements f.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma member f st : List.In st (statements f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds f) M).
Qed.
Lemma reset {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 Store.acc (initial (FunctionalUnit,f)) (C.current_values state) = zeros 3.
Proof.
 have [T U] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 3) (zeros 3))) ltac:(by left))) Logic.eq_refl.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (initial (FunctionalUnit,f)) (@Eref VarOrder.T (constant f))) ltac:(right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite V T U value_literal. reflexivity.
Qed.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma cleared f : is_zero (Store.acc 2%num x) = false -> retained (FunctionalUnit,f) y = zeros 3.
Proof.
 move=> Rst. rewrite /retained /fitted (transition v u) Rst /lane_store (reset (PCPortRegisters.PCPortRegisters.snap v)).
 reflexivity.
Qed.
End Edges.
Lemma initialized f choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (reg (FunctionalUnit,f)) (C.current_values st) = zeros 3 /\
 Store.acc (reg (FunctionalUnit,f)) (C.next_registers st) = zeros 3.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed (FunctionalUnit,f)).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared (FunctionalUnit,f)) Q Frame Init).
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
 retained (FunctionalUnit,f) (lane_store u) <> zeros 3 ->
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
   + have Prior : retained (FunctionalUnit,f) (lane_store v) <> zeros 3 by rewrite -(Saved FunctionalUnit).
     have [p [packet [Found Eq]]] := IH _ _ _ _ v Pre Prior.
     exists p,packet. split; first exact (extend _ _ _ _ _ _ _ Found).
     move=> z. exact (Logic.eq_trans (Saved z) (Eq z)).
Qed.
Theorem provenance choices init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 forall phase prev sample states (u:edge_view choices phase prev sample states),
 execute choices start xs = Some prev ->
 Store.acc 8937%num (lane_store u) <> zeros 3 ->
 exists f p packet, Store.acc 312%num (lane_store u) = index f /\
   pushed choices start xs f p packet /\
   forall z, Store.acc (output z) (lane_store u) = decoded z p packet.
Proof.
 move=> Init phase prev sample states u Trace Nonzero.
 have [f Pos] := CSRPortQueueCursor.CSRPortQueueCursor.cursor _ _ _ xs Init _ _ _ _ u Trace.
 have Fields z : Store.acc (output z) (lane_store u) = retained (z,f) (lane_store u) :=
   joint (PCPortRegisters.PCPortRegisters.snap u) f Pos z.
 have NZ : retained (FunctionalUnit,f) (lane_store u) <> zeros 3 by rewrite -(Fields FunctionalUnit).
 have [p [packet [Found Saved]]] := origin _ _ _ xs f Init _ _ _ _ u Trace NZ.
 exists f,p,packet. split; first exact Pos. split; first exact Found.
 move=> z. exact (Logic.eq_trans (Fields z) (Saved z)).
Qed.
Print Assumptions provenance.
End CSRPortUnitOrigin.
