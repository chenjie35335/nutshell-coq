From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import LoLegalPrefixState ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup PrefixInvariant
 CheckerSnapshot CheckerRows CheckerWiring PCPortRegisters PCPortReference.
Module PCPortCursor.
Import ActualFlatEdgeView ActualRegisterLane ProtocolRun LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition positions := [::91716;91717;91718].
Definition nodes := select positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Definition input (b:bool) := [::(9943%num,(Fuint 1,[::b]))].
Lemma disabled b : VT.check_typed_value_target 10429%num (Fuint 1) [::false] (V.run_value_flow (input b) nodes).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma enable_wire : check_wire S.table S.base 9943%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma master : chain S.table S.base regs 1 10444%num 2%num [::92073;92389;93048;94129;102334].
Proof. vm_compute. reflexivity. Qed.
Lemma enable : chain S.table S.base regs 1 9943%num 8990%num [::92390;93049].
Proof. vm_compute. reflexivity. Qed.
Lemma sync : chain S.table S.base regs 1 10430%num 10429%num [::92083].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Lemma no_sync {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 Store.acc 10430%num (C.current_values state)=[::false].
Proof.
 have Len : size (Store.acc 9943%num (C.current_values state))= 1.
 { by rewrite (path_value snap _ _ _ _ enable) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 case W:(Store.acc 9943%num (C.current_values state))=>[|b [|c tl]] in Len;try discriminate.
 have X : TE.vtyp 10429%num te=Fuint 1 /\ Store.acc 10429%num (C.current_values state)=[::false].
 { apply (VT.checked_typed_value_target_sound (input b) nodes 10429%num (Fuint 1) [::false]
   choices phase [::] te (C.current_values state)).
   - constructor;first exact (conj (wire snap _ _ enable_wire) W). constructor.
   - apply List.Forall_forall. move=> st Y. have Tag:=N.all_list_member _ _ _ _ tags Y.
     have Z:=member st Y. destruct st; try discriminate Tag. exact (S.nodes snap _ _ Z).
   - exact (disabled b). }
 by rewrite (path_value snap _ _ _ _ sync) (proj2 X).
Qed.
Lemma reset {choices phase previous sample states} (view:edge_view choices phase previous sample states) b :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 C.lookup 2%num sample = Some [::b] -> Store.acc 10444%num (lane_store view)=[::b].
Proof.
 move=> Eval Lookup.
 have Valid := successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   previous sample false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup sample Unique 2%num [::b] Lookup) in Top.
 unfold lane_store in Top. by rewrite /lane_store (path_value (PCPortRegisters.PCPortRegisters.snap view) _ _ _ _ master) Top;destruct b.
Qed.
(* Specialize the prefix induction to the actual reset samples, so the
   environment supplies neither a reset bit nor a PC-register value. *)
Module A:=LoRunPrefixSamples.LoRunPrefixSamples.
Module B:=LoLegalPrefixState.LoLegalPrefixState.
Theorem run choices inputs result
 (scope : F.formal_phase -> C.circuit_state -> Prop)
 (invariant : nat -> C.circuit_state -> Prop)
 (Init : forall sample states,
   R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
   invariant 0 states)
 (Step : forall k previous sample states,
   k < R.input_count inputs ->
   invariant k previous ->
   C.lookup 2%num sample = Some [::k==0] ->
   R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
   scope (F.Cycle k) states -> invariant k.+1 states) :
 generated_lo_run choices inputs = Some result ->
 P.assumptions_along generated_lo_circuit choices inputs scope ->
 invariant (R.input_count inputs) (C.final_state result).
Proof.
 move=> Run Along.
 have [initial [Start Execute]] := A.successful_run_exact_samples _ _ _ _ _ _ _
   nutcore_top_lookup (ResetExecution.generated_run_original choices inputs result Run).
 have Count : size (A.samples inputs) = R.input_count inputs.
 { unfold A.samples. by rewrite size_map size_iota. }
 have Prefix : forall n states, n <= R.input_count inputs ->
   R.execute_samples choices 0 [::lo_module_0] (0%num) (take n (A.samples inputs)) initial =
     Some states -> invariant n states.
 { elim=> [|k IH] states Bound Trace.
   - rewrite take0 in Trace. cbn [R.execute_samples] in Trace.
     move: Trace=> [= <-]. exact (Init _ _ Start).
   - have Legal := B.assumptions_at_actual_prefix _ _ _ _ _ _ _ _ _ _
       nutcore_top_lookup Along Start (ltn0Sn k) Bound Trace.
     rewrite (PrefixInvariant.PrefixInvariant.phase_at inputs k Bound) in Legal.
     have Lt : k < size (A.samples inputs) by rewrite Count.
     have Le := ltnW Lt.
     rewrite (PrefixInvariant.PrefixInvariant.take_last _ [::] _ _ Lt) R.execute_samples_append add0n size_take in Trace.
     case Lk: (k < size (A.samples inputs)) in Trace; last by rewrite Lk in Lt.
     case Prev: (R.execute_samples choices 0 [::lo_module_0] (0%num) (take k (A.samples inputs)) initial)
       => [previous|] in Trace; last discriminate.
     cbn [R.execute_samples] in Trace.
     case Eval: (R.eval_module choices (F.Cycle k) 1 [::lo_module_0] (0%num) [::] previous
       (nth [::] (A.samples inputs) k) false) => [next|] in Trace; last discriminate.
     have Eq := Some_inj Trace. subst next.
     have Lookup := ResetExecution.actual_reset_samples choices inputs result Run k Bound.
     have Same : nth [::] (A.samples inputs) k = A.sample_at inputs k.
     { unfold A.samples. rewrite (nth_map 0); last by rewrite size_iota. by rewrite nth_iota // add0n. }
     rewrite Same in Eval.
     exact (Step k previous _ states Bound (IH previous (ltnW Bound) Prev) Lookup Eval Legal). }
 apply (Prefix _ _ (leqnn _)). rewrite -Count take_size. exact Execute.
Qed.
Definition follows (pc:nat->bits) k s :=
 pc k.+1 = match k with 0 => PCPortReference.PCPortReference.boot | _.+1 => PCPortReference.PCPortReference.retire (pc k) s end.
Lemma transition {choices k previous sample states} (v:edge_view choices (F.Cycle k) previous sample states)
 pc : C.lookup 2%num sample = Some [::k==0] ->
 R.eval_module choices (F.Cycle k) 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 follows pc k (lane_store v) ->
 (0<k -> Store.acc 11601%num (lane_store v)=pc k) ->
 Store.acc 11601%num (C.next_registers (view_state v))=pc k.+1.
Proof.
 move=> Lookup Eval Track Prior.
 have Start:=reset v _ Eval Lookup.
 rewrite (PCPortReference.PCPortReference.next v) /PCPortReference.PCPortReference.step Start. unfold follows in Track. rewrite Track.
 destruct k; first reflexivity.
 rewrite (Prior (ltn0Sn _)) /lane_store (no_sync (PCPortRegisters.PCPortRegisters.snap v)). reflexivity.
Qed.
End PCPortCursor.
