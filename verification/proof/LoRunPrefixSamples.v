From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
Module LoRunPrefixSamples.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=LoFormalVerification.LoFormalVerification.
Definition sample_at (inputs:seq (VarOrder.T*seq bits)) k := map (fun vx=>(vx.1,nth [::] vx.2 k)) inputs.
Definition samples inputs := map (sample_at inputs) (iota 0 (R.input_count inputs)).
Lemma prefix_count j inputs : R.input_count (P.prefix_inputs j inputs)=minn j (R.input_count inputs).
Proof. destruct inputs as [|[key values] rest]; cbn [P.prefix_inputs R.input_count]; [by rewrite minn0|exact (size_take j values)]. Qed.
Lemma nth_take_bound (A:Type) (fallback:A) j (xs:seq A) k : k < j -> nth fallback (take j xs) k=nth fallback xs k.
Proof.
 revert xs k. induction j as [|j IH]; intros xs k Bound; first discriminate Bound.
 destruct xs as [|x xs]; first by rewrite /= !nth_nil.
 destruct k as [|k]; first reflexivity.
 cbn [take nth]. apply IH. exact Bound.
Qed.
Lemma prefix_sample_at j inputs k : k < j -> sample_at (P.prefix_inputs j inputs) k=sample_at inputs k.
Proof.
 move=> Bound. unfold sample_at,P.prefix_inputs. rewrite -map_comp.
 apply eq_map. move=> [key values] /=. rewrite (nth_take_bound _ _ _ _ _ Bound). reflexivity.
Qed.
Lemma prefix_samples j inputs : j <= R.input_count inputs -> samples (P.prefix_inputs j inputs)=take j (samples inputs).
Proof.
 move=> Bound. unfold samples. rewrite prefix_count (minn_idPl Bound) -map_take take_iota (minn_idPl Bound).
 apply eq_in_map. move=> k Member. apply prefix_sample_at.
 move:Member. rewrite mem_iota add0n. move/andP=>[_ Less]. exact Less.
Qed.
Lemma positive_head_take (A:Type) (fallback:A) j xs : 0 < j -> head fallback (take j xs)=head fallback xs.
Proof. destruct j as [|j]; first discriminate. destruct xs; reflexivity. Qed.
Local Opaque R.eval_module.
Lemma successful_run_exact_samples choices top modules ports statements inputs result :
 C.find_module top modules=Some (@FInmod VarOrder.T top ports statements) ->
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs=Some result ->
 exists initial,
 R.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] (head (C.zero_sample ports) (samples inputs)) true=Some initial /\
 R.execute_samples choices 0 modules top (samples inputs) initial=Some (C.final_state result).
Proof.
 move=> Lookup. unfold R.run_circuit. rewrite Lookup.
 case Header:(uniq (map C.module_id modules) && uniq (map fst inputs) && (size inputs == size (filter C.is_input ports)) && all (fun p=>match C.lookup (C.port_id p) inputs with Some xs=>size xs == R.input_count inputs|None=>false end) (filter C.is_input ports)); last discriminate.
 fold (sample_at inputs). fold (samples inputs).
 case Valid:(all (C.valid_sample ports) (samples inputs)); last discriminate.
 case Initial:(R.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] (head (C.zero_sample ports) (samples inputs)) true)=>[initial|]; last discriminate.
 case Execute:(R.execute_samples choices 0 modules top (samples inputs) initial)=>[final|]; last discriminate.
 move=>[= <-]. exists initial. split; [reflexivity|exact Execute].
Qed.
Theorem successful_prefix_execution choices top modules ports statements inputs result j prefix_result :
 C.find_module top modules=Some (@FInmod VarOrder.T top ports statements) ->
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs=Some result ->
 0 < j -> j <= R.input_count inputs ->
 R.run_circuit choices (@Fcircuit VarOrder.T top modules) (P.prefix_inputs j inputs)=Some prefix_result ->
 exists initial,
 R.execute_samples choices 0 modules top (samples inputs) initial=Some (C.final_state result) /\
 R.execute_samples choices 0 modules top (take j (samples inputs)) initial=Some (C.final_state prefix_result).
Proof.
 move=> Lookup Run Positive Bound PrefixRun.
 have [initial [Initialize Execute]]:=successful_run_exact_samples _ _ _ _ _ _ _ Lookup Run.
 have [prefix_initial [PrefixInitialize PrefixExecute]]:=successful_run_exact_samples _ _ _ _ _ _ _ Lookup PrefixRun.
 rewrite (prefix_samples _ _ Bound) (positive_head_take _ _ _ _ Positive) Initialize in PrefixInitialize.
 have Equal:=Some_inj PrefixInitialize. subst prefix_initial.
 exists initial. split; first exact Execute.
 rewrite (prefix_samples _ _ Bound) in PrefixExecute. exact PrefixExecute.
Qed.
Print Assumptions prefix_samples.
Print Assumptions successful_prefix_execution.
End LoRunPrefixSamples.
