From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
Module LoRunPrefixSamples.



Definition sample_at (inputs:seq (VarOrder.T*seq bits)) k := map (fun vx=>(vx.1,nth [::] vx.2 k)) inputs.
Definition samples inputs := map (sample_at inputs) (iota 0 (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs)).
Lemma prefix_count j inputs : firrtl.LoFormalCircuit.LoFormalCircuit.input_count (firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=minn j (firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs).
Proof. destruct inputs as [|[key values] rest]; cbn [firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs firrtl.LoFormalCircuit.LoFormalCircuit.input_count]; [by rewrite minn0|exact (size_take j values)]. Qed.
Lemma nth_take_bound (A:Type) (fallback:A) j (xs:seq A) k : k < j -> nth fallback (take j xs) k=nth fallback xs k.
Proof.
 revert xs k. induction j as [|j IH]; intros xs k Bound; first discriminate Bound.
 destruct xs as [|x xs]; first by rewrite /= !nth_nil.
 destruct k as [|k]; first reflexivity.
 cbn [take nth]. apply IH. exact Bound.
Qed.
Lemma prefix_sample_at j inputs k : k < j -> sample_at (firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs j inputs) k=sample_at inputs k.
Proof.
 move=> Bound. unfold sample_at,firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs. rewrite -map_comp.
 apply eq_map. move=> [key values] /=. rewrite (nth_take_bound _ _ _ _ _ Bound). reflexivity.
Qed.
Lemma prefix_samples j inputs : j <= firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs -> samples (firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=take j (samples inputs).
Proof.
 move=> Bound. unfold samples. rewrite prefix_count (minn_idPl Bound) -map_take take_iota (minn_idPl Bound).
 apply eq_in_map. move=> k Member. apply prefix_sample_at.
 move:Member. rewrite mem_iota add0n. move/andP=>[_ Less]. exact Less.
Qed.
Lemma positive_head_take (A:Type) (fallback:A) j xs : 0 < j -> head fallback (take j xs)=head fallback xs.
Proof. destruct j as [|j]; first discriminate. destruct xs; reflexivity. Qed.
Local Opaque firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma successful_run_exact_samples choices top modules ports statements inputs result :
 firrtl.LoCircuit.LoCircuit.find_module top modules=Some (@FInmod VarOrder.T top ports statements) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs=Some result ->
 exists initial,
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] (head (firrtl.LoCircuit.LoCircuit.zero_sample ports) (samples inputs)) true=Some initial /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (samples inputs) initial=Some (firrtl.LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Lookup. unfold firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit. rewrite Lookup.
 case Header:(uniq (map firrtl.LoCircuit.LoCircuit.module_id modules) && uniq (map fst inputs) && (size inputs == size (filter firrtl.LoCircuit.LoCircuit.is_input ports)) && all (fun p=>match firrtl.LoCircuit.LoCircuit.lookup (firrtl.LoCircuit.LoCircuit.port_id p) inputs with Some xs=>size xs == firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs|None=>false end) (filter firrtl.LoCircuit.LoCircuit.is_input ports)); last discriminate.
 fold (sample_at inputs). fold (samples inputs).
 case Valid:(all (firrtl.LoCircuit.LoCircuit.valid_sample ports) (samples inputs)); last discriminate.
 case Initial:(firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial (size modules) modules top [::] [::] (head (firrtl.LoCircuit.LoCircuit.zero_sample ports) (samples inputs)) true)=>[initial|]; last discriminate.
 case Execute:(firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (samples inputs) initial)=>[final|]; last discriminate.
 move=>[= <-]. exists initial. split; [reflexivity|exact Execute].
Qed.
Theorem successful_prefix_execution choices top modules ports statements inputs result j prefix_result :
 firrtl.LoCircuit.LoCircuit.find_module top modules=Some (@FInmod VarOrder.T top ports statements) ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) inputs=Some result ->
 0 < j -> j <= firrtl.LoFormalCircuit.LoFormalCircuit.input_count inputs ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices (@Fcircuit VarOrder.T top modules) (firrtl.LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=Some prefix_result ->
 exists initial,
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (samples inputs) initial=Some (firrtl.LoCircuit.LoCircuit.final_state result) /\
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top (take j (samples inputs)) initial=Some (firrtl.LoCircuit.LoCircuit.final_state prefix_result).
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
