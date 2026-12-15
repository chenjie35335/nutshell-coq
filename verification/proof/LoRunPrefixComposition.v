From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr LoFormalVerification LoFormalNodeEquations.
From NutProof Require RunComposition LoRunPrefixSamples.
Module LoRunPrefixComposition.
Lemma prefix_keys j inputs : map fst(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=map fst inputs.
Proof. unfold LoFormalVerification.LoFormalVerification.prefix_inputs. rewrite -map_comp. reflexivity. Qed.
Lemma prefix_lookup j key inputs : LoCircuit.LoCircuit.lookup key(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=
 option_map(take j)(LoCircuit.LoCircuit.lookup key inputs).
Proof.
 induction inputs as[|[head values]tail IH];first reflexivity.
 change ((if key == head then Some(take j values) else LoCircuit.LoCircuit.lookup key(LoFormalVerification.LoFormalVerification.prefix_inputs j tail)) = option_map(take j)(if key == head then Some values else LoCircuit.LoCircuit.lookup key tail)).
 case Same:(key == head);first reflexivity. exact IH.
Qed.
Lemma all_from_members (A:Type)(test:A->bool) xs : (forall x,List.In x xs ->test x=true) ->all test xs=true.
Proof. induction xs as[|head tail IH];intros Checked;first reflexivity. apply/andP. split.
 - apply Checked. by left.
 - apply IH. intros x Member. apply Checked. by right.
Qed.
Theorem prefix_shape ports modules inputs j :
 RunComposition.RunComposition.input_shape ports modules inputs=true ->
 j <= LoFormalCircuit.LoFormalCircuit.input_count inputs ->
 RunComposition.RunComposition.input_shape ports modules(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=true.
Proof.
 intros Shape Bound. unfold RunComposition.RunComposition.input_shape in Shape|-*.
 move/andP:Shape=>[/andP[/andP[Modules Unique]Size]Ports].
 have PrefixSize:size(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)=size inputs.
 { unfold LoFormalVerification.LoFormalVerification.prefix_inputs. exact(size_map _ _). }
 apply/andP. split.
 - apply/andP. split.
   + apply/andP. split;first exact Modules. by rewrite prefix_keys.
   + by rewrite PrefixSize.
 - apply all_from_members. intros p Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Ports Member.
 rewrite prefix_lookup.
 case Found:(LoCircuit.LoCircuit.lookup(LoCircuit.LoCircuit.port_id p)inputs)=>[values|]in Check;last discriminate.
 rewrite Found /=. move/eqP:Check=>Count.
 rewrite size_take Count LoRunPrefixSamples.LoRunPrefixSamples.prefix_count(minn_idPl Bound).
 change ((minn j(LoFormalCircuit.LoFormalCircuit.input_count inputs)==j)=true).
 by rewrite(minn_idPl Bound)eqxx.
Qed.
Lemma all_take_true (A:Type)(test:A->bool) xs : all test xs=true ->forall n,all test(take n xs)=true.
Proof.
 induction xs as[|head tail IH];intros Good[|n];try reflexivity.
 move/andP:Good=>[Head Tail]. cbn[take all]. rewrite Head(IH Tail n). reflexivity.
Qed.
Local Opaque LoFormalCircuit.LoFormalCircuit.eval_module LoFormalCircuit.LoFormalCircuit.execute_samples.
Theorem assumptions_from_actual_prefixes choices top modules ports statements inputs holds initial :
 LoCircuit.LoCircuit.find_module top modules=Some(@FInmod VarOrder.T top ports statements) ->
 RunComposition.RunComposition.input_shape ports modules inputs=true ->
 all(LoCircuit.LoCircuit.valid_sample ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=true ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial(size modules)modules top[::][::]
 (head(LoCircuit.LoCircuit.zero_sample ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 (forall j,0 < j ->j <= LoFormalCircuit.LoFormalCircuit.input_count inputs ->exists states,
  LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top(take j(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))initial=Some states /\
  holds(LoFormalCircuit.LoFormalCircuit.observation_phase(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs))states) ->
 LoFormalVerification.LoFormalVerification.assumptions_along(@Fcircuit VarOrder.T top modules)choices inputs holds.
Proof.
 intros Top Shape Valid Initialize Prefixes j Positive Bound.
 have[states[Execute Holds]]:=Prefixes j Positive Bound.
 have ShapePrefix:=prefix_shape ports modules inputs j Shape Bound.
 have ValidPrefix:all(LoCircuit.LoCircuit.valid_sample ports)(RunComposition.RunComposition.samples_of(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs))=true.
 { change(all(LoCircuit.LoCircuit.valid_sample ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs))=true).
   rewrite(LoRunPrefixSamples.LoRunPrefixSamples.prefix_samples j inputs Bound).
   exact(all_take_true _ _ _ Valid j). }
 have InitialPrefix:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial(size modules)modules top[::][::]
 (head(LoCircuit.LoCircuit.zero_sample ports)(RunComposition.RunComposition.samples_of(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)))true=Some initial.
 { change(LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial(size modules)modules top[::][::]
   (head(LoCircuit.LoCircuit.zero_sample ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)))true=Some initial).
   rewrite(LoRunPrefixSamples.LoRunPrefixSamples.prefix_samples j inputs Bound)(LoRunPrefixSamples.LoRunPrefixSamples.positive_head_take _ _ _ _ Positive).
   exact Initialize. }
 have ExecutePrefix:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top(RunComposition.RunComposition.samples_of(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs))initial=Some states.
 { change(LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 modules top(LoRunPrefixSamples.LoRunPrefixSamples.samples(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs))initial=Some states).
   by rewrite(LoRunPrefixSamples.LoRunPrefixSamples.prefix_samples j inputs Bound). }
 have Run:=RunComposition.RunComposition.run_from_samples choices top modules ports statements(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs)initial states Top ShapePrefix ValidPrefix InitialPrefix ExecutePrefix.
 change (match LoFormalCircuit.LoFormalCircuit.run_circuit choices(@Fcircuit VarOrder.T top modules)(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs) with
 | Some result => holds(LoFormalCircuit.LoFormalCircuit.observation_phase(LoFormalVerification.LoFormalVerification.prefix_inputs j inputs))(LoCircuit.LoCircuit.final_state result)
 | None => False end).
 rewrite Run. exact Holds.
Qed.
Print Assumptions assumptions_from_actual_prefixes.
End LoRunPrefixComposition.
