From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import FastKeyCertificates.

(* Additional evaluators, never a replacement definition of the selected
   semantics.  All optimizations below retain the exact chosen statement,
   remainder order, stored values, phase, path, and failure behavior. *)






Lemma fast_set_mem_add key added seen :
  VS.mem key (VS.add added seen) = (key == added) || VS.mem key seen.
Proof.
  case Equal: (key == added).
  - exact (VS.Lemmas.mem_add_eq Equal).
  - have Different : ~ VS.E.eq key added.
    { intro Same. change ((key == added) = true) in Same.
      rewrite Equal in Same. discriminate Same. }
    rewrite (VS.Lemmas.mem_add_neq Different).
    reflexivity.
Qed.

Lemma fast_key_set_mem key keys : VS.mem key (key_set keys) = (key \in keys).
Proof.
  elim: keys => [|head rest IH].
  - exact (VS.Lemmas.mem_empty key).
  - change (VS.mem key (VS.add head (key_set rest)) = (key \in head::rest)).
    rewrite fast_set_mem_add in_cons IH. reflexivity.
Qed.

Definition known_cache_agrees (known : seq VarOrder.T) (cache : VS.t) : Prop :=
  forall key, VS.mem key cache = (key \in known).

Lemma build_known_cache_correct known : known_cache_agrees known (key_set known).
Proof. intros key. exact (fast_key_set_mem key known). Qed.

Fixpoint extend_known_cache (new : seq VarOrder.T) (cache : VS.t) : VS.t :=
  match new with [::] => cache | head::rest => VS.add head (extend_known_cache rest cache) end.

Lemma extend_known_cache_correct new known cache :
  known_cache_agrees known cache ->
  known_cache_agrees (new ++ known) (extend_known_cache new cache).
Proof.
  intros Agree. elim: new => [|head rest IH] key; first exact (Agree key).
  change (VS.mem key (VS.add head (extend_known_cache rest cache)) =
    (key \in head :: (rest ++ known))).
  rewrite fast_set_mem_add in_cons IH. reflexivity.
Qed.

Definition fast_all_known keys cache := all (fun key => VS.mem key cache) keys.
Definition fast_ready e cache := fast_all_known (firrtl.LoCircuit.LoCircuit.refs e) cache.
Definition fast_read_ready (memory : fmem VarOrder.T) cache :=
  if read_latency memory == 0 then
    all (fun port => fast_all_known [::@addr VarOrder.T port; en port; clk port] cache)
      (reader memory)
  else true.
Definition fast_action_ready (statement : firrtl.LoCircuit.LoCircuit.stmt) cache :=
  match statement with
  | Snode _ e | Sfcnct _ e => fast_ready e cache
  | Sinvalid _ => true
  | Smem memory => fast_read_ready memory cache
  | Sinst instance => fast_all_known
      (map firrtl.LoCircuit.LoCircuit.port_id (filter firrtl.LoCircuit.LoCircuit.is_input (iports instance))) cache
  | _ => false end.

Lemma fast_all_known_correct keys known cache :
  known_cache_agrees known cache -> fast_all_known keys cache = firrtl.LoCircuit.LoCircuit.all_known keys known.
Proof.
  intros Agree. unfold fast_all_known, firrtl.LoCircuit.LoCircuit.all_known.
  elim: keys => [|head rest IH] //=. rewrite Agree IH. reflexivity.
Qed.

Lemma fast_ready_correct e known cache :
  known_cache_agrees known cache -> fast_ready e cache = firrtl.LoCircuit.LoCircuit.ready e known.
Proof. intros Agree. exact (fast_all_known_correct (firrtl.LoCircuit.LoCircuit.refs e) known cache Agree). Qed.

Lemma fast_read_ready_correct memory known cache :
  known_cache_agrees known cache -> fast_read_ready memory cache = firrtl.LoCircuit.LoCircuit.read_ready memory known.
Proof.
  intros Agree. unfold fast_read_ready, firrtl.LoCircuit.LoCircuit.read_ready.
  case: (read_latency memory == 0); last reflexivity.
  elim: (reader memory) => [|port rest IH] //=.
  rewrite /fast_all_known /firrtl.LoCircuit.LoCircuit.all_known /= !Agree IH. reflexivity.
Qed.

Lemma fast_action_ready_correct statement known cache :
  known_cache_agrees known cache ->
  fast_action_ready statement cache = firrtl.LoCircuit.LoCircuit.action_ready statement known.
Proof.
  intros Agree. destruct statement; try reflexivity;
    first [apply fast_ready_correct | apply fast_all_known_correct | apply fast_read_ready_correct];
    exact Agree.
Qed.

Fixpoint fast_choose_action (todo : seq firrtl.LoCircuit.LoCircuit.stmt) cache : option (firrtl.LoCircuit.LoCircuit.stmt * seq firrtl.LoCircuit.LoCircuit.stmt) :=
  match todo with
  | [::] => None
  | statement::rest => if fast_action_ready statement cache then Some (statement,rest)
      else match fast_choose_action rest cache with
        | Some (chosen,remaining) => Some (chosen,statement::remaining)
        | None => None end end.

Theorem fast_choose_action_correct todo known cache :
  known_cache_agrees known cache ->
  fast_choose_action todo cache = firrtl.LoCircuit.LoCircuit.choose_action todo known.
Proof.
  intros Agree. elim: todo => [|head rest IH] //=.
  rewrite (fast_action_ready_correct head known cache Agree) IH. reflexivity.
Qed.

Definition fast_pending (ss : seq firrtl.LoCircuit.LoCircuit.stmt) :=
  let registers := key_set (firrtl.LoCircuit.LoCircuit.reg_ids ss) in
  filter (fun statement => match statement with
    | Sskip | Swire _ _ | Sreg _ => false
    | Sfcnct sink _ | Sinvalid sink => ~~ VS.mem sink registers
    | _ => true end) ss.

Theorem fast_pending_correct ss : fast_pending ss = firrtl.LoCircuit.LoCircuit.pending ss.
Proof.
  unfold fast_pending, firrtl.LoCircuit.LoCircuit.pending. apply eq_filter. intros statement.
  destruct statement; try reflexivity; rewrite fast_key_set_mem; reflexivity.
Qed.

Lemma fast_mem_to_list_in (key : VarOrder.T) keys : key \in keys -> List.In key keys.
Proof.
  elim: keys => [|head rest IH] /=; first discriminate.
  rewrite in_cons. move/orP => [/eqP Equal|Member].
  - left. symmetry. exact Equal.
  - right. exact (IH Member).
Qed.

Lemma fast_NoDup_implies_uniq (keys : seq VarOrder.T) : List.NoDup keys -> uniq keys = true.
Proof.
  induction keys as [|head rest IH]; [reflexivity|].
  intros Unique. inversion Unique as [|key remaining Absent Tail]; subst.
  simpl. apply/andP. split; [|exact (IH Tail)].
  apply/negP. intros Member. exact (Absent (fast_mem_to_list_in head rest Member)).
Qed.

Lemma fresh_keys_complete keys : forall seen,
  List.NoDup keys ->
  (forall key, List.In key keys -> VS.mem key seen = false) ->
  fresh_keys keys seen = true.
Proof.
  induction keys as [|head rest IH]; [reflexivity|].
  intros seen Unique Outside. inversion Unique as [|key remaining Absent Tail]; subst.
  have HeadOutside := Outside head (or_introl Logic.eq_refl).
  cbn [fresh_keys]. rewrite HeadOutside /=. apply IH; [exact Tail|].
  intros key Member. rewrite fast_set_mem_add.
  have Different : (key == head) = false.
  { case Equal: (key == head); [|reflexivity].
    have Same : key = head := eqP Equal. subst key. contradiction. }
  rewrite Different (Outside key (or_intror Member)). reflexivity.
Qed.

Definition fast_uniq keys := fresh_keys keys VS.empty.

Theorem fast_uniq_correct keys : fast_uniq keys = uniq keys.
Proof.
  case Fast: (fast_uniq keys).
  - have Unique := proj1 (fresh_keys_sound keys VS.empty Fast).
    symmetry. exact (fast_NoDup_implies_uniq keys Unique).
  - case Unique: (uniq keys); last reflexivity.
    have ND := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.uniq_implies_NoDup keys Unique.
    have Fresh : fresh_keys keys VS.empty = true.
    { apply fresh_keys_complete; [exact ND|]. intros key _. exact (VS.Lemmas.mem_empty key). }
    unfold fast_uniq in Fast. rewrite Fresh in Fast. discriminate Fast.
Qed.

Fixpoint fast_settle choices phase path modules memories reads child
  (fuel : nat) (todo : seq firrtl.LoCircuit.LoCircuit.stmt) (known : seq VarOrder.T) (cache : VS.t)
  store types children : option firrtl.LoFormalCircuit.LoFormalCircuit.settlement_result :=
  match todo with
  | [::] => Some (store,types,known,children)
  | _ => match fuel with
    | 0 => None
    | S remaining => match fast_choose_action todo cache with
      | Some (chosen,rest) =>
        match firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child
          chosen store types children with
        | Some (next_store,next_types,produced,next_children) =>
          fast_settle choices phase path modules memories reads child remaining rest
            (produced ++ known) (extend_known_cache produced cache)
            next_store next_types next_children
        | None => None end
      | None => None end end end.

Theorem fast_settle_correct choices phase path modules memories reads child fuel :
  forall todo known cache store types children,
  known_cache_agrees known cache ->
  fast_settle choices phase path modules memories reads child fuel todo known cache store types children =
  firrtl.LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel todo known store types children.
Proof.
  elim: fuel => [|fuel IH] todo known cache store types children Agree;
    case: todo => [|head tail]; try reflexivity.
  cbn [fast_settle firrtl.LoFormalCircuit.LoFormalCircuit.settle].
  rewrite (fast_choose_action_correct (head::tail) known cache Agree).
  case Pick: (firrtl.LoCircuit.LoCircuit.choose_action (head::tail) known) => [[chosen rest]|] //.
  case Step: (firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child chosen store types children)
    => [[[[next_store next_types] produced] next_children]|] //.
  apply IH. exact (extend_known_cache_correct produced known cache Agree).
Qed.

Print Assumptions fast_uniq_correct.
Print Assumptions fast_pending_correct.
Print Assumptions fast_choose_action_correct.
Print Assumptions fast_settle_correct.

Import firrtl.LoCircuit.LoCircuit firrtl.LoFormalCircuit.LoFormalCircuit.
Definition fast_eval_module (choices : F.invalid_choices) phase (fuel : nat) (ms : seq modul) (mi : VarOrder.T)
  (p : path) (previous : circuit_state) (inputs : sample) (resetting : bool)
  : option circuit_state :=
  match fuel with
  | 0 => None
  | S fuel' => match find_module mi ms with
    | Some (FInmod _ ps ss) =>
      if all (fun p => explicit (port_type p)) ps && all supported ss &&
         fast_uniq (map port_id ps ++ flatten (map declared ss)) &&
         fast_uniq (flatten (map drivers ss)) && valid_sample ps inputs then
      let previous_module := if resetting then None else state_at p previous in
      let input_te := L.upd_typenv_fports (filter is_input ps) (TE.empty _) in
      let te := type_env ps ss in
      match initialize_regs choices phase p ss previous_module input_te (input_store inputs) Store.empty with
      | None => None
      | Some (s0, rs0) =>
        let mm := match previous_module with Some prev => next_memories prev | None => initial_memories ss end in
        let rd := match previous_module with Some prev => next_reads prev | None => Store.empty end in
        let work := fast_pending ss in
        match fast_settle choices phase p ms mm rd
          (fun child child_path child_inputs =>
            eval_module choices phase fuel' ms child child_path previous child_inputs resetting)
          (size work) work (map fst inputs ++ reg_ids ss) (key_set (map fst inputs ++ reg_ids ss)) s0 te [::] with
        | Some (s,tenv,ks,children) =>
          if all_known (map port_id (filter (fun q => ~~ is_input q) ps)) ks then
          if resetting then Some ((p, ModuleState s mm rs0 mm rd)::children) else
          match register_drives choices phase p ss (reg_ids ss) ks s tenv rs0,
                edge_memories ss ks s mm rd with
          | Some raw_regs, Some (mm',rd') => match reset_and_fit choices phase p ss ks s tenv raw_regs with
              | Some regs => Some ((p,ModuleState s mm regs mm' rd')::children)
              | None => None end
          | _, _ => None end else None
        | None => None end
      end else None
    | _ => None end
  end.


Theorem fast_eval_module_correct choices phase fuel ms mi p previous inputs resetting :
  fast_eval_module choices phase fuel ms mi p previous inputs resetting =
  firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel ms mi p previous inputs resetting.
Proof.
  case: fuel => [|fuel]; first reflexivity.
  cbn [fast_eval_module firrtl.LoFormalCircuit.LoFormalCircuit.eval_module].
  case: (find_module mi ms) => [m|]; last reflexivity.
  destruct m; try reflexivity.
  rewrite !fast_uniq_correct fast_pending_correct.
  case: (_ && _ && _ && _ && _) ; last reflexivity.
  case: (initialize_regs _ _ _ _ _ _ _ _) => [[s0 rs0]|]; last reflexivity.
  rewrite (fast_settle_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (build_known_cache_correct _)).
  reflexivity.
Qed.
Print Assumptions fast_eval_module_correct.

Fixpoint fast_execute_samples (choices : F.invalid_choices) index ms top inputs state
  : option circuit_state :=
  match inputs with
  | [::] => Some state
  | sample::tl => match fast_eval_module choices (F.Cycle index) (size ms) ms top
      [::] state sample false with
    | Some next => fast_execute_samples choices (S index) ms top tl next
    | None => None end end.

Theorem fast_execute_samples_correct choices inputs : forall index ms top state,
 fast_execute_samples choices index ms top inputs state =
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index ms top inputs state.
Proof.
 elim: inputs => [|sample tail IH] index ms top state; first reflexivity.
 cbn [fast_execute_samples firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples].
 rewrite fast_eval_module_correct.
 case: (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module _ _ _ _ _ _ _ _ _) => [next|]; last reflexivity.
 exact (IH _ _ _ _).
Qed.

Definition fast_run_circuit (choices : F.invalid_choices) (c : circuit)
  (input_sequences : seq (VarOrder.T * seq bits)) : option execution :=
  let '(Fcircuit top ms) := c in
  match find_module top ms with
  | Some (FInmod _ ps _) =>
    let ins := filter is_input ps in
    let n := input_count input_sequences in
    if fast_uniq (map module_id ms) && fast_uniq (map fst input_sequences) &&
       (size input_sequences == size ins) &&
       all (fun p => match lookup (port_id p) input_sequences with
         Some xs => size xs == n | None => false end) ins then
    let samples := map (fun k => map (fun vx => (vx.1, nth [::] vx.2 k)) input_sequences) (iota 0 n) in
    if all (valid_sample ps) samples then
    let reset_inputs := head (zero_sample ps) samples in
    match fast_eval_module choices F.Initial (size ms) ms top [::] [::] reset_inputs true with
    | Some initial => match fast_execute_samples choices 0 ms top samples initial with
      | Some final => Some (Execution final n) | None => None end
    | None => None end else None else None
  | _ => None end.


Theorem fast_run_circuit_correct choices c inputs :
 fast_run_circuit choices c inputs = firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices c inputs.
Proof.
 destruct c as [top ms]. unfold fast_run_circuit, firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit.
 case: (find_module top ms) => [m|]; last reflexivity.
 destruct m; try reflexivity.
 rewrite !fast_uniq_correct.
 case: (_ && _ && _ && _); last reflexivity.
 case: (all _ _); last reflexivity.
 rewrite fast_eval_module_correct.
 case: (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module _ _ _ _ _ _ _ _ _) => [initial|]; last reflexivity.
 rewrite fast_execute_samples_correct. reflexivity.
Qed.

Corollary fast_success_is_original_success choices c inputs result :
 fast_run_circuit choices c inputs = Some result ->
 firrtl.LoFormalCircuit.LoFormalCircuit.run_circuit choices c inputs = Some result.
Proof. rewrite fast_run_circuit_correct. exact (fun H => H). Qed.

Example fast_duplicate_rejected : fast_uniq [:: 7%num; 2%num; 7%num] = false.
Proof. vm_compute. reflexivity. Qed.
Example fast_distinct_accepted : fast_uniq [:: 7%num; 2%num; 9%num] = true.
Proof. vm_compute. reflexivity. Qed.
Example fast_choice_preserves_skipped_prefix :
 fast_choose_action [:: @Sfcnct VarOrder.T 9%num (@Eref VarOrder.T 3%num); @Sinvalid VarOrder.T 5%num]
  (key_set [::]) = Some (@Sinvalid VarOrder.T 5%num, [::@Sfcnct VarOrder.T 9%num (@Eref VarOrder.T 3%num)]).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions fast_run_circuit_correct.
Print Assumptions fast_success_is_original_success.
