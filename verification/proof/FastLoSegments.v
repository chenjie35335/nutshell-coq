From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoEvaluation.

(* Pausing does not reorder statements, select new choices, or alter failures. *)
Record segment_state := SegmentState {
  seg_todo : seq firrtl.LoCircuit.LoCircuit.stmt;
  seg_known : seq VarOrder.T;
  seg_cache : VS.t;
  seg_store : Store.t;
  seg_types : TE.env;
  seg_children : firrtl.LoCircuit.LoCircuit.circuit_state
}.
Definition segment_finish choices phase path modules memories reads child fuel q :=
 fast_settle choices phase path modules memories reads child fuel
  (seg_todo q) (seg_known q) (seg_cache q) (seg_store q) (seg_types q) (seg_children q).
Definition segment_step choices phase path modules memories reads child q : option segment_state :=
 match seg_todo q with
 | [::] => Some q
 | _ => match fast_choose_action (seg_todo q) (seg_cache q) with
   | None => None
   | Some (chosen,rest) =>
     match firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child chosen
       (seg_store q) (seg_types q) (seg_children q) with
     | None => None
     | Some (store,types,produced,children) => Some
       (SegmentState rest (produced ++ seg_known q)
         (extend_known_cache produced (seg_cache q)) store types children)
     end end end.
Fixpoint segment_advance choices phase path modules memories reads child count q :=
 match count with
 | 0 => Some q
 | S count => match segment_step choices phase path modules memories reads child q with
   | Some next => segment_advance choices phase path modules memories reads child count next
   | None => None end end.

Lemma segment_finish_step choices phase path modules memories reads child fuel q :
 segment_finish choices phase path modules memories reads child fuel.+1 q =
 match segment_step choices phase path modules memories reads child q with
 | Some next => segment_finish choices phase path modules memories reads child fuel next
 | None => None end.
Proof.
 destruct q as [todo known cache store types children].
 destruct todo as [|head tail]; first (destruct fuel; reflexivity).
 cbn [segment_finish segment_step seg_todo seg_known seg_cache seg_store seg_types seg_children fast_settle].
 case: (fast_choose_action (head::tail) cache) => [[chosen rest]|]; last reflexivity.
 case: (firrtl.LoFormalCircuit.LoFormalCircuit.settle_action _ _ _ _ _ _ _ _ _ _ _) => [[[[s t]ks]cs]|]; reflexivity.
Qed.

Theorem segment_finish_advance choices phase path modules memories reads child count :
 forall fuel q,
 segment_finish choices phase path modules memories reads child (count + fuel) q =
 match segment_advance choices phase path modules memories reads child count q with
 | Some next => segment_finish choices phase path modules memories reads child fuel next
 | None => None end.
Proof.
 elim: count => [|count IH] fuel q; first reflexivity.
 rewrite addSn segment_finish_step.
 cbn [segment_advance].
 case: (segment_step _ _ _ _ _ _ _ q) => [next|]; last reflexivity.
 exact (IH fuel next).
Qed.

Lemma segment_step_cache choices phase path modules memories reads child q next :
 known_cache_agrees (seg_known q) (seg_cache q) ->
 segment_step choices phase path modules memories reads child q = Some next ->
 known_cache_agrees (seg_known next) (seg_cache next).
Proof.
 destruct q as [todo known cache store types children].
 intros Agree Step. destruct todo as [|head tail].
 - inversion Step; subst. exact Agree.
 - cbn [segment_step seg_todo seg_known seg_cache seg_store seg_types seg_children] in Step.
   destruct (fast_choose_action (head::tail) cache) as [[chosen rest]|]; try discriminate.
   destruct (firrtl.LoFormalCircuit.LoFormalCircuit.settle_action _ _ _ _ _ _ _ _ _ _ _) as [[[[s t]ks]cs]|]; try discriminate.
   inversion Step; subst. exact (extend_known_cache_correct ks known cache Agree).
Qed.

Theorem segment_advance_cache choices phase path modules memories reads child count :
 forall q next, known_cache_agrees (seg_known q) (seg_cache q) ->
 segment_advance choices phase path modules memories reads child count q = Some next ->
 known_cache_agrees (seg_known next) (seg_cache next).
Proof.
 elim: count => [|count IH] q next Agree Run.
 - inversion Run; subst. exact Agree.
 - cbn [segment_advance] in Run.
   case Step: (segment_step _ _ _ _ _ _ _ q) => [middle|] in Run; last discriminate.
   exact (IH middle next (segment_step_cache _ _ _ _ _ _ _ q middle Agree Step) Run).
Qed.

Theorem segment_success_transports choices phase path modules memories reads child count fuel q next result :
 known_cache_agrees (seg_known q) (seg_cache q) ->
 segment_advance choices phase path modules memories reads child count q = Some next ->
 segment_finish choices phase path modules memories reads child fuel next = Some result ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child (count+fuel)
   (seg_todo q) (seg_known q) (seg_store q) (seg_types q) (seg_children q) = Some result.
Proof.
 intros Agree Advanced Finished.
 rewrite -(fast_settle_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agree).
 change (segment_finish choices phase path modules memories reads child (count+fuel) q = Some result).
 rewrite segment_finish_advance Advanced. exact Finished.
Qed.
Print Assumptions segment_finish_advance.
Print Assumptions segment_success_transports.

(* Code is an external argument, never copied into a normalized checkpoint. *)
Definition segment_code := VarOrder.T -> firrtl.LoCircuit.LoCircuit.stmt.
Record indexed_segment := IndexedSegment {
  idx_todo : seq VarOrder.T;
  idx_known : seq VarOrder.T;
  idx_cache : VS.t;
  idx_store : Store.t;
  idx_types : TE.env;
  idx_children : firrtl.LoCircuit.LoCircuit.circuit_state
}.
Definition decode_segment (code : segment_code) q :=
 SegmentState (map code (idx_todo q)) (idx_known q) (idx_cache q)
  (idx_store q) (idx_types q) (idx_children q).
Fixpoint indexed_choose (code : segment_code) ids cache :=
 match ids with
 | [::] => None
 | id::rest => if fast_action_ready (code id) cache then Some(id,rest)
   else match indexed_choose code rest cache with
    | Some(chosen,remaining) => Some(chosen,id::remaining)
    | None => None end end.
Lemma indexed_choose_decode code ids cache :
 fast_choose_action (map code ids) cache =
 match indexed_choose code ids cache with
 | Some(id,rest) => Some(code id,map code rest) | None => None end.
Proof.
 elim: ids => [|id rest IH]; first reflexivity.
 cbn [map fast_choose_action indexed_choose].
 case: (fast_action_ready (code id) cache); first reflexivity.
 rewrite IH. case: (indexed_choose code rest cache) => [[chosen remaining]|]; reflexivity.
Qed.
Definition indexed_step choices phase path modules memories reads child code q : option indexed_segment :=
 match idx_todo q with
 | [::] => Some q
 | _ => match indexed_choose code (idx_todo q) (idx_cache q) with
   | None => None
   | Some (chosen,rest) =>
     match firrtl.LoFormalCircuit.LoFormalCircuit.settle_action choices phase path modules memories reads child (code chosen)
       (idx_store q) (idx_types q) (idx_children q) with
     | None => None
     | Some(store,types,produced,children) => Some
       (IndexedSegment rest (produced ++ idx_known q)
        (extend_known_cache produced (idx_cache q)) store types children)
     end end end.
Fixpoint indexed_advance choices phase path modules memories reads child code count q :=
 match count with
 | 0 => Some q
 | S count => match indexed_step choices phase path modules memories reads child code q with
   | Some next => indexed_advance choices phase path modules memories reads child code count next
   | None => None end end.

Local Opaque fast_choose_action indexed_choose.
Lemma indexed_step_decode choices phase path modules memories reads child code q :
 segment_step choices phase path modules memories reads child (decode_segment code q) =
 match indexed_step choices phase path modules memories reads child code q with
 | Some next => Some(decode_segment code next) | None => None end.
Proof.
 destruct q as [ids known cache store types children].
 destruct ids as [|id rest]; first reflexivity.
 cbn [map decode_segment segment_step indexed_step seg_todo seg_known seg_cache seg_store seg_types seg_children idx_todo idx_known idx_cache idx_store idx_types idx_children].
 have Choose := indexed_choose_decode code (id::rest) cache.
 cbn [map] in Choose. rewrite Choose.
 case: (indexed_choose code (id::rest) cache) => [[chosen remaining]|]; last reflexivity.
 case: (firrtl.LoFormalCircuit.LoFormalCircuit.settle_action _ _ _ _ _ _ _ _ _ _ _) => [[[[s t]ks]cs]|]; reflexivity.
Qed.
Theorem indexed_advance_decode choices phase path modules memories reads child code count :
 forall q,
 segment_advance choices phase path modules memories reads child count (decode_segment code q) =
 match indexed_advance choices phase path modules memories reads child code count q with
 | Some next => Some(decode_segment code next) | None => None end.
Proof.
 elim: count => [|count IH] q; first reflexivity.
 cbn [segment_advance indexed_advance]. rewrite indexed_step_decode.
 case: (indexed_step _ _ _ _ _ _ _ _ q) => [next|]; last reflexivity.
 exact (IH next).
Qed.

Theorem indexed_success_transports choices phase path modules memories reads child code count fuel q next result :
 known_cache_agrees (idx_known q) (idx_cache q) ->
 indexed_advance choices phase path modules memories reads child code count q = Some next ->
 segment_finish choices phase path modules memories reads child fuel (decode_segment code next) = Some result ->
 firrtl.LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child (count+fuel)
  (map code (idx_todo q)) (idx_known q) (idx_store q) (idx_types q) (idx_children q) = Some result.
Proof.
 intros Agree Advanced Finished.
 apply (segment_success_transports _ _ _ _ _ _ _ count fuel
   (decode_segment code q) (decode_segment code next) result Agree).
 - rewrite indexed_advance_decode Advanced. reflexivity.
 - exact Finished.
Qed.
Print Assumptions indexed_advance_decode.
Print Assumptions indexed_success_transports.
Local Transparent fast_choose_action indexed_choose.
Example indexed_first_ready_regression :
 indexed_choose
  (fun id => if id == 0%num then @Sfcnct VarOrder.T 9%num (@Eref VarOrder.T 3%num)
    else @Sinvalid VarOrder.T 5%num)
  [::0%num; 1%num] VS.empty = Some(1%num,[::0%num]).
Proof. vm_compute. reflexivity. Qed.

Definition register_statement (statement : firrtl.LoCircuit.LoCircuit.stmt) : bool :=
 match statement with Sreg _ => true | _ => false end.
Definition declaration_statement (statement : firrtl.LoCircuit.LoCircuit.stmt) : bool :=
 match statement with Snode _ _ | Sfcnct _ _ => false | _ => true end.
Lemma initialize_regs_filter choices phase path ss : forall initial types store registers,
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path ss initial types store registers =
 firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path (filter register_statement ss) initial types store registers.
Proof.
 elim: ss => [|statement rest IH] initial types store registers; first reflexivity.
 destruct statement; cbn [filter register_statement firrtl.LoFormalCircuit.LoFormalCircuit.initialize_regs]; try apply IH.
 repeat match goal with |- context[match ?v with _ => _ end] => destruct v eqn:? end;
 try reflexivity; apply IH.
Qed.
Lemma register_ids_filter ss :
 firrtl.LoCircuit.LoCircuit.reg_ids (filter register_statement ss) = firrtl.LoCircuit.LoCircuit.reg_ids ss.
Proof.
 elim: ss => [|statement rest IH]; first reflexivity.
 unfold firrtl.LoCircuit.LoCircuit.reg_ids in IH |- *.
 destruct statement; simpl; rewrite ?IH; reflexivity.
Qed.
Lemma type_env_filter ports ss :
 firrtl.LoCircuit.LoCircuit.type_env ports ss = firrtl.LoCircuit.LoCircuit.type_env ports (filter declaration_statement ss).
Proof.
 unfold firrtl.LoCircuit.LoCircuit.type_env.
 generalize (firrtl.LoFormalCircuit.LoFormalCircuit.L.upd_typenv_fports ports (TE.empty _)).
 elim: ss => [|statement rest IH] types; first reflexivity.
 destruct statement; cbn [filter declaration_statement List.fold_left]; apply IH.
Qed.
Print Assumptions initialize_regs_filter.
Print Assumptions type_env_filter.
