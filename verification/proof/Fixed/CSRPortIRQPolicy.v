From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortReserved CSRPortIRQMasks CSRPortWindow.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortData.CSRPortData
 CSRPortSilent.CSRPortSilent CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow.
Module CSRPortIRQPolicy.
Inductive address := Satp | Misa | Supervisor | MachineEnable | MachinePending.
Inductive command := Access (kind:address) (op:request).
Definition candidate prior cmd :=
 match cmd with
 | Access kind req =>
   match kind with
   | Supervisor => direct irq_mask irq_keep prior (data req)
   | MachinePending => direct pending_mask pending_keep prior (data req)
   | _ => data req
   end
 end.
Definition reference prior cmd :=
 match cmd with
 | Access kind req =>
   match kind with
   | Satp => data req
   | Misa => merge (zeros 64) prior (data req)
   | Supervisor => merge irq_mask prior (data req)
   | _ => merge machine_mask prior (data req)
   end
 end.
Definition flags a b c d e f :=
 [::false;a;false;b;false;c;false;d;false;e;false;f] ++ zeros 52.
Definition machine x := exists a b c d e f, x = flags a b c d e f.
Definition writable_pending x := exists a b c e, x = flags a b c false e false.
Definition supervisor x := exists a c e, x = flags a false c false e false.
Lemma machine_flags x : machine x -> inter x machine_mask = x.
Proof.
 move=> [a [b [c [d [e [f ->]]]]]]. by case: a; case: b; case: c; case: d; case: e; case: f.
Qed.
Lemma pending_flags x : writable_pending x -> inter x pending_mask = x.
Proof. move=> [a [b [c [e ->]]]]. by case: a; case: b; case: c; case: e. Qed.
Lemma supervisor_flags x : supervisor x -> inter x irq_mask = x.
Proof. move=> [a [c [e ->]]]. by case: a; case: c; case: e. Qed.
Lemma supervisor_is_machine x : supervisor x -> machine x.
Proof. move=> [a [c [e ->]]]. by exists a,false,c,false,e,false. Qed.
Lemma pending_is_machine x : writable_pending x -> machine x.
Proof. move=> [a [b [c [e ->]]]]. by exists a,b,c,false,e,false. Qed.
Lemma no_write old x : merge (zeros 64) (norm old) x = norm old.
Proof.
 change (union (inter (norm old) (ones 64)) (inter x (zeros 64)) = norm old).
 have H := andB1 (norm old). rewrite width in H.
 rewrite /inter H CSRZero.CSRZero.and_zero_aux /norm CSRZero.CSRZero.fit_zero.
 change (union (norm (norm old)) (zeros 64) = norm old). by rewrite right_id twice.
Qed.
Inductive unchanged (old:bits) : request -> Prop :=
 | unchanged_read req : silent old req -> unchanged old req
 | unchanged_rw : unchanged old (Slots (Replace old) Inactive Inactive Inactive Inactive Inactive)
 | unchanged_rwi : unchanged old (Slots Inactive Inactive Inactive (Replace old) Inactive Inactive).
Lemma unchanged_data old req : unchanged (norm old) req -> data req = norm old.
Proof.
 move=> H. destruct H; first by apply silent_data.
 all: unfold data; cbn [evaluate]; by rewrite ?both ?left_id ?right_id ?twice.
Qed.
(* Distinct DUT and reference masks matter for the high machine interrupt
   bits. The cases below restrict the old and input bit layouts separately.
   They impose no equality on either CSR write bus. *)
Definition permitted_source d cmd : Prop :=
 match cmd with
 | Access kind req =>
   match kind with
   | Satp => True
   | Misa => unchanged (norm d) req
   | Supervisor => inter d irq_keep = zeros 64 /\ inter (norm d) (invert irq_mask) = zeros 64
   | MachineEnable => machine (data req) /\ inter (norm d) (invert machine_mask) = zeros 64
   | MachinePending => writable_pending (data req) /\ inter d pending_keep = zeros 64 /\
                         inter (norm d) (invert machine_mask) = zeros 64
   end
 end.
Definition no_change d cmd : Prop :=
 match cmd with Access kind req =>
 unchanged (norm d) req /\
 match kind with
 | Supervisor => inter d irq_keep = zeros 64 /\ supervisor (norm d)
 | MachinePending => inter d pending_keep = zeros 64 /\ writable_pending (norm d)
 | _ => True
 end end.
Lemma permitted d cmd : permitted_source d cmd -> candidate d cmd = reference (norm d) cmd.
Proof.
 case: cmd => [k req]. destruct k; cbn [permitted_source candidate reference].
 - reflexivity.
 - move=> H. by rewrite no_write (unchanged_data _ _ H).
 - move=> [A B]. by rewrite (direct_mask _ _ _ _ A) (reference_mask _ _ _ B).
 - move=> [A B]. by rewrite (reference_mask _ _ _ B) (machine_flags _ A).
 - move=> [A [B C]]. by rewrite (direct_mask _ _ _ _ B) (reference_mask _ _ _ C)
   (pending_flags _ A) (machine_flags _ (pending_is_machine _ A)).
Qed.
Lemma suppressed d cmd : no_change d cmd -> candidate d cmd = norm d.
Proof.
 case: cmd => [k req] [H K]. destruct k; cbn [candidate]; rewrite (unchanged_data _ _ H); try reflexivity.
 - destruct K as [A B]. by rewrite (direct_mask _ _ _ _ A) (supervisor_flags _ B).
 - destruct K as [A B]. by rewrite (direct_mask _ _ _ _ A) (pending_flags _ B).
Qed.
Definition branch (condition:bool) (l r:option command) := if condition then l else r.
Lemma route (result_of:command -> bits) s c condition l r x y :
 condition = active s c -> option_map result_of l = x -> option_map result_of r = y ->
 option_map result_of (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.
Definition previous (q:option Store.t) (f:Store.t -> option command) :=
 match q with None => None | Some s => f s end.
Definition corresponds q v f wr :=
 (previous q f = wr /\
 match q,wr with Some x,Some cmd => permitted_source (Store.acc v x) cmd | _,_ => True end) \/
 exists (prior:Store.t) cmd, q = Some prior /\ f prior = Some cmd /\
    no_change (Store.acc v prior) cmd /\ wr = None.
Section Phase.
Variable facts : Store.t -> Prop.
Definition valid q := match q with None => True | Some s => facts s end.
Lemma effect q v f wr port out old :
 valid q -> corresponds q v f wr ->
 (forall x, facts x -> option_map (candidate (Store.acc v x)) (f x) = issue x port) ->
 option_map (reference old) wr = out ->
 (forall prev, q = Some prev -> reset prev = false -> old = read prev v) ->
 compatible q v port out.
Proof.
 move=> Good [[Same Perm]|[prior [cmd [Eq [Port [Silent NoneSelected]]]]]] Issue <- Anchor.
 - left. subst wr. destruct q as [x|]; last reflexivity.
   change (issue x port = option_map (reference old) (f x)).
   have I := Issue x Good. rewrite -I.
   change (match f x with Some cmd => permitted_source (Store.acc v x) cmd | None => True end) in Perm.
   case: (f x) I Perm => [cmd|] //= EqI P.
   have Warm : reset x = false.
   { case E:(reset x); last reflexivity. by rewrite /issue E in EqI. }
   by rewrite (Anchor x Logic.eq_refl Warm) (permitted _ _ P).
 - subst q wr. right. exists prior. split; first reflexivity.
   split; last reflexivity.
   change (issue prior port = Some (read prior v)).
   rewrite -(Issue prior Good) Port. cbn [option_map].
   by rewrite (suppressed _ _ Silent).
Qed.
End Phase.
Print Assumptions effect.
End CSRPortIRQPolicy.
