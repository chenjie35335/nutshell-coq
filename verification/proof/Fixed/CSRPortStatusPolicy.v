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
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import PCRegisterCapture CSRPortReserved CSRPortStatusFields CSRPortStatusSources.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReserved.CSRPortReserved CSRPortStatusFields.CSRPortStatusFields CSRPortStatusSourceCones.
From NutFixed Require Import CSRPortIRQPolicy CSRPortStatusPacked.
Import CSRPortALU.CSRPortALU CSRPortStatusPacked.CSRPortStatusPacked CSRPortWindow.CSRPortWindow.
Module CSRPortStatusPolicy.
(* Reuse the pure bit projections in ScoreboardBusyBitFacts and
   MstatusBitProjection without importing any previous model. *)
Lemma nth_and_bits a b i : i < size a ->
 nth false (andB a b) i = nth false a i && nth false b i.
Proof.
 move=> Bound. rewrite /andB /lift0 /lift.
 rewrite (nth_map (false,false)); last by rewrite size_extzip; exact (leq_trans Bound (leq_maxl _ _)).
 by rewrite nth_extzip.
Qed.
Lemma nth_or_bits a b i : i < size a ->
 nth false (orB a b) i = nth false a i || nth false b i.
Proof.
 move=> Bound. rewrite /orB /lift0 /lift.
 rewrite (nth_map (false,false)); last by rewrite size_extzip; exact (leq_trans Bound (leq_maxl _ _)).
 by rewrite nth_extzip.
Qed.
Lemma nth_low_inside n word i : i < n -> nth false (low n word) i = nth false word i.
Proof.
 elim: n word i => [|n IH] word i Bound; first discriminate Bound.
 case: word => [|b word]; case: i Bound => [|i] Bound; try reflexivity.
 - rewrite /low subn0 /=.
   change (nth false (copy n false) i = false).
   have IH0:=IH [::] i Bound.
   rewrite /low subn0 /= in IH0.
   rewrite nth_nil in IH0. exact IH0.
 - change (nth false (low n word) i = nth false word i).
   exact (IH word i Bound).
Qed.

Definition high_clear old := forall i, 20 <= i -> i < 63 -> nth false old i = false.
Definition consistent old := nth false old 63 = sd (nth false old).
Lemma keep_low i : i < 20 -> nth false status_keep i = nth false (invert status_mask) i.
Proof.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 case: i => [|i]; first reflexivity.
 by move=> Bad; discriminate Bad.
Qed.
Lemma merge_same prior mask : size prior = size mask ->
 orB (andB prior (invB mask)) (andB prior mask) = prior.
Proof.
 elim: prior mask => [|a xs IH] [|b ys] // H.
 have S : size xs = size ys by injection H.
 rewrite invB_cons !andB_cons orB_cons (IH ys S). clear H. by case: a; case: b.
Qed.
Lemma repeated x mask : size x = 64 -> size mask = 64 -> merge mask x x = x.
Proof. move=> X M. rewrite (simplify _ _ _ X X M). apply merge_same. by rewrite X. Qed.
Lemma sd_preserved x : size x = 64 -> consistent x -> recompute x = x.
Proof.
 move=> W Valid. unfold consistent in Valid.
 transitivity (columns 64 x); last by symmetry; apply packed.
 change (recompute x = [::nth false x 0;nth false x 1;nth false x 2;nth false x 3;nth false x 4;nth false x 5;nth false x 6;nth false x 7;nth false x 8;nth false x 9;nth false x 10;nth false x 11;nth false x 12;nth false x 13;nth false x 14;nth false x 15;nth false x 16;nth false x 17;nth false x 18;nth false x 19;nth false x 20;nth false x 21;nth false x 22;nth false x 23;nth false x 24;nth false x 25;nth false x 26;nth false x 27;nth false x 28;nth false x 29;nth false x 30;nth false x 31;nth false x 32;nth false x 33;nth false x 34;nth false x 35;nth false x 36;nth false x 37;nth false x 38;nth false x 39;nth false x 40;nth false x 41;nth false x 42;nth false x 43;nth false x 44;nth false x 45;nth false x 46;nth false x 47;nth false x 48;nth false x 49;nth false x 50;nth false x 51;nth false x 52;nth false x 53;nth false x 54;nth false x 55;nth false x 56;nth false x 57;nth false x 58;nth false x 59;nth false x 60;nth false x 61;nth false x 62;nth false x 63]).
 by rewrite Valid.
Qed.
Lemma lower x y : (forall i, i < 63 -> nth false x i = nth false y i) ->
 recompute x = recompute y.
Proof.
 move=> H. cbv beta zeta delta [recompute sd].
 rewrite !(H 0 Logic.eq_refl) !(H 1 Logic.eq_refl) !(H 2 Logic.eq_refl) !(H 3 Logic.eq_refl) !(H 4 Logic.eq_refl) !(H 5 Logic.eq_refl) !(H 6 Logic.eq_refl).
 rewrite !(H 7 Logic.eq_refl) !(H 8 Logic.eq_refl) !(H 9 Logic.eq_refl) !(H 10 Logic.eq_refl) !(H 11 Logic.eq_refl) !(H 12 Logic.eq_refl) !(H 13 Logic.eq_refl).
 rewrite !(H 14 Logic.eq_refl) !(H 15 Logic.eq_refl) !(H 16 Logic.eq_refl) !(H 17 Logic.eq_refl) !(H 18 Logic.eq_refl) !(H 19 Logic.eq_refl) !(H 20 Logic.eq_refl).
 rewrite !(H 21 Logic.eq_refl) !(H 22 Logic.eq_refl) !(H 23 Logic.eq_refl) !(H 24 Logic.eq_refl) !(H 25 Logic.eq_refl) !(H 26 Logic.eq_refl) !(H 27 Logic.eq_refl).
 rewrite !(H 28 Logic.eq_refl) !(H 29 Logic.eq_refl) !(H 30 Logic.eq_refl) !(H 31 Logic.eq_refl) !(H 32 Logic.eq_refl) !(H 33 Logic.eq_refl) !(H 34 Logic.eq_refl).
 rewrite !(H 35 Logic.eq_refl) !(H 36 Logic.eq_refl) !(H 37 Logic.eq_refl) !(H 38 Logic.eq_refl) !(H 39 Logic.eq_refl) !(H 40 Logic.eq_refl) !(H 41 Logic.eq_refl).
 rewrite !(H 42 Logic.eq_refl) !(H 43 Logic.eq_refl) !(H 44 Logic.eq_refl) !(H 45 Logic.eq_refl) !(H 46 Logic.eq_refl) !(H 47 Logic.eq_refl) !(H 48 Logic.eq_refl).
 rewrite !(H 49 Logic.eq_refl) !(H 50 Logic.eq_refl) !(H 51 Logic.eq_refl) !(H 52 Logic.eq_refl) !(H 53 Logic.eq_refl) !(H 54 Logic.eq_refl) !(H 55 Logic.eq_refl).
 rewrite !(H 56 Logic.eq_refl) !(H 57 Logic.eq_refl) !(H 58 Logic.eq_refl) !(H 59 Logic.eq_refl) !(H 60 Logic.eq_refl) !(H 61 Logic.eq_refl) !(H 62 Logic.eq_refl).
 reflexivity.
Qed.
Lemma supervisor_write old source : size old = 64 -> high_clear old ->
 recompute (writeS old source) = recompute (referenceS old source).
Proof.
 move=> W Upper. apply lower. move=> i Bound.
 have B : i < 64 := leq_trans Bound (leqnSn 63).
 have B0 : i < size old by rewrite W.
 have U : forall a b, nth false (union (inter a status_mask) (inter old b)) i =
     nth false (inter a status_mask) i || nth false (inter old b) i.
 { move=> a b. rewrite /union /norm dut_fit_uint_low (nth_low_inside _ _ _ B).
   apply nth_or_bits. by rewrite /inter width. }
 rewrite /writeS /referenceS /direct /merge U.
 rewrite /union /norm dut_fit_uint_low (nth_low_inside _ _ _ B).
 rewrite nth_or_bits; last by rewrite /inter width.
 rewrite orbC. f_equal.
 unfold inter,norm. rewrite !dut_fit_uint_low !(nth_low_inside _ _ _ B) !(nth_and_bits _ _ _ B0).
 case: (ltnP i 20) => Low; first by rewrite (keep_low i Low).
 by rewrite (Upper i Low Bound).
Qed.
Inductive command :=
 | Machine (req:request) | Supervisor (req:request)
 | Exception (delegated:bool) (privilege:bits)
 | ReturnM | ReturnS (blocked:bool) | ReturnU.
Definition candidate prior cmd :=
 match cmd with
 | Machine req => recompute (writeM prior (data req))
 | Supervisor req => recompute (writeS prior (data req))
 | Exception flag mode => incoming flag mode prior
 | ReturnM => mret prior | ReturnS _ => sret prior | ReturnU => uret prior
 end.
Definition reference prior cmd :=
 match cmd with
 | Machine req => recompute (referenceM prior (data req))
 | Supervisor req => recompute (referenceS prior (data req))
 | Exception flag mode => incoming flag mode prior
 | ReturnM => mret prior | ReturnS flag => supervisor_ret flag prior | ReturnU => uret prior
 end.
Definition permitted_source old cmd := size old = 64 /\
 match cmd with
 | Supervisor _ => high_clear old
 | ReturnS b => b = false /\ nth false old 17 = false
 | _ => True
 end.
Definition no_change old cmd := permitted_source old cmd /\ consistent old /\
 match cmd with
 | Machine req | Supervisor req => CSRPortIRQPolicy.unchanged (norm old) req
 | _ => False
 end.
Lemma permitted d cmd : permitted_source d cmd -> candidate d cmd = reference (norm d) cmd.
Proof.
 move=> [W K]. rewrite /norm (dut_fit_at_width _ _ W).
 destruct cmd; cbn [candidate reference] in *; try reflexivity.
 - by rewrite state_write.
 - exact (supervisor_write d _ W K).
 - destruct K as [-> Clear]. exact (release d Clear).
Qed.
Lemma suppressed d cmd : no_change d cmd -> candidate d cmd = norm d.
Proof.
 move=> [P [Cons Silent]]. have W := proj1 P.
 rewrite (permitted _ _ P).
 destruct cmd; cbn [reference] in *; try contradiction.
 - rewrite (CSRPortIRQPolicy.unchanged_data _ _ Silent) /norm (dut_fit_at_width _ _ W).
   rewrite /referenceM (repeated d (ones 64) W Logic.eq_refl). exact (sd_preserved _ W Cons).
 - rewrite (CSRPortIRQPolicy.unchanged_data _ _ Silent) /norm (dut_fit_at_width _ _ W).
   rewrite /referenceS (repeated d status_mask W Logic.eq_refl). exact (sd_preserved _ W Cons).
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
End CSRPortStatusPolicy.
