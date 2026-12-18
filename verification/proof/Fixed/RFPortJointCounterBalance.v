From NutFixed Require Import RFPortJointCounterReference RFPortJointCounterDUT
 RFPortJointCounterEdges RFPortJointCounterArithmetic CSRPortALU CSRPortData DUTAdd64Cone.
From NutFixed Require LatestVisibleWrite.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
Module RFJointCounterBalance.
Import RFJointCounterEdges RFJointCounterDUT RFJointCounterReference
 CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts.
(* Newest active update first. A pulse suppresses a simultaneous
   software update. Only pulses newer than the last anchor count. *)
Definition anchor x:option bits:=
 if active x 76042%num then Some (zeros 64) else
 if enabled x then None else
 if software x then Some (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request x)) else None.
Definition base := LatestVisibleWrite.latest anchor norm (zeros 64).
Fixpoint pulses (past:seq Store.t):nat:=
 match past with
 | [::]=>0
 | x::older=>if active x 76042%num then 0 else
    if enabled x then (pulses older).+1 else
    if software x then 0 else pulses older
 end.
Definition total (past:seq Store.t):Z := (to_Zpos (base past)+Z.of_nat (pulses past))%Z.
Lemma norm_low x:norm x=low 64 x.
Proof. exact (dut_fit_uint_low _ _). Qed.
Lemma mod_norm x:(to_Zpos (norm x) mod 2^64)%Z=to_Zpos (norm x).
Proof.
 change ((to_Zpos (norm x) mod 2^Z.of_nat 64)%Z=to_Zpos (norm x)). rewrite to_Zpos_mod_pow2 norm_low. by rewrite (low_low _ (leqnn 64)).
Qed.
Lemma anchored x past:
 base (x::past)=match anchor x with Some a=>norm a|None=>base past end.
Proof. reflexivity. Qed.
Theorem counted past:to_Zpos (retired past)=(total past mod 2^64)%Z.
Proof.
 elim:past=>[|x older IH];first reflexivity.
 cbn [retired]. unfold advance,total. rewrite anchored /anchor. cbn [pulses].
 case:(active x 76042%num);first reflexivity.
 case:(enabled x).
 - rewrite RFJointCounterArithmetic.modular IH Nat2Z.inj_succ -Z.add_1_r Z.add_assoc.
   apply Z.add_mod_idemp_l. discriminate.
 case:(software x);last exact IH.
 rewrite Z.add_0_r. exact (Logic.eq_sym (mod_norm _)).
Qed.
Definition dut (cycle:bool) (past:seq Store.t):=
 if cycle then RFJointCounterArithmetic.count DCycle past else retired past.
Definition number (cycle:bool) (past:seq Store.t):Z :=
 if cycle then Z.of_nat (RFJointCounterArithmetic.elapsed past) else total past.
Theorem value cycle past:to_Zpos (dut cycle past)=(number cycle past mod 2^64)%Z.
Proof. destruct cycle;[exact (RFJointCounterArithmetic.elapsed_count _)|exact (counted _)]. Qed.
Lemma width_dut cycle past:size (dut cycle past)=64.
Proof.
 destruct cycle;unfold dut;elim:past=>[|x older IH];try reflexivity.
 - cbn [RFJointCounterArithmetic.count]. unfold RFJointCounterArithmetic.evolve.
   case:(active x 76042%num);first reflexivity. exact (size_low _ _).
 cbn [retired]. unfold advance.
 case:(active x 76042%num);first reflexivity.
 case:(enabled x);first exact (size_low _ _).
 case:(software x);last exact IH. by rewrite norm_low size_low.
Qed.
Lemma width_reference cycle past:size (chronological cycle past)=64.
Proof.
 elim:past=>[|x older IH];first reflexivity.
 rewrite /chronological /=. case:(accepted cycle x)=>[payload|];last exact IH.
 by rewrite norm_low size_low.
Qed.
Definition balance cycle xs ys :=
 to_Zpos (chronological cycle ys)=(number cycle xs mod 2^64)%Z.
Theorem exact_balance cycle xs ys:
 (low 64 (chronological cycle ys)=low 64 (dut cycle xs) <->balance cycle xs ys).
Proof.
 have Ref:=low_size (chronological cycle ys). rewrite width_reference in Ref.
 have Dut:=low_size (dut cycle xs). rewrite width_dut in Dut.
 rewrite Ref Dut /balance -(value cycle xs). split.
 - exact (fun E=>f_equal to_Zpos E).
 move=> Eq. apply to_Zpos_inj_ss;last exact Eq. by rewrite width_reference width_dut.
Qed.
(* The reference holds on all other edges. The winning software command
   can be replaced by a later command or reset; its older data is hidden. *)
Definition no_reference_value cycle ys:=
 LatestVisibleWrite.final_writes_equal_reset (accepted cycle) norm (zeros 64) ys.
Definition no_base_value xs:=
 LatestVisibleWrite.final_writes_equal_reset anchor norm (zeros 64) xs.
Theorem elapsed_only xs ys: no_reference_value true ys ->
 (balance true xs ys <-> (Z.of_nat (RFJointCounterArithmetic.elapsed xs) mod 2^64=0)%Z).
Proof.
 move=> None. have E:chronological true ys=zeros 64:=proj2
  (LatestVisibleWrite.latest_reset_iff _ _ _ _) None.
 rewrite /balance E. split;exact (fun H=>Logic.eq_sym H).
Qed.
Theorem pulses_only xs ys: no_reference_value false ys ->no_base_value xs ->
 (balance false xs ys <-> (Z.of_nat (pulses xs) mod 2^64=0)%Z).
Proof.
 move=> None Quiet. have E:chronological false ys=zeros 64:=proj2
  (LatestVisibleWrite.latest_reset_iff _ _ _ _) None.
 have Anchor:base xs=zeros 64:=proj2 (LatestVisibleWrite.latest_reset_iff _ _ _ _) Quiet.
 rewrite /balance E /number /total Anchor. split;exact (fun H=>Logic.eq_sym H).
Qed.
End RFJointCounterBalance.
Definition counter_balance_audit :=
 (@RFJointCounterBalance.counted,
  @RFJointCounterBalance.value,
  @RFJointCounterBalance.exact_balance,
  @RFJointCounterBalance.elapsed_only,
  @RFJointCounterBalance.pulses_only).
Print Assumptions counter_balance_audit.

