From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRFRegisterFacts.
Module LoRFInitializationFacts.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Module E := LoRFRegisterFacts.LoRFRegisterFacts.
Lemma initialize_regs_app choices phase path prefix suffix previous types : forall store regs,
 R.initialize_regs choices phase path (prefix++suffix) previous types store regs =
 match R.initialize_regs choices phase path prefix previous types store regs with
 | Some (middle_store,middle_regs) =>
   R.initialize_regs choices phase path suffix previous types middle_store middle_regs
 | None => None end.
Proof.
 elim: prefix => [|st rest IH] store regs; first reflexivity.
 destruct st; cbn [cat R.initialize_regs]; try exact (IH _ _).
 match goal with
 | |- (match ?ov with Some _ => _ | None => _ end) = _ =>
   case Value: ov => [word|]; last reflexivity
 end.
 exact (IH _ _).
Qed.
Lemma initialize_regs_frame choices phase path ss previous types :
 forall store regs final_store final_regs identifier,
 R.initialize_regs choices phase path ss previous types store regs = Some (final_store,final_regs) ->
 all (E.reg_outside identifier) ss = true ->
 Store.acc identifier final_store = Store.acc identifier store /\
 Store.acc identifier final_regs = Store.acc identifier regs.
Proof.
 elim: ss => [|st rest IH] store regs final_store final_regs identifier.
 - by move=> [= <- <-] _.
 - move=> Run /andP[Outside Tail].
   destruct st; cbn [R.initialize_regs] in Run; try exact (IH _ _ _ _ _ Run Tail).
   match type of Run with
   | (match ?ov with Some _ => _ | None => _ end) = _ =>
     case Value: ov => [word|] in Run; last discriminate
   end.
   have [StoreFrame RegFrame] := IH _ _ _ _ _ Run Tail.
   split; [rewrite StoreFrame|rewrite RegFrame]; apply Store.acc_upd_neq; exact Outside.
Qed.
Lemma initialize_inactive_self_held choices phase path prefix suffix previous types store regs final_store final_regs identifier width clk :
 all (E.reg_outside identifier) suffix = true ->
 R.initialize_regs choices phase path
 (prefix ++ @Sreg VarOrder.T (E.inactive_self_register identifier width clk)::suffix)
 (Some previous) types store regs = Some (final_store,final_regs) ->
 Store.acc identifier final_store = Store.acc identifier (C.next_registers previous) /\
 Store.acc identifier final_regs = Store.acc identifier (C.next_registers previous).
Proof.
 move=> After. rewrite initialize_regs_app.
 case Prefix: (R.initialize_regs choices phase path prefix (Some previous) types store regs)
 => [[middle_store middle_regs]|]; last discriminate.
 cbn [R.initialize_regs E.inactive_self_register rid type clock reset R.C.initialization_reset].
 rewrite eqxx. move=> Run.
 have [StoreFrame RegFrame] := initialize_regs_frame choices phase path suffix (Some previous) types _ _ _ _ _ Run After.
 split; [rewrite StoreFrame|rewrite RegFrame]; apply Store.acc_upd_eq; exact (eqxx identifier).
Qed.
Print Assumptions initialize_regs_app.
Print Assumptions initialize_regs_frame.
Print Assumptions initialize_inactive_self_held.
End LoRFInitializationFacts.
