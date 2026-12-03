From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion RFWriteCycles RFBindings
 WBUALUContract WBUALUWireFacts.
Module WR := RFWriteCycles.RFWriteCycles.
Theorem wbu_alu_writes_rf1 choices phase previous inputs states :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, OX_C.state_at [::] states = Some state /\
 (Store.acc (7879%num) (OX_C.current_values state) = from_nat 3 0 ->
 is_zero (Store.acc (8144%num) (OX_C.current_values state)) = true ->
 is_zero (Store.acc (8029%num) (OX_C.current_values state)) = false ->
 Store.acc (8027%num) (OX_C.current_values state) = from_nat 5 1 ->
 Store.acc RFBindings.RFBindings.rf1_id (OX_C.next_registers state) =
 OX_C.fit (Fuint 64) (Store.acc (7452%num) (OX_C.current_values state))).
Proof.
 move=> Run.
 have [state [Root Lane]] := wbu_alu_successful_evaluation choices phase previous inputs false states Run.
 have [other [OtherRoot Write]] := WR.rf1_enabled_cycle_writes choices phase previous inputs states Run.
 rewrite Root in OtherRoot. have Equal := Some_inj OtherRoot. subst other.
 exists state. split; first exact Root. move=> Selected Reset Enabled Dest.
 rewrite (Write Reset Enabled Dest) (Lane Selected) wbu_fit64_idempotent. reflexivity.
Qed.
Print Assumptions wbu_alu_writes_rf1.
