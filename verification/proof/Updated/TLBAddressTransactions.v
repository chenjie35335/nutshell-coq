From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel LoRootInstances LoExpressionFacts.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutUpdated Require Import CheckerRows.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
From NutUpdated Require Import TLBAddressReference.
Import PageSource.
From NutUpdated Require Import TLBAddressPlan.
Import AddressPlan.
From NutUpdated Require Import TLBAddressResolve TLBAddressAssertions.
Import AddressAssertions.
Module AddressTransactions.

(* Resolve uses only upstream PPN, VPN and mux-select signals. The two
   checker operands are never read. No history restriction is imposed on
   unrelated cycles, other levels or an unselected queue input. *)
Definition matched (r:row) full ram xs src choices inputs result :=
 forall state,
 C.state_at [::] (C.final_state result) = Some state ->
 enabled r choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state ->
 let s := C.current_values state in
 match resolve s xs src with
 | Some (p,i) => origin s full ram p i
 | None => False
 end.

Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Lemma sufficient r full ram xs src choices inputs result :
 valid xs -> listed xs -> src \in map fst xs ->
 matched r full ram xs src choices inputs result ->
 supported r full ram src choices inputs result.
Proof.
 move=> V L M History state te Snap On.
 have H := History state (S.root Snap) On.
 cbn zeta in H.
 have [_ Path] := ResolveSource.certified Snap xs V L src M.
 unfold transaction.
 case E: (resolve (C.current_values state) xs src) => [[p i]|] in H.
 - have [P [I Route]] := Path p i E.
   exists p,i. exact (conj P (conj I (conj Route H))).
 - contradiction.
Qed.

Theorem assertion78 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 matched TLB_Anotherread_2_addr 10713%num 10766%num plan2 19032%num choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_9_78 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope.
 exact (generated_assert78 choices inputs result Run
   (sufficient TLB_Anotherread_2_addr 10713%num 10766%num plan2 19032%num
     choices inputs result valid2 listed2 root2 Scope)).
Qed.
Print Assumptions assertion78.

Theorem assertion79 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 matched TLB_Anotherread_1_addr 10784%num 10837%num plan1 19035%num choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_8_79 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope.
 exact (generated_assert79 choices inputs result Run
   (sufficient TLB_Anotherread_1_addr 10784%num 10837%num plan1 19035%num
     choices inputs result valid1 listed1 root1 Scope)).
Qed.
Print Assumptions assertion79.

Theorem assertion80 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 matched TLB_Anotherread_0_addr 10855%num 10908%num plan0 19038%num choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_7_80 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope.
 exact (generated_assert80 choices inputs result Run
   (sufficient TLB_Anotherread_0_addr 10855%num 10908%num plan0 19038%num
     choices inputs result valid0 listed0 root0 Scope)).
Qed.
Print Assumptions assertion80.
End AddressTransactions.
