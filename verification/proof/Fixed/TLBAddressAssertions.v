From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts.
From NutFixed Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutFixed Require Import CheckerRows CSRZero.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
From NutFixed Require Import TLBAddressBindings TLBAddressReference TLBAddressQueue TLBAddressWalker.
Import AddressBindings AddressQueue PageSource.
Module AddressAssertions.

(* The co-occurring observation must be accounted for by one physical page
   and index. In bypass mode the transfer is sourced at the 32-bit walker
   request port. In occupied mode it comes from the memory's read port,
   independently of any replacement being accepted that cycle. *)
Definition origin (s:Store.t) full ram p i :=
 if empty_flag (Store.acc full s) then
   WalkerSource.response s /\ exists lo:bits,
     size lo = 20 /\ p = lo ++ zeros 24 /\ Store.acc 3649%num s = zeros 3 ++ (i ++ lo)
 else Store.acc ram s = address p i.
Definition transaction te s full ram src :=
 exists p i, size p = 44 /\ size i = 9 /\ routed te s p i src /\ origin s full ram p i.
Definition supported (r:row) full ram src choices inputs result :=
 forall state te, S.snapshot choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   (C.final_state result) state te ->
 enabled r choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state ->
 transaction te (C.current_values state) full ram src.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma source_word full ram src :
 transaction te s full ram src ->
 TE.vtyp src te = Fuint 64 /\ queue_word s full ram = Store.acc src s.
Proof.
 move=> [p [i [P [I [Path H]]]]].
 have [T V] := sound snap p i src P I Path.
 split; first exact T.
 rewrite V /queue_word. unfold origin in H.
 have Fit := fit_at_width 64 _ (address_size p i P I).
 case E: (empty_flag (Store.acc full s)) in H *.
 - destruct H as [Response [lo [Width [Page Request]]]].
   rewrite (WalkerSource.captured snap Response) Request.
   have Encode : zext 32 (zeros 3 ++ (i ++ lo)) = address p i.
   { rewrite Page /address /zext -!catA zeros_cats. reflexivity. }
   by rewrite Encode Fit.
 - by rewrite H Fit.
Qed.
Lemma operands78 : transaction te s 10713%num 10766%num 19032%num ->
 Store.acc 10662%num s = Store.acc 10661%num s.
Proof.
 move=> Witness. have [TypeSource Source] := source_word _ _ _ Witness.
 have Mid := copied snap 13827%num 19032%num 64 TypeSource ltac:(unfold statements; do 17 right; by left).
 rewrite (dequeue_2 snap) (connected snap 10661%num 12939%num 64 ltac:(unfold fields; do 20 right; by left) ltac:(unfold statements; do 19 right; by left))
   (connected snap 12939%num 13827%num 64 ltac:(unfold fields; do 19 right; by left) ltac:(unfold statements; do 18 right; by left)) Mid -Source /queue_word.
 by rewrite !fit_idempotent.
Qed.
Lemma operands79 : transaction te s 10784%num 10837%num 19035%num ->
 Store.acc 10668%num s = Store.acc 10667%num s.
Proof.
 move=> Witness. have [TypeSource Source] := source_word _ _ _ Witness.
 have Mid := copied snap 13830%num 19035%num 64 TypeSource ltac:(unfold statements; do 29 right; by left).
 rewrite (dequeue_1 snap) (connected snap 10667%num 12943%num 64 ltac:(unfold fields; do 24 right; by left) ltac:(unfold statements; do 31 right; by left))
   (connected snap 12943%num 13830%num 64 ltac:(unfold fields; do 23 right; by left) ltac:(unfold statements; do 30 right; by left)) Mid -Source /queue_word.
 by rewrite !fit_idempotent.
Qed.
Lemma operands80 : transaction te s 10855%num 10908%num 19038%num ->
 Store.acc 10673%num s = Store.acc 10672%num s.
Proof.
 move=> Witness. have [TypeSource Source] := source_word _ _ _ Witness.
 have Mid := copied snap 13833%num 19038%num 64 TypeSource ltac:(unfold statements; do 41 right; by left).
 rewrite (dequeue_0 snap) (connected snap 10672%num 12947%num 64 ltac:(unfold fields; do 28 right; by left) ltac:(unfold statements; do 43 right; by left))
   (connected snap 12947%num 13833%num 64 ltac:(unfold fields; do 27 right; by left) ltac:(unfold statements; do 42 right; by left)) Mid -Source /queue_word.
 by rewrite !fit_idempotent.
Qed.
End Runtime.
Lemma row78 : List.In TLB_Anotherread_2_addr rows.
Proof. do 72 right. by left. Qed.
Theorem generated_assert78 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported TLB_Anotherread_2_addr 10713%num 10766%num 19032%num choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_9_78 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [state [te Snapshot]] := S.observed choices inputs result Run.
 apply (from_operands Snapshot TLB_Anotherread_2_addr row78).
 move=> On. exact (operands78 Snapshot (Scope state te Snapshot On)).
Qed.
Print Assumptions generated_assert78.
Lemma row79 : List.In TLB_Anotherread_1_addr rows.
Proof. do 73 right. by left. Qed.
Theorem generated_assert79 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported TLB_Anotherread_1_addr 10784%num 10837%num 19035%num choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_8_79 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [state [te Snapshot]] := S.observed choices inputs result Run.
 apply (from_operands Snapshot TLB_Anotherread_1_addr row79).
 move=> On. exact (operands79 Snapshot (Scope state te Snapshot On)).
Qed.
Print Assumptions generated_assert79.
Lemma row80 : List.In TLB_Anotherread_0_addr rows.
Proof. do 74 right. by left. Qed.
Theorem generated_assert80 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported TLB_Anotherread_0_addr 10855%num 10908%num 19038%num choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_7_80 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Scope. have [state [te Snapshot]] := S.observed choices inputs result Run.
 apply (from_operands Snapshot TLB_Anotherread_0_addr row80).
 move=> On. exact (operands80 Snapshot (Scope state te Snapshot On)).
Qed.
Print Assumptions generated_assert80.
End AddressAssertions.
