From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection.
From NutFixed Require Import CSRZero.

Module CSRRegister.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportExpression.
Module R := LoFormalCircuit.LoFormalCircuit.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Module I := LoRFInitializationFacts.LoRFInitializationFacts.
Module Z := CSRZero.CSRZero.

(* A declaration and the corresponding driver can be far apart in a
   flattened circuit. Keep both positions and their non-overwrite checks. *)
Definition binding (ss : seq C.stmt) v w clk decl drive body :=
 nth (@Sskip VarOrder.T) ss decl = @Sreg VarOrder.T (L.inactive_self_register v w clk) /\
 decl < size ss /\
 nth (@Sskip VarOrder.T) ss drive = @Sfcnct VarOrder.T v body /\
 drive < size ss /\
 (v \in C.reg_ids ss) /\
 all (L.reg_outside v) (take decl ss) /\
 all (L.reg_outside v) (drop decl.+1 ss) /\
 all (register_outside v) (drop drive.+1 ss).

Lemma initialize_zero choices phase path ss previous te s rs s' rs' v w clk decl drive body :
 binding ss v w clk decl drive body ->
 (match previous with None => True | Some p => Store.acc v (C.next_registers p) = zeros w end) ->
 R.initialize_regs choices phase path ss previous te s rs = Some (s',rs') ->
 Store.acc v s' = zeros w /\ Store.acc v rs' = zeros w.
Proof.
 move=> [At [Bound [_ [_ [_ [_ [After _]]]]]]] Prev.
 rewrite (L.nth_split _ (@Sskip VarOrder.T) ss decl Bound) At.
 case: previous Prev => [p|] Prev Run.
 - have [A B] := I.initialize_inactive_self_held choices phase path _ _ p te s rs s' rs' v w clk After Run.
   by rewrite A B Prev.
 - move: Run. rewrite I.initialize_regs_app.
   case Init: (R.initialize_regs choices phase path (take decl ss) None te s rs)
     => [[middle_store middle_regs]|]; last discriminate.
   cbn [R.initialize_regs L.inactive_self_register rid type clock reset C.initialization_reset].
   rewrite eqxx. move=> Run.
   have [A B] := I.initialize_regs_frame choices phase path _ None te _ _ _ _ _ Run After.
   split; [rewrite A|rewrite B]; apply Store.acc_upd_eq; exact (eqxx v).
Qed.

Lemma next_zero choices phase path ss known s te initial raw final v w clk decl drive body :
 binding ss v w clk decl drive body ->
 R.register_drives choices phase path ss (C.reg_ids ss) known s te initial = Some raw ->
 R.reset_and_fit choices phase path ss known s te raw = Some final ->
 F.invalid_free body = true -> C.value body s te = zeros w ->
 Store.acc v final = zeros w.
Proof.
 move=> [At [Bound [Driver [DB [Member [Before [After Tail]]]]]]] Drives Fits Free Zero.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) ss drive DB) Driver in Drives.
 have [word [_ [Value Acc]]] := register_drives_connection_projection choices phase path
  _ _ _ _ _ _ _ _ _ _ Member Tail Drives.
 rewrite (F.invalid_free_value _ choices phase path _ s te Free) Zero in Value.
 rewrite (L.nth_split _ (@Sskip VarOrder.T) ss decl Bound) At in Fits.
 have Next := L.reset_and_fit_inactive_self choices phase path _ _ known s te raw final v w clk Before After Fits.
 by rewrite Next Acc -(Some_inj Value) Z.fit_zero.
Qed.

Lemma hold v rst s te :
 Z.z te s v 64 ->
 C.value (@Emux VarOrder.T (@Eref VarOrder.T rst) (@Econst VarOrder.T (Fuint 1) [::false])
   (@Eref VarOrder.T v)) s te = zeros 64.
Proof.
 move=> [T A]. unfold C.value. simpl. rewrite T A.
 case: (is_zero (Store.acc rst s)); reflexivity.
Qed.

Lemma feedback a b rst s te w :
 Z.z te s a w -> Z.z te s b w ->
 C.value (@Emux VarOrder.T (@Eref VarOrder.T rst) (@Eref VarOrder.T a)
   (@Eref VarOrder.T b)) s te = zeros w.
Proof.
 move=> [Ta A] [Tb B]. unfold C.value. simpl.
 rewrite Ta Tb A B Nat.max_id subnn.
 case: (is_zero (Store.acc rst s)); by rewrite zext_zero add0n.
Qed.
End CSRRegister.
