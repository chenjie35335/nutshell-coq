From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalSnapshots.
Module LoRFRegisterFacts.


Module R := LoFormalCircuit.LoFormalCircuit.

Definition reg_outside identifier (st:firrtl.LoCircuit.LoCircuit.stmt) :=
 match st with Sreg r => identifier != rid r | _ => true end.
Lemma reset_and_fit_app choices phase path prefix suffix ks store types raw :
 R.reset_and_fit choices phase path (prefix++suffix) ks store types raw =
 match R.reset_and_fit choices phase path prefix ks store types raw with
 | Some middle => R.reset_and_fit choices phase path suffix ks store types middle
 | None => None end.
Proof.
 elim: prefix raw => [|st rest IH] raw; first reflexivity.
 destruct st; cbn [cat R.reset_and_fit]; try exact (IH raw).
 case Clock: (Store.acc (clock f) store != [::true]); first reflexivity.
 destruct (reset f) as [|cond body] eqn:Reset.
 - exact (IH _).
 - case Ready: (firrtl.LoCircuit.LoCircuit.ready cond ks && firrtl.LoCircuit.LoCircuit.ready body ks); last reflexivity.
   case Cond: (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.RegisterResetCondition (rid f)) cond store types) => [word|]; last reflexivity.
   case Zero: (is_zero word).
   + exact (IH _).
   + case Value: (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.RegisterResetValue (rid f)) body store types) => [value|]; last reflexivity.
     exact (IH _).
Qed.
Lemma reset_and_fit_frame choices phase path ss ks store types : forall raw final identifier,
 R.reset_and_fit choices phase path ss ks store types raw = Some final ->
 all (reg_outside identifier) ss = true -> Store.acc identifier final = Store.acc identifier raw.
Proof.
 elim: ss => [|st rest IH] raw final identifier; first by move=> [= <-].
 move=> Run /andP[Outside Tail].
 destruct st; cbn [R.reset_and_fit] in Run; try exact (IH _ _ _ Run Tail).
 case Clock: (Store.acc (clock f) store != [::true]) in Run; first discriminate.
 destruct (reset f) as [|cond body] eqn:Reset in Run.
 - rewrite (IH _ _ _ Run Tail). apply Store.acc_upd_neq. exact Outside.
 - case Ready: (firrtl.LoCircuit.LoCircuit.ready cond ks && firrtl.LoCircuit.LoCircuit.ready body ks) in Run; last discriminate.
   case Cond: (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.RegisterResetCondition (rid f)) cond store types) => [word|] in Run; last discriminate.
   case Zero: (is_zero word) in Run.
   + rewrite (IH _ _ _ Run Tail). apply Store.acc_upd_neq. exact Outside.
   + case Value: (firrtl.LoFormalExpr.LoFormalExpr.formal_value choices phase path (firrtl.LoFormalExpr.LoFormalExpr.RegisterResetValue (rid f)) body store types) => [value|] in Run; last discriminate.
     rewrite (IH _ _ _ Run Tail). apply Store.acc_upd_neq. exact Outside.
Qed.

Definition edge_snapshot choices phase fuel modules module_id path previous inputs (state:firrtl.LoCircuit.LoCircuit.module_state) : Prop :=
 exists ports statements initial_store initial_regs final_types known children raw_regs,
 firrtl.LoCircuit.LoCircuit.find_module module_id modules = Some (@FInmod VarOrder.T module_id ports statements) /\
 R.initialize_regs choices phase path statements (firrtl.LoCircuit.LoCircuit.state_at path previous)
   (firrtl.Firrtl_with_implicit_widths.LoFirrtl.upd_typenv_fports (filter firrtl.LoCircuit.LoCircuit.is_input ports) (TE.empty _))
   (firrtl.LoCircuit.LoCircuit.input_store inputs) Store.empty = Some (initial_store,initial_regs) /\
 R.settle choices phase path modules
   (match firrtl.LoCircuit.LoCircuit.state_at path previous with Some prev => firrtl.LoCircuit.LoCircuit.next_memories prev | None => firrtl.LoCircuit.LoCircuit.initial_memories statements end)
   (match firrtl.LoCircuit.LoCircuit.state_at path previous with Some prev => firrtl.LoCircuit.LoCircuit.next_reads prev | None => Store.empty end)
   (fun child child_path child_inputs => R.eval_module choices phase fuel.-1 modules child child_path previous child_inputs false)
   (size (firrtl.LoCircuit.LoCircuit.pending statements)) (firrtl.LoCircuit.LoCircuit.pending statements) (map fst inputs ++ firrtl.LoCircuit.LoCircuit.reg_ids statements)
   initial_store (firrtl.LoCircuit.LoCircuit.type_env ports statements) [::] =
   Some (firrtl.LoCircuit.LoCircuit.current_values state,final_types,known,children) /\
 R.register_drives choices phase path statements (firrtl.LoCircuit.LoCircuit.reg_ids statements) known
   (firrtl.LoCircuit.LoCircuit.current_values state) final_types initial_regs = Some raw_regs /\
 R.reset_and_fit choices phase path statements known (firrtl.LoCircuit.LoCircuit.current_values state) final_types raw_regs =
   Some (firrtl.LoCircuit.LoCircuit.next_registers state).
Lemma eval_module_edge_snapshot choices phase fuel modules module_id path previous inputs states :
 R.eval_module choices phase fuel modules module_id path previous inputs false = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at path states = Some state /\
 edge_snapshot choices phase fuel modules module_id path previous inputs state.
Proof.
 destruct fuel as [|fuel]; first discriminate.
 cbn [R.eval_module]. intro Run.
 repeat match type of Run with
 | context [match ?test with _ => _ end] =>
   let Branch := fresh "Branch" in destruct test eqn:Branch; cbn in Run; try discriminate
 end.
 all: inversion Run; subst.
 all: match goal with
 | Lookup : firrtl.LoCircuit.LoCircuit.find_module ?identifier ?modules = Some (@FInmod _ ?actual ?ports ?statements) |- _ =>
 let Equal := fresh "Identifier" in
 have Equal : actual = identifier by (eapply LoFormalSnapshots.LoFormalSnapshots.find_module_actual_identifier; exact Lookup);
 rewrite Equal in Lookup; clear Equal
 end.
 all: eexists; split; [cbn; rewrite eqseqE eqxx; reflexivity|].
 all: unfold edge_snapshot; cbn [predn].
 all: do 8 eexists; repeat split; try eassumption.
 all: repeat match goal with
 | Lookup : firrtl.LoCircuit.LoCircuit.state_at ?path ?previous = ?value |- context [firrtl.LoCircuit.LoCircuit.state_at ?path ?previous] => rewrite Lookup
 end.
 all: cbn [firrtl.LoCircuit.LoCircuit.current_values firrtl.LoCircuit.LoCircuit.next_registers]; try eassumption.
 all: rewrite Branch Identifier; reflexivity.
Qed.

Lemma nth_split (A:Type) (fallback:A) ss index : index < size ss ->
 ss = take index ss ++ nth fallback ss index :: drop index.+1 ss.
Proof.
 elim: ss index => [|head tail IH] [|index] //= Bound.
 - by rewrite drop0.
 - rewrite -(IH _ Bound). reflexivity.
Qed.
Definition inactive_self_register identifier width clk : freg VarOrder.T :=
 @mk_freg VarOrder.T identifier (Fuint width) clk
 (@Rst VarOrder.T (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T identifier)).
Lemma reset_and_fit_inactive_self choices phase path prefix suffix ks store types raw final identifier width clk :
 all (reg_outside identifier) prefix = true ->
 all (reg_outside identifier) suffix = true ->
 R.reset_and_fit choices phase path
 (prefix ++ @Sreg VarOrder.T (inactive_self_register identifier width clk)::suffix)
 ks store types raw = Some final ->
 Store.acc identifier final = firrtl.LoCircuit.LoCircuit.fit (Fuint width) (Store.acc identifier raw).
Proof.
 move=> Before After. rewrite reset_and_fit_app.
 case Prefix: (R.reset_and_fit choices phase path prefix ks store types raw) => [middle|]; last discriminate.
 have Held := reset_and_fit_frame choices phase path prefix ks store types _ _ _ Prefix Before.
 cbn [R.reset_and_fit inactive_self_register rid type clock reset firrtl.LoCircuit.LoCircuit.ready firrtl.LoCircuit.LoCircuit.refs firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at].
 case Clock: (Store.acc clk store != [::true]); first discriminate.
cbn [R.C.ready R.C.refs].
 case Ready: (R.C.ready (@Econst VarOrder.T (Fuint 1) [::false]) ks && R.C.ready (@Eref VarOrder.T identifier) ks); last discriminate.
 move=> Run.
 have Frame := reset_and_fit_frame choices phase path suffix ks store types _ _ _ Run After.
 rewrite Frame Store.acc_upd_eq; last exact (eqxx identifier).
 by rewrite Held.
Qed.
Print Assumptions reset_and_fit_app.
Print Assumptions reset_and_fit_frame.
Print Assumptions reset_and_fit_inactive_self.
Print Assumptions eval_module_edge_snapshot.
End LoRFRegisterFacts.
