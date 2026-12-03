From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalSnapshots.
Module LoRFRegisterFacts.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.
Module L := LoFirrtl.
Definition reg_outside identifier (st:C.stmt) :=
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
 - case Ready: (C.ready cond ks && C.ready body ks); last reflexivity.
   case Cond: (F.formal_value choices phase path (F.RegisterResetCondition (rid f)) cond store types) => [word|]; last reflexivity.
   case Zero: (is_zero word).
   + exact (IH _).
   + case Value: (F.formal_value choices phase path (F.RegisterResetValue (rid f)) body store types) => [value|]; last reflexivity.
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
 - case Ready: (C.ready cond ks && C.ready body ks) in Run; last discriminate.
   case Cond: (F.formal_value choices phase path (F.RegisterResetCondition (rid f)) cond store types) => [word|] in Run; last discriminate.
   case Zero: (is_zero word) in Run.
   + rewrite (IH _ _ _ Run Tail). apply Store.acc_upd_neq. exact Outside.
   + case Value: (F.formal_value choices phase path (F.RegisterResetValue (rid f)) body store types) => [value|] in Run; last discriminate.
     rewrite (IH _ _ _ Run Tail). apply Store.acc_upd_neq. exact Outside.
Qed.

Definition edge_snapshot choices phase fuel modules module_id path previous inputs (state:C.module_state) : Prop :=
 exists ports statements initial_store initial_regs final_types known children raw_regs,
 C.find_module module_id modules = Some (@FInmod VarOrder.T module_id ports statements) /\
 R.initialize_regs choices phase path statements (C.state_at path previous)
   (L.upd_typenv_fports (filter C.is_input ports) (TE.empty _))
   (C.input_store inputs) Store.empty = Some (initial_store,initial_regs) /\
 R.settle choices phase path modules
   (match C.state_at path previous with Some prev => C.next_memories prev | None => C.initial_memories statements end)
   (match C.state_at path previous with Some prev => C.next_reads prev | None => Store.empty end)
   (fun child child_path child_inputs => R.eval_module choices phase fuel.-1 modules child child_path previous child_inputs false)
   (size (C.pending statements)) (C.pending statements) (map fst inputs ++ C.reg_ids statements)
   initial_store (C.type_env ports statements) [::] =
   Some (C.current_values state,final_types,known,children) /\
 R.register_drives choices phase path statements (C.reg_ids statements) known
   (C.current_values state) final_types initial_regs = Some raw_regs /\
 R.reset_and_fit choices phase path statements known (C.current_values state) final_types raw_regs =
   Some (C.next_registers state).
Lemma eval_module_edge_snapshot choices phase fuel modules module_id path previous inputs states :
 R.eval_module choices phase fuel modules module_id path previous inputs false = Some states ->
 exists state, C.state_at path states = Some state /\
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
 | Lookup : C.find_module ?identifier ?modules = Some (@FInmod _ ?actual ?ports ?statements) |- _ =>
 let Equal := fresh "Identifier" in
 have Equal : actual = identifier by (eapply LoFormalSnapshots.LoFormalSnapshots.find_module_actual_identifier; exact Lookup);
 rewrite Equal in Lookup; clear Equal
 end.
 all: eexists; split; [cbn; rewrite eqseqE eqxx; reflexivity|].
 all: unfold edge_snapshot; cbn [predn].
 all: do 8 eexists; repeat split; try eassumption.
 all: repeat match goal with
 | Lookup : C.state_at ?path ?previous = ?value |- context [C.state_at ?path ?previous] => rewrite Lookup
 end.
 all: cbn [C.current_values C.next_registers]; try eassumption.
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
 Store.acc identifier final = C.fit (Fuint width) (Store.acc identifier raw).
Proof.
 move=> Before After. rewrite reset_and_fit_app.
 case Prefix: (R.reset_and_fit choices phase path prefix ks store types raw) => [middle|]; last discriminate.
 have Held := reset_and_fit_frame choices phase path prefix ks store types _ _ _ Prefix Before.
 cbn [R.reset_and_fit inactive_self_register rid type clock reset C.ready C.refs F.formal_value F.formal_value_at].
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
