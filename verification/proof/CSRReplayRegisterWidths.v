From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel KnownStoreWidths CSRReplayMemoryControlTypes.
Module CSRReplayRegisterWidths.
Definition declaration_typed types (st:fstmt VarOrder.T) : bool :=
 match st with Sreg r => TE.vtyp (rid r) types == type r | _ => true end.
Definition registers_typed (regs:Store.t) : Prop :=
 forall r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts ->
 size(Store.acc (rid r) regs)=sizeof_fgtyp(type r).
Lemma actual_declarations_typed : all (declaration_typed
 CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types)
 NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts
 CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma reset_fit_width choices phase path types ss ks store runtime_types id :
 all (declaration_typed types) ss = true -> forall raw final,
 (List.In id (LoCircuit.LoCircuit.reg_ids ss) \/
 size(Store.acc id raw)=sizeof_fgtyp(TE.vtyp id types)) ->
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path ss ks store runtime_types raw=Some final ->
 size(Store.acc id final)=sizeof_fgtyp(TE.vtyp id types).
Proof.
 induction ss as [|st tail IH]; intros Check raw final Present Run.
 - injection Run as Equal. subst final. destruct Present as [Bad|Width]; [contradiction|exact Width].
 - move/andP:Check=>[Head Tail].
   destruct st; try (exact(IH Tail raw final Present Run)).
   cbn [declaration_typed] in Head. move/eqP:Head=>Head.
   cbn [LoFormalCircuit.LoFormalCircuit.reset_and_fit] in Run.
   case Clock:(Store.acc (clock f) store != [::true]) in Run; first discriminate.
   set value := match reset f with
    | NRst => Some(Store.acc(rid f)raw)
    | Rst cond body => if LoCircuit.LoCircuit.ready cond ks && LoCircuit.LoCircuit.ready body ks then
      match LoFormalExpr.LoFormalExpr.formal_value choices phase path
       (LoFormalExpr.LoFormalExpr.RegisterResetCondition(rid f))cond store runtime_types with
      | Some word => if is_zero word then Some(Store.acc(rid f)raw) else
       LoFormalExpr.LoFormalExpr.formal_value choices phase path
        (LoFormalExpr.LoFormalExpr.RegisterResetValue(rid f))body store runtime_types
      | None => None end else None end in Run.
   destruct value as [word|] eqn:Value in Run; last discriminate.
   apply (IH Tail (Store.upd (rid f) (LoCircuit.LoCircuit.fit(type f)word)raw) final); last exact Run.
   case Same:(id == rid f).
   + right. move/eqP:Same=>Same. subst id.
     rewrite Store.acc_upd_eq; last reflexivity.
     rewrite KnownStoreWidths.KnownStoreWidths.fit_width Head. reflexivity.
   + have Different:id != rid f by rewrite Same.
     destruct Present as [Member|Width].
     * cbn [LoCircuit.LoCircuit.reg_ids] in Member.
       destruct Member as [Equal|Member].
       -- subst id. rewrite eqxx in Same. discriminate Same.
       -- left. exact Member.
     * right. rewrite(Store.acc_upd_neq Different). exact Width.
Qed.
Theorem actual_reset_fit_registers_typed choices phase path ks store types raw final :
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path NutCoreModel.lo_module_0_stmts ks store types raw=Some final ->
 registers_typed final.
Proof.
 intros Run r Member.
 have Typ:TE.vtyp(rid r)CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types=type r.
 { have Fact:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_declarations_typed Member.
   exact(elimT eqP Fact). }
 rewrite -Typ. apply(reset_fit_width choices phase path
  CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
  NutCoreModel.lo_module_0_stmts ks store types(rid r)actual_declarations_typed raw final);last exact Run.
 left. unfold LoCircuit.LoCircuit.reg_ids. apply List.in_concat.
 exists [::rid r]. split; last by left.
 apply List.in_map_iff. exists(@Sreg VarOrder.T r). split;[reflexivity|exact Member].
Qed.
Print Assumptions actual_reset_fit_registers_typed.
End CSRReplayRegisterWidths.
