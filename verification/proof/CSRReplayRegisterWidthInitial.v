From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel KnownStoreWidths CSRReplayRegisterWidths CSRReplayMemoryControlTypes.
Module CSRReplayRegisterWidthInitial.
Lemma initial_width choices phase path input_types types ss id :
 all(CSRReplayRegisterWidths.CSRReplayRegisterWidths.declaration_typed types)ss=true ->
 forall store regs final final_regs,
 (List.In id(LoCircuit.LoCircuit.reg_ids ss) \/size(Store.acc id regs)=sizeof_fgtyp(TE.vtyp id types)) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path ss None input_types store regs=Some(final,final_regs) ->
 size(Store.acc id final_regs)=sizeof_fgtyp(TE.vtyp id types).
Proof.
 induction ss as[|st tail IH];intros Check store regs final final_regs Present Run.
 - injection Run as Equal Regs. subst final_regs. destruct Present as[Bad|Width];[contradiction|exact Width].
 - move/andP:Check=>[Head Tail].
   destruct st;try(exact(IH Tail store regs final final_regs Present Run)).
   cbn[CSRReplayRegisterWidths.CSRReplayRegisterWidths.declaration_typed]in Head. move/eqP:Head=>Head.
   cbn[LoFormalCircuit.LoFormalCircuit.initialize_regs]in Run.
   match type of Run with
   | (match ?ov with Some _ => _ | None => _ end)=_ =>
     remember ov as value eqn:Value in Run
   end.
   have ValueWidth:forall word,value=Some word ->size word=sizeof_fgtyp(type f).
   { intros word At. rewrite Value in At.
     destruct(LoCircuit.LoCircuit.initialization_reset f)as[|condition body].
     - injection At as Equal. subst word. unfold LoCircuit.LoCircuit.zeros_of. exact(size_zeros _).
     - case Ready: (LoCircuit.LoCircuit.ready body(map fst(TE.elements input_types)) && LoCircuit.LoCircuit.ready condition(map fst(TE.elements input_types)) &&
       match LoFirrtl.type_of_fexpr condition input_types with Fuint 1 | Fasyncreset=>true | _=>false end)in At;last discriminate.
       case ResetValue:(LoFormalExpr.LoFormalExpr.formal_value choices phase path(LoFormalExpr.LoFormalExpr.RegisterResetValue(rid f))body store input_types)=>[bits|]in At;last discriminate.
       injection At as Equal. subst word. exact(KnownStoreWidths.KnownStoreWidths.fit_width _ _). }
   destruct value as[word|];last discriminate Run.
   apply(IH Tail(Store.upd(rid f)word store)(Store.upd(rid f)word regs)final final_regs);last exact Run.
   case Same:(id == rid f).
   + right. move/eqP:Same=>Same. subst id. rewrite Store.acc_upd_eq;last reflexivity.
     rewrite Head. exact(ValueWidth word Logic.eq_refl).
   + have Different:id != rid f by rewrite Same.
     destruct Present as[Member|Width].
     * cbn[LoCircuit.LoCircuit.reg_ids]in Member. destruct Member as[Equal|Member].
       -- subst id. rewrite eqxx in Same. discriminate Same.
       -- left. exact Member.
     * right. rewrite(Store.acc_upd_neq Different). exact Width.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_initial_registers_typed choices phase path input_types store regs final final_regs :
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path NutCoreModel.lo_module_0_stmts None input_types store regs=Some(final,final_regs) ->
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed final_regs.
Proof.
 intros Run r Member.
 have Typ:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRReplayRegisterWidths.CSRReplayRegisterWidths.actual_declarations_typed Member.
 cbn[CSRReplayRegisterWidths.CSRReplayRegisterWidths.declaration_typed]in Typ. move/eqP:Typ=>Typ.
 rewrite -Typ. apply(initial_width choices phase path input_types CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types NutCoreModel.lo_module_0_stmts(rid r)
  CSRReplayRegisterWidths.CSRReplayRegisterWidths.actual_declarations_typed store regs final final_regs);last exact Run.
 left. unfold LoCircuit.LoCircuit.reg_ids. apply List.in_concat. exists[::rid r]. split;last by left.
 apply List.in_map_iff. exists(@Sreg VarOrder.T r). split;[reflexivity|exact Member].
Qed.
Print Assumptions actual_initial_registers_typed.
End CSRReplayRegisterWidthInitial.
