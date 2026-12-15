From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require NutCoreModel KnownStoreWidths CSRReplayRegisterWidths CSRReplayPreviousInitialization CSRReplayMemoryControlTypes.
Module CSRReplayRegisterSeed.
Lemma previous_initialization_typed choices phase path input_types types previous ss :
 all (CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.synchronous_statement input_types) ss=true ->
 all (CSRReplayRegisterWidths.CSRReplayRegisterWidths.declaration_typed types) ss=true ->
 (forall r,List.In (@Sreg VarOrder.T r)ss ->
 size(Store.acc(rid r)(LoCircuit.LoCircuit.next_registers previous))=sizeof_fgtyp(type r)) ->
 forall known store regs final final_regs,
 KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path ss (Some previous) input_types store regs=Some(final,final_regs) ->
 KnownStoreWidths.KnownStoreWidths.typed_known types (LoCircuit.LoCircuit.reg_ids ss++known) final.
Proof.
 induction ss as [|st tail IH]; intros Synchronous Declarations Previous known store regs final final_regs Typed Run.
 - injection Run as Equal Regs. subst final. exact Typed.
 - move/andP:Synchronous=>[SyncHead SyncTail].
   move/andP:Declarations=>[DeclHead DeclTail].
   have PrevTail:forall r,List.In (@Sreg VarOrder.T r)tail ->size(Store.acc(rid r)(LoCircuit.LoCircuit.next_registers previous))=sizeof_fgtyp(type r).
   { intros r Member. apply Previous. by right. }
   destruct st; try(exact(IH SyncTail DeclTail PrevTail known store regs final final_regs Typed Run)).
   cbn [CSRReplayRegisterWidths.CSRReplayRegisterWidths.declaration_typed] in DeclHead.
   move/eqP:DeclHead=>DeclHead.
   have Width:size(Store.acc(rid f)(LoCircuit.LoCircuit.next_registers previous))=sizeof_fgtyp(TE.vtyp(rid f)types).
   { rewrite DeclHead. apply Previous. by left. }
   have NextTyped:=KnownStoreWidths.KnownStoreWidths.update_known types known store(rid f)(Store.acc(rid f)(LoCircuit.LoCircuit.next_registers previous))Typed Width.
   have Reduced:LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase path tail(Some previous)input_types
    (Store.upd(rid f)(Store.acc(rid f)(LoCircuit.LoCircuit.next_registers previous))store)
    (Store.upd(rid f)(Store.acc(rid f)(LoCircuit.LoCircuit.next_registers previous))regs)=Some(final,final_regs).
   { cbn [LoFormalCircuit.LoFormalCircuit.initialize_regs] in Run.
     cbn [CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.synchronous_statement] in SyncHead.
     destruct(LoCircuit.LoCircuit.initialization_reset f)as[|cond body]eqn:Reset;first exact Run.
     move/andP:SyncHead=>[Ready TypCheck].
     case Typ:(LoFirrtl.type_of_fexpr cond input_types)=>[width|width|width|width||||]in TypCheck;try discriminate.
     destruct width as[|[|width]];try discriminate.
     rewrite Ready Typ in Run. exact Run. }
   have Result:=IH SyncTail DeclTail PrevTail(rid f::known)_ _ final final_regs NextTyped Reduced.
   intros id Member. apply Result. apply List.in_app_iff.
   cbn [LoCircuit.LoCircuit.reg_ids] in Member.
   destruct Member as[Equal|Member].
   + right. by left.
   + apply List.in_app_iff in Member. destruct Member as[InTail|InKnown].
     * left. exact InTail.
     * right. by right.
Qed.
Theorem actual_previous_seed_typed choices phase previous known store :
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed(LoCircuit.LoCircuit.next_registers previous) ->
 KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types known store ->
 exists final regs,
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase[::]NutCoreModel.lo_module_0_stmts(Some previous)
 CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types store Store.empty=Some(final,regs) /\
 KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
 (LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts++known)final.
Proof.
 intros Previous Typed.
 have[final[regs Run]]:=CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.previous_initialization_total choices phase[::]
  CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types NutCoreModel.lo_module_0_stmts previous
  CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.actual_synchronous_initializations store Store.empty.
 exists final,regs. split;first exact Run.
 exact(previous_initialization_typed choices phase[::]CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types
  CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types previous NutCoreModel.lo_module_0_stmts
  CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.actual_synchronous_initializations
  CSRReplayRegisterWidths.CSRReplayRegisterWidths.actual_declarations_typed Previous known store Store.empty final regs Typed Run).
Qed.
Print Assumptions actual_previous_seed_typed.
End CSRReplayRegisterSeed.
