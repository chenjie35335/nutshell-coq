From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require NutCoreModel TypeFlowCertificates X0ConnectionEquations CSRReplayMemoryControlTypes CSRReplayClockTreeBindings.
Module CSRReplayClockTreeValues.
Lemma ordered_high rows : forall known store,
 CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.ordered rows known = true ->
 (forall id, List.In id known -> Store.acc id store = [::true]) ->
 (forall row, List.In row rows -> Store.acc (CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.source row) store = [::true] -> Store.acc (CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.sink row) store = [::true]) ->
 forall row, List.In row rows -> Store.acc (CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.sink row) store = [::true].
Proof.
 induction rows as [|head tail IH]; intros known store Order High Edges row Member; first contradiction.
 move/andP:Order=>[Parent Tail].
 have ParentHigh:=High _ (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Parent).
 have HeadHigh:=Edges head (or_introl Logic.eq_refl) ParentHigh.
 destruct Member as [Equal|Member]; first (subst row; exact HeadHigh).
 apply (IH (CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.sink head::known) store Tail); last exact Member.
 - intros id [Equal|KnownMember]; first (subst id; exact HeadHigh). exact (High id KnownMember).
 - intros edge InTail. apply Edges. right. exact InTail.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.rows CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_clocks_high choices phase path types store :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types types ->
 (forall sink body, List.In (@Sfcnct VarOrder.T sink body) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) -> X0ConnectionEquations.X0ConnectionEquations.final_connection_equation choices phase path types store sink body) ->
 Store.acc 60%num store = [::true] ->
 forall r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts -> Store.acc (clock r) store = [::true].
Proof.
 intros Types Equations Input r Member.
 have RowsHigh : forall row, List.In row CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.rows -> Store.acc (CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.sink row) store = [::true].
 { apply (ordered_high _ [::60%num] store CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.actual_ordered).
   - intros id [Equal|Impossible]; last contradiction. subst id. exact Input.
   - intros row InRows ParentHigh.
     have [Pending Found]:=CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.actual_clock_row row InRows.
     have Typ:=Types _ _ Found.
     have [word [Value Equal]]:=Equations _ _ Pending.
     cbn [LoFormalExpr.LoFormalExpr.formal_value] in Value.
     injection Value as Word. subst word.
     rewrite Equal Typ ParentHigh. reflexivity. }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.actual_register_clock_inventory Member.
 change ((clock r \in CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.clock_ids) = true) in Check.
 have InClocks:=LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Check.
 unfold CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.clock_ids in InClocks.
 destruct InClocks as [Equal|InRows]; first (rewrite <- Equal; exact Input).
 apply List.in_map_iff in InRows. destruct InRows as [row [Equal InRows]]. rewrite <- Equal. exact (RowsHigh row InRows).
Qed.
Print Assumptions actual_clocks_high.
End CSRReplayClockTreeValues.
