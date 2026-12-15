From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane.
From NutProof Require ParameterizedRFTransitionCone.
From NutProof Require ReferenceEventLocalEffects.
From NutProof Require ReferenceMTrapCSRBindings.
From NutProof Require IMCExceptionReferenceBindings.

Module IMCExceptionReferenceEvent.
Import IMCExceptionReferenceBindings.IMCExceptionReferenceBindings.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

Lemma seq_In {A:eqType} (x:A) (xs:seq A) : x \in xs -> List.In x xs.
Proof.
 elim: xs=>[|a tail IH]; first by [].
 rewrite in_cons. move/orP=>[/eqP E|H]; first by subst a; left.
 right. exact (IH H).
Qed.
Lemma member i : i < size statements ->
 List.In (nth (@Sskip VarOrder.T) statements i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Bound. apply pending. exact (nth_list_member _ _ _ _ Bound). Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation active := (ReferenceEventLocalEffects.ReferenceEventLocalEffects.active view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Local Notation typed := (node_type view).

Lemma mux i dst guard a b :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst
    (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 a \in targets -> b \in targets ->
 Store.acc dst wires = low 64 (if is_zero (Store.acc guard wires) then Store.acc b wires else Store.acc a wires).
Proof.
 move=>Bound Entry /seq_In Left /seq_In Right.
 have In:=member i Bound. rewrite Entry in In.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (typed a Left) (typed b Right) !zext0 in Value.
 rewrite Value. case:(is_zero (Store.acc guard wires)); apply fit_uint_low.
Qed.
Lemma alias i dst src :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst (@Eref VarOrder.T src) ->
 src \in targets -> Store.acc dst wires = low 64 (Store.acc src wires).
Proof.
 move=>Bound Entry /seq_In Typed.
 have In:=member i Bound. rewrite Entry in In.
 rewrite (ReferenceEventLocalEffects.ReferenceEventLocalEffects.node_ref view dst src 64
   (typed src Typed) (at_node _ _ In)). exact (fit_uint_low 64 _).
Qed.
Lemma wire i dst src :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Sfcnct VarOrder.T dst (@Eref VarOrder.T src) ->
 (dst,Fuint 64) \in fields -> Store.acc dst wires = low 64 (Store.acc src wires).
Proof.
 move=>Bound Entry /seq_In Typed.
 have In:=member i Bound. rewrite Entry in In.
 rewrite (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view dst src 64 In
   (field_type view _ _ Typed)). exact (fit_uint_low 64 _).
Qed.
Theorem event_pc :
 Store.acc 8909%num wires = if active then low 64 (Store.acc 14718%num wires) else zeros 64.
Proof.
 have In:List.In lo_module_0_stmt_51599 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact (member 1 Logic.eq_refl).
 unfold lo_module_0_stmt_51599 in In.
 have [_ Zero]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
 change (Store.acc 14616%num wires=zeros 64) in Zero.
 rewrite (wire 25 8909%num 9917%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 23 9917%num 10165%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias 7 10165%num 14508%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 5 14508%num 9772%num 14617%num 14616%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 3 14617%num 14810%num 14718%num 14616%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         Zero.
 unfold ReferenceEventLocalEffects.ReferenceEventLocalEffects.active.
 case:(is_zero (Store.acc 9772%num wires)); case:(is_zero (Store.acc 14810%num wires));
 cbn [negb andb]; repeat rewrite (low_low _ (leqnn 64)); reflexivity.
Qed.

(* The checker observes the selected next CSR, including delegated traps. *)
Theorem event_cause :
 Store.acc 8912%num wires = if active then
   (if is_zero (Store.acc 14872%num wires) then Store.acc 8984%num wires else Store.acc 8969%num wires)
   else zeros 64.
Proof.
 have In:List.In lo_module_0_stmt_51597 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
   by exact (member 2 Logic.eq_refl).
 unfold lo_module_0_stmt_51597 in In.
 have [_ Zero]:=node_legacy _ _ _ _ _ _ _ (at_node _ _ In) Logic.eq_refl.
 change (Store.acc 14618%num wires=zeros 64) in Zero.
 rewrite (wire 26 8912%num 9918%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 24 9918%num 10166%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias 8 10166%num 14509%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 6 14509%num 9772%num 14619%num 14618%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 4 14619%num 14810%num 14820%num 14618%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 9 14820%num 14872%num 10186%num 10190%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 28 8984%num 9818%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 27 9818%num 10190%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 30 8969%num 9810%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire 29 9810%num 10186%num Logic.eq_refl Logic.eq_refl Logic.eq_refl) Zero.
 unfold ReferenceEventLocalEffects.ReferenceEventLocalEffects.active.
 case:(is_zero (Store.acc 9772%num wires)); case:(is_zero (Store.acc 14810%num wires)); case:(is_zero (Store.acc 14872%num wires));
 cbn [negb andb]; repeat rewrite (low_low _ (leqnn 64)); reflexivity.
Qed.
End Actual.
Print Assumptions event_pc.
Print Assumptions event_cause.
End IMCExceptionReferenceEvent.

Module IMCExceptionReferenceMachine.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.
Import IMCExceptionReferenceEvent.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Ltac bound := apply ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending;
 cbn [ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.statements List.In]; tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation saved := (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Local Notation active := (ReferenceEventLocalEffects.ReferenceEventLocalEffects.active view).
Local Notation at_node := (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view).
Local Notation te := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Lemma seed_type k : TE.vtyp (seed k) te=Fuint 64.
Proof.
 destruct k; cbn [seed].
 - have A:=proj1 (at_node 10134%num (@Econst VarOrder.T (Fuint 64) (zeros 64)) ltac:(bound)).
   have B:=proj1 (at_node 9821%num (@Eref VarOrder.T 10134%num) ltac:(bound)).
   exact (Logic.eq_trans B A).
 - have A:=proj1 (at_node 10133%num (@Econst VarOrder.T (Fuint 64) (zeros 64)) ltac:(bound)).
   have B:=proj1 (at_node 9819%num (@Eref VarOrder.T 10133%num) ltac:(bound)).
   exact (Logic.eq_trans B A).
Qed.

(* For either register this also applies to ordinary, stopped or delegated steps. *)
Theorem next_output k :
 is_zero (Store.acc 8902%num wires)=true -> Store.acc (reg k) saved = Store.acc (output k) wires.
Proof.
 move=>Reset.
 have [word [Value Saved]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   (reg k) 64 8903%num (decl_prefix k) (decl_suffix k) (drive_prefix k) (drive_suffix k)
   (driver k) (decl_split k) (drive_split k) (is_reg k) (decl_before k) (decl_after k) (drive_after k).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (driver k) choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody (reg k)) (ActualRegisterLane.ActualRegisterLane.lane_store view)
   te ltac:(destruct k; reflexivity)) in Value.
 injection Value as Same. rewrite -Same in Saved.
 have Alias : TE.vtyp (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias k) te=Fuint 64.
 { apply (IMCExceptionReferenceBindings.IMCExceptionReferenceBindings.field_type view). apply seq_In. destruct k; reflexivity. }
 unfold driver in Saved.
 rewrite (value_mux64 (@Eref VarOrder.T 8902%num) (@Eref VarOrder.T (seed k))
          (@Eref VarOrder.T (ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias k))
          (ActualRegisterLane.ActualRegisterLane.lane_store view) te (seed_type k) Alias) !value_ref Reset fit_uint_low in Saved.
 rewrite Saved. destruct k; cbn [output ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.alias].
 - symmetry. exact (wire view 32 8987%num 9820%num Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 - symmetry. exact (wire view 28 8984%num 9818%num Logic.eq_refl Logic.eq_refl Logic.eq_refl).
Qed.

Theorem machine_epc :
 is_zero (Store.acc 9772%num wires)=false -> is_zero (Store.acc 14810%num wires)=false ->
 is_zero (Store.acc 14872%num wires)=true -> is_zero (Store.acc 14904%num wires)=false ->
 Store.acc 8987%num wires = low 64 (Store.acc 14718%num wires).
Proof.
 move=>Valid Trap Machine RV64.
 rewrite (wire view 32 8987%num 9820%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (wire view 31 9820%num 10191%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (alias view 11 10191%num 20889%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux view 17 20889%num 9772%num 20890%num 15952%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Valid
         (mux view 18 20890%num 14810%num 20892%num 20891%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Trap
         (mux view 19 20892%num 14872%num 20891%num 20893%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Machine
         (mux view 20 20893%num 14895%num 14718%num 20894%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux view 21 20894%num 14904%num 14718%num 20891%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) RV64.
 case:(is_zero (Store.acc 14895%num wires)); by rewrite !(low_low _ (leqnn 64)).
Qed.

(* 14718 is the existing ReferenceArchitecturalPCStep.actual_pc alias.
   No assumption on the value of the trap target is needed here. *)
Theorem machine_entry :
 is_zero (Store.acc 8902%num wires)=true -> is_zero (Store.acc 9772%num wires)=false ->
 is_zero (Store.acc 14810%num wires)=false -> is_zero (Store.acc 14872%num wires)=true ->
 is_zero (Store.acc 14904%num wires)=false ->
 Store.acc 8918%num wires=[::true] /\
 Store.acc 8909%num wires=low 64 (Store.acc 14718%num wires) /\
 Store.acc 9669%num saved=Store.acc 8909%num wires /\ Store.acc 9667%num saved=Store.acc 8912%num wires.
Proof.
 move=> Reset Valid Trap Machine RV64.
 have Act:active=true by rewrite /ReferenceEventLocalEffects.ReferenceEventLocalEffects.active Valid Trap.
 have EPC:=next_output K.MEPC Reset. have Cause:=next_output K.MCause Reset.
 cbn [reg output] in EPC,Cause.
 rewrite (ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_valid view)
         (event_pc view) (event_cause view) Act Machine EPC Cause
         (machine_epc Valid Trap Machine RV64).
 by repeat split.
Qed.
End Actual.
Print Assumptions next_output.
Print Assumptions machine_epc.
Print Assumptions machine_entry.
End IMCExceptionReferenceMachine.
