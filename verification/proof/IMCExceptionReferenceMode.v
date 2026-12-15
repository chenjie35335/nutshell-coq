From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane NutCoreValidIfEdgeTypes RFInitializationBase.
From NutProof Require IMCExceptionReferenceModeBindings.
Module IMCExceptionReferenceMode.
Import IMCExceptionReferenceModeBindings.IMCExceptionReferenceModeBindings.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition fields : seq (VarOrder.T*fgtyp) := [::(9625%num,Fuint 2);(9626%num,Fuint 2);(9776%num,Fuint 2);(9777%num,Fuint 2);(10169%num,Fuint 2);(10112%num,Fuint 2);(14548%num,Fuint 2);(14668%num,Fuint 2);(14667%num,Fuint 2);(14818%num,Fuint 2);(14817%num,Fuint 2);(14879%num,Fuint 2);(14900%num,Fuint 2);(20878%num,Fuint 2);(20877%num,Fuint 2);(21075%num,Fuint 2);(14880%num,Fuint 1);(20886%num,Fuint 2);(21083%num,Fuint 2)].
Definition result := propagate_node_types nodes NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Definition checked := match result with
 | Some table=>all (fun f=>TE.find f.1 table==Some f.2) fields
 | None=>false end.
Lemma certificate : checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts nodes LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids
 TE.vtyp NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table.
Ltac member := apply pending;cbn[statements nodes cat List.app List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Local Notation env := (ActualFlatEdgeView.ActualFlatEdgeView.view_types view).
Local Notation nextregs := (LoCircuit.LoCircuit.next_registers
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Lemma equations : List.Forall (type_node_equation env) nodes.
Proof.
 apply List.Forall_forall. move=>st In.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 have P:List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply pending. apply List.in_or_app. left. exact In. }
 destruct st;try discriminate. exact(proj1(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ P)).
Qed.
Lemma field_type_general id w : (id,Fuint w) \in fields -> TE.vtyp id env=Fuint w.
Proof.
 move=>Member. have Check:=certificate. unfold checked in Check.
 case Run:result=>[table|] in Check;last discriminate.
 unfold result in Run.
 have Agree:=propagated_types_agree nodes env equations
   NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.initial_table table
   (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_initial_agreement view) Run.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ (id,Fuint w) Check.
 apply Agree. apply/eqP. apply Found.
 move:Member. clear. elim: fields=>[|a tail IH];first by [].
 rewrite in_cons. move/orP=>[/eqP E|H];first by subst a;left.
 right. exact(IH H).
Qed.
Lemma field_type id : (id,Fuint 2) \in fields -> TE.vtyp id env=Fuint 2.
Proof. exact(field_type_general id 2). Qed.
Lemma mux dst guard a b :
 List.In (@Snode VarOrder.T dst (@Emux VarOrder.T (@Eref VarOrder.T guard)
   (@Eref VarOrder.T a) (@Eref VarOrder.T b))) statements ->
 (a,Fuint 2) \in fields -> (b,Fuint 2) \in fields ->
 Store.acc dst wires=low 2 (if is_zero (Store.acc guard wires)
   then Store.acc b wires else Store.acc a wires).
Proof.
 move=>In A B.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In)) Logic.eq_refl.
 rewrite value_mux !value_ref in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (field_type _ A) (field_type _ B) Nat.max_id maxnn subnn !zext0 in Value.
 rewrite Value. case:(is_zero (Store.acc guard wires));apply fit_uint_low.
Qed.
Lemma alias dst src :
 List.In (@Snode VarOrder.T dst (@Eref VarOrder.T src)) statements ->
 (src,Fuint 2) \in fields -> Store.acc dst wires=low 2 (Store.acc src wires).
Proof.
 move=>In Typ.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (pending _ In)) Logic.eq_refl.
 change (Store.acc dst wires=LoCircuit.LoCircuit.fit (TE.vtyp src env) (Store.acc src wires)) in Value.
 by rewrite Value (field_type _ Typ) fit_uint_low.
Qed.
Theorem current_mode : Store.acc 9626%num wires=low 2 (Store.acc 9625%num wires).
Proof.
 rewrite (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9626%num 9625%num 2
   ltac:(member) (field_type 9626%num Logic.eq_refl)). exact(fit_uint_low _ _).
Qed.
Lemma machine_event : is_zero (Store.acc 14872%num wires)=true ->
 Store.acc 14818%num wires=from_nat 2 3.
Proof.
 move=>Machine.
 have [_ V0]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14900%num
   (@Emux VarOrder.T (@Eref VarOrder.T 14904%num)
   (@Econst VarOrder.T (Fuint 2) [::true;true])
   (@Econst VarOrder.T (Fuint 2) [::true;true])) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V0.
 cbn[LoFirrtl.type_of_fexpr] in V0.
 have Const0:Store.acc 14900%num wires=from_nat 2 3.
 { rewrite V0. case:(is_zero (Store.acc 14904%num wires));reflexivity. }
 have [_ V1]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14879%num
   (@Emux VarOrder.T (@Eref VarOrder.T 14895%num)
   (@Econst VarOrder.T (Fuint 2) [::true;true]) (@Eref VarOrder.T 14900%num))
   ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V1.
 cbn[LoFirrtl.type_of_fexpr] in V1.
 rewrite (field_type 14900%num Logic.eq_refl) Const0 in V1.
 have Const1:Store.acc 14879%num wires=from_nat 2 3.
 { rewrite V1. case:(is_zero (Store.acc 14895%num wires));reflexivity. }
 have [_ V2]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14818%num
   (@Emux VarOrder.T (@Eref VarOrder.T 14872%num)
    (@Eref VarOrder.T 14880%num) (@Eref VarOrder.T 14879%num)) ltac:(member)) Logic.eq_refl.
 rewrite value_mux !value_ref Machine in V2.
 cbn[LoFirrtl.type_of_fexpr] in V2.
 rewrite (field_type_general 14880%num 1 Logic.eq_refl)
   (field_type 14879%num Logic.eq_refl) Const1 in V2.
 exact V2.
Qed.
Lemma normal_mode : is_zero (Store.acc 20870%num wires)=true ->
 is_zero (Store.acc 21070%num wires)=true ->
 Store.acc 14817%num wires=low 2 (Store.acc 9625%num wires).
Proof.
 move=>Ret0 Ret1.
 rewrite (mux 14817%num 20870%num 20878%num 20877%num
   ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl Logic.eq_refl) Ret0
   (mux 20877%num 21070%num 21075%num 14667%num
   ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl Logic.eq_refl) Ret1
   (alias 14667%num 9626%num ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl)
   current_mode !(low_low _ (leqnn 2)).
 reflexivity.
Qed.
Lemma reset_value : Store.acc 9777%num wires=from_nat 2 3.
Proof.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
   (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10112%num
   (@Econst VarOrder.T (Fuint 2) [::true;true]) ltac:(member)) Logic.eq_refl.
 change (Store.acc 10112%num wires=from_nat 2 3) in Value.
 rewrite (alias 9777%num 10112%num ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl) Value.
 reflexivity.
Qed.
Lemma next_value : Store.acc 9625%num nextregs=
 if is_zero (Store.acc 8902%num wires) then low 2 (Store.acc 9776%num wires) else from_nat 2 3.
Proof.
 have [word [Value Next]]:=ActualRegisterLane.ActualRegisterLane.lane_driver_value view
   9625%num 2 8903%num mode_decl_prefix mode_decl_suffix mode_drive_prefix mode_drive_suffix
   mode_driver_body mode_decl_split mode_drive_split mode_is_reg mode_decl_before mode_decl_after mode_drive_after.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value mode_driver_body choices phase [::]
   (LoFormalExpr.LoFormalExpr.ConnectionBody 9625%num) wires env Logic.eq_refl) in Value.
 injection Value as Same. rewrite -Same in Next.
 unfold mode_driver_body in Next. rewrite value_mux !value_ref in Next.
 cbn[LoFirrtl.type_of_fexpr] in Next.
 rewrite (field_type 9777%num Logic.eq_refl) (field_type 9776%num Logic.eq_refl)
   ?Nat.max_id ?maxnn ?subnn !zext0 in Next.
 rewrite Next reset_value.
 case:(is_zero (Store.acc 8902%num wires)).
 - exact(fit_uint_low 2 _).
 - reflexivity.
Qed.
(* Local transition: caller obligations concern only the arm actually used.
   There is no exclusion of exceptions or restriction on the old register. *)
Theorem next_policy :
 (is_zero (Store.acc 8902%num wires)=true -> is_zero (Store.acc 9772%num wires)=false ->
   is_zero (Store.acc 14810%num wires)=true ->
   is_zero (Store.acc 20870%num wires)=true /\ is_zero (Store.acc 21070%num wires)=true) ->
 (is_zero (Store.acc 8902%num wires)=true -> is_zero (Store.acc 9772%num wires)=false ->
   is_zero (Store.acc 14810%num wires)=false -> is_zero (Store.acc 14872%num wires)=true) ->
 Store.acc 9625%num nextregs=
 if is_zero (Store.acc 8902%num wires) then
   if is_zero (Store.acc 9772%num wires) then low 2 (Store.acc 9625%num wires)
   else if is_zero (Store.acc 14810%num wires) then low 2 (Store.acc 9625%num wires)
   else from_nat 2 3
 else from_nat 2 3.
Proof.
 move=>NoReturns Machine.
 rewrite next_value. case Reset:(is_zero (Store.acc 8902%num wires));last reflexivity.
 rewrite (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9776%num 10169%num 2
   ltac:(member) (field_type 9776%num Logic.eq_refl)) fit_uint_low
   (alias 10169%num 14548%num ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl)
   (mux 14548%num 9772%num 14668%num 14667%num
   ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl Logic.eq_refl).
 case Valid:(is_zero (Store.acc 9772%num wires)).
 - by rewrite (alias 14667%num 9626%num ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl)
     current_mode !(low_low _ (leqnn 2)).
 - rewrite (mux 14668%num 14810%num 14818%num 14817%num
     ltac:(cbn[statements nodes cat List.app List.In];tauto) Logic.eq_refl Logic.eq_refl).
   case Event:(is_zero (Store.acc 14810%num wires)).
   + have [Ret0 Ret1]:=NoReturns Reset Valid Event.
     by rewrite (normal_mode Ret0 Ret1) !(low_low _ (leqnn 2)).
   + by rewrite (machine_event (Machine Reset Valid Event)).
Qed.
End Actual.
Lemma adjacent choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc 9625%num (ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 Store.acc 9625%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)).
Proof.
 exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 9625%num 2 8903%num
   mode_decl_prefix mode_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)
   (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) mode_decl_split mode_decl_after mode_pending_frame).
Qed.
Lemma first_value choices reset_inputs initial phase inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_inputs true=Some initial ->
 Store.acc 9625%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 2.
Proof.
 move=>Init.
 have [state [Root [_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
   choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] reset_inputs initial
   lo_module_0_ports lo_module_0_stmts 9625%num 2 8903%num mode_decl_prefix mode_decl_suffix
   Logic.eq_refl mode_decl_split mode_decl_after mode_pending_frame Init.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view 9625%num 2 8903%num
   mode_decl_prefix mode_decl_suffix state Root mode_decl_split mode_decl_after mode_pending_frame.
 by rewrite Carry Next.
Qed.
Print Assumptions current_mode.
Print Assumptions next_policy.
Print Assumptions adjacent.
Print Assumptions first_value.
End IMCExceptionReferenceMode.
