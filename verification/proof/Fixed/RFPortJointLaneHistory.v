From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import DUTAdd64Cone RFPortArithmetic RFPortLocalStep.

From NutFixed Require Import RFPortWriteback RFPortStorage CSRPortCursorBase
 RFPortProduct RFPortJoint CheckerRowsExact CSRPortLog.
Module RFJointWriteOrigin.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep RFWriteback.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes.
(* The Evalidif arm is an actual unspecified value for codes 5,6,7.
   Keep it rather than assigning zero or banning an encoding. *)
Inductive missing:=U5|U6|U7.
Definition spare (m:missing):=match m with U5=>5|U6=>6|U7=>7 end.
Lemma late_92685 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92703 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8262%num) te = Fuint 64 ->
 TE.vtyp (9632%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (spare l) ->
 Store.acc (9631%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (9632%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9632%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma late_92686 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92704 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8261%num) te = Fuint 64 ->
 TE.vtyp (9631%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (spare l) ->
 Store.acc (9630%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (9631%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9631%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma late_92687 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92705 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8260%num) te = Fuint 64 ->
 TE.vtyp (9630%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (spare l) ->
 Store.acc (9629%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (9630%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9630%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma late_92688 l choices phase path te store :
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92706 ->
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8259%num) te = Fuint 64 ->
 TE.vtyp (9629%num) te = Fuint 64 ->
 Store.acc (8279%num) store = from_nat 3 (spare l) ->
 Store.acc (9614%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (Store.acc (9629%num) store).
Proof.
 move=> [_ [word [Value Sink]]] SelectorType LeftType RightType Selected.
 destruct l.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
 - cbn [spare] in Selected |- *.
   cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
   rewrite SelectorType Selected LeftType RightType in Value.
   change (Some (zext 0 (Store.acc (9629%num) store)) = Some word) in Value.
   rewrite zext0 in Value. have Equal := Some_inj Value. subst word.
   cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Sink. by rewrite LeftType RightType in Sink.
Qed.
Lemma unselected l choices phase path te store :
 TE.vtyp (8279%num) te = Fuint 3 ->
 TE.vtyp (8263%num) te = Fuint 64 ->
 TE.vtyp (8262%num) te = Fuint 64 ->
 TE.vtyp (8261%num) te = Fuint 64 ->
 TE.vtyp (8260%num) te = Fuint 64 ->
 TE.vtyp (8259%num) te = Fuint 64 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92702 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92703 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92704 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92705 ->
 dut_add64_node_equation choices phase path te store lo_module_0_stmt_92706 ->
 Store.acc (8279%num) store = from_nat 3 (spare l) ->
 TE.vtyp (9614%num) te = Fuint 64 /\
 Store.acc (9614%num) store = firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9632%num) store).
Proof.
 move=> SelectorType L0 L1 L2 L3 L4 E0 E1 E2 E3 E4 Selected.
 have T0 := proj1 E0. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T0. rewrite L0 in T0.
 have T1 := proj1 E1. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T1. rewrite L1 T0 in T1.
 have T2 := proj1 E2. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T2. rewrite L2 T1 in T2.
 have T3 := proj1 E3. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T3. rewrite L3 T2 in T3.
 have T4 := proj1 E4. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite L4 T3 in T4.
 split; first exact T4.
 have V1 := late_92685 l choices phase path te store E1 SelectorType L1 T0 Selected.
 have V2 := late_92686 l choices phase path te store E2 SelectorType L2 T1 Selected.
 have V3 := late_92687 l choices phase path te store E3 SelectorType L3 T2 Selected.
 have V4 := late_92688 l choices phase path te store E4 SelectorType L4 T3 Selected.
 by rewrite V4 V3 V2 V1 !(P.fit_idempotent 64).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem unused l :
 Store.acc 8279%num s = from_nat 3 (spare l) ->
 Store.acc 8425%num s = C.fit (Fuint 64) (Store.acc (9632%num) s).
Proof.
 move=> Selected.
 have [T [A [B [D [E G]]]]] := checked_fields.
 have All := equations snap _ checked_nodes.
 have E0 := List.Forall_inv All. have H1 := List.Forall_inv_tail All.
 have E1 := List.Forall_inv H1. have H2 := List.Forall_inv_tail H1.
 have E2 := List.Forall_inv H2. have H3 := List.Forall_inv_tail H2.
 have E3 := List.Forall_inv H3. have H4 := List.Forall_inv_tail H3.
 have E4 := List.Forall_inv H4. have Alias := List.Forall_inv (List.Forall_inv_tail H4).
 have [Ty V] := unselected l choices phase [::] te s
   (wire snap _ _ T) (wire snap _ _ A) (wire snap _ _ B) (wire snap _ _ D)
   (wire snap _ _ E) (wire snap _ _ G) E0 E1 E2 E3 E4 Selected.
 have [_ Vo] := P.node_legacy choices phase [::] te s 9612%num (@Eref VarOrder.T 9614%num) Alias Logic.eq_refl.
 cbn [L.type_of_fexpr] in Vo. rewrite Ty P.value_ref V in Vo.
 rewrite (path_value snap _ _ _ _ checked_out) Vo.
 by rewrite !P.fit_idempotent.
Qed.

Lemma route:chain S.table S.base CheckerWiring.regs 3 8279%num 7484%num [::94172].
Proof. vm_compute. reflexivity. Qed.
Definition payload (x:Store.t) (tag:bits):=
 if tag==from_nat 3 0 then Store.acc (reg AluLane) x else
 if tag==from_nat 3 1 then Store.acc (reg LsuLane) x else
 if tag==from_nat 3 2 then Store.acc (reg MduLane) x else
 if tag==from_nat 3 3 then Store.acc (reg CsrLane) x else
 if tag==from_nat 3 4 then Store.acc (reg MouLane) x else Store.acc 9632%num x.
Definition port x:=C.fit (Fuint 64) (payload x (Store.acc 8279%num x)).
Lemma decoded a b c:Store.acc 8279%num s=[::a;b;c] ->Store.acc 8425%num s=port s.
Proof.
 move=> Tag. rewrite /port Tag.
 destruct a,b,c.
 - exact (unused U7 Tag).
 - exact (selected_data snap CsrLane Tag).
 - exact (unused U5 Tag).
 - exact (selected_data snap LsuLane Tag).
 - exact (unused U6 Tag).
 - exact (selected_data snap MduLane Tag).
 - exact (selected_data snap MouLane Tag).
 exact (selected_data snap AluLane Tag).
Qed.
Theorem actual:Store.acc 8425%num s=port s.
Proof.
 have W:size (Store.acc 8279%num s)=3 by rewrite (path_value snap _ _ _ _ route) P.fit_uint_low size_low.
 case E:(Store.acc 8279%num s)=>[|a [|b [|c [|d t]]]] in W;try discriminate.
 exact (decoded a b c E).
Qed.
End Runtime.
Definition physical e stores:=
 if latest (index e) stores is Some owner then port owner else zeros 64.
Lemma history choices initial path final stores e:
 logged choices initial path final stores ->source (latest (index e) stores)=physical e stores.
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
 pose x:=lane_store v.
 have D:Store.acc 8425%num x=port x:=actual (RFStorage.snapshot v).
 change (source (latest (index e) (x::prior))=physical e (x::prior)).
 rewrite /physical in IH |- *. cbn [latest].
 case:(is_zero (Store.acc 8544%num x));last reflexivity.
 case:(is_zero (Store.acc 8429%num x));first exact IH.
 case:(to_nat (Store.acc 8427%num x)==index e);last exact IH.
 rewrite /source D /port P.fit_idempotent. reflexivity.
Qed.
End RFJointWriteOrigin.

Module RFJointReadOrigin.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes writes.
(* Only committed reference writes cross an edge.  In the current
   observation the selected result is visible before the reset mux. *)
Definition event e s:=if RFLocalStep.selected e s is Some k then Some (k,s) else None.
Definition take_now e s old:=if event e s is Some p then Some p else old.
Fixpoint newest e (stores:seq Store.t):option (VarOrder.T*Store.t):=
 if stores is s::older then
    if is_zero (Store.acc 8544%num s) then take_now e s (newest e older) else None
 else None.
Definition value (ev:option (VarOrder.T*Store.t)):=
 if ev is Some (k,s) then low 64 (Store.acc k s) else zeros 64.
Definition current e s past:=value (take_now e s (newest e past)).
Lemma read e s past:
 low 64 (Store.acc (state_reg e) s)=value (newest e past) ->
 low 64 (Store.acc (reference_source e s) s)=current e s past.
Proof.
 move=> H. rewrite /current /take_now /event ref_select.
 case:(RFLocalStep.selected e s)=>[k|];first reflexivity. exact H.
Qed.
Lemma twice x:low 64 (low 64 x)=low 64 x.
Proof. by rewrite -!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. Qed.
Section Replay.
Variables (e:entry) (choices:F.invalid_choices) (initial:C.circuit_state) (input:C.sample).
Hypothesis In:List.In e lanes.
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial.
Lemma state path final stores:
 logged choices initial path final stores ->
 exists st,C.state_at [::] final=Some st /\
 low 64 (Store.acc (state_reg e) (C.next_registers st))=value (newest e stores) /\
 low 64 (Store.acc (reference_source e (C.current_values st)) (C.current_values st))=
   current e (C.current_values st) (behead stores).
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root].
 - have [r [H [Cur Next]]]:=RFStorage.initial e choices input initial In Init.
   exists r. split;first exact H. split.
   + rewrite Next. exact RFJoint.low_zero.
   apply read. rewrite Cur. exact RFJoint.low_zero.
 have [old [Old [Stored _]]]:=IH.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have H:=view_root v. rewrite Root in H. have Eq:=Some_inj H. subst st.
 pose x:=lane_store v.
 have Match:low 64 (Store.acc (reference_source e x) x)=current e x prior.
 { apply read. rewrite (RFStorage.carry v e _ In Old). exact Stored. }
 exists (view_state v). split;first exact Root. split;last exact Match.
 rewrite (RFStorage.transition v e In).
 change (low 64 (if is_zero (Store.acc 8544%num x) then
   if is_zero (Store.acc 10430%num x) then low 64 (Store.acc (reference_source e x) x)
   else low 64 (Store.acc (RFTrace.bank (index e)) x) else nseq 64 false)=value (newest e (x::prior))).
 have Off:Store.acc 10430%num x=[::false]:=CSRPortCursorBase.CSRPortCursorBase.no_sync (RFStorage.snapshot v).
 cbn [newest]. rewrite Off. case:(is_zero (Store.acc 8544%num x));last exact RFJoint.low_zero.
 change (low 64 (low 64 (Store.acc (reference_source e x) x))=current e x prior).
 rewrite twice. exact Match.
Qed.
End Replay.
End RFJointReadOrigin.

Module RFJointLaneHistory.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module lanes writes.
Local Notation phase:=LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition scope e choices inputs result:=forall state stores,
 C.state_at [::] (C.final_state result)=Some state ->
 actual_log choices inputs result stores ->
 enabled (target (path e)) choices (phase inputs) state ->
 RFJointWriteOrigin.physical e (behead stores)=
 RFJointReadOrigin.current e (C.current_values state) (behead stores).
Lemma delayed e choices start xs states stores:
 logged choices start xs states stores ->
 source (latest (index e) (behead stores))=RFJointWriteOrigin.physical e (behead stores).
Proof.
 move=> H. destruct H;first reflexivity.
 exact (RFJointWriteOrigin.history _ _ _ _ _ e H).
Qed.
Section Exact.
Variables (e:entry) (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Member:List.In e lanes.
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma equivalent:
 property (target (path e)) choices (phase inputs) (C.final_state result) <->scope e choices inputs result.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 have [observed [entries [Recorded [[base [Started D]] Values]]]]:=generated_observation _ _ _ Run.
 rewrite (S.root Snap) in Recorded. have SameSt:=Some_inj Recorded. subst observed.
 have [r [Root [_ Reference]]]:=RFJointReadOrigin.state e _ _ _ Member Started _ _ _ D.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst r.
 have [_ [_ [Port Size]]]:=RFEffect.facts e Member.
 have Route:=RFAssertions.routed e Member.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked Route.
 have [Left Right]:=routed_operands Snap (path e) Checked.
 have Row:List.In (target (path e)) rows.
 { rewrite -all_targets. apply List.in_map. exact Route. }
 have LW:size (Store.acc (lhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Left fit_uint_low size_low. }
 have RW:size (Store.acc (rhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Right fit_uint_low size_low. }
 have Idx:List.In (index e) (iota 1 31).
 { rewrite -ReferenceLayout.indices. exact (List.in_map index lanes e Member). }
 rewrite (CheckerRowsExact.CheckerRowsExact.property_iff Snap _ Row LW RW).
 have Eq:Store.acc (lhs (target (path e))) (C.current_values st)=RFJointWriteOrigin.physical e (behead entries).
 { rewrite Left Port Size (Values _ Idx) (fit_at_width _ _ (source_width _)).
   exact (delayed e _ _ _ _ _ D). }
 have Report:Store.acc (rhs (target (path e))) (C.current_values st)=
   RFJointReadOrigin.current e (C.current_values st) (behead entries).
 { rewrite Right Size (RFEffect.effect Snap e Member). exact Reference. }
 rewrite Eq Report.
 split.
 - move=> Valid state stores At [initial [Init Log]] On.
   rewrite (S.root Snap) in At. have Top:=Some_inj At. subst state.
   unfold ProtocolRun.initial_run in Started,Init.
   have First:=Some_inj (Logic.eq_trans (Logic.eq_sym Started) Init). subst initial.
   have Hist:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ D Log. subst stores.
   exact (Valid On).
 move=> Need On. exact (Need st entries (S.root Snap) (ex_intro _ base (conj Started D)) On).
Qed.
End Exact.
Theorem exact75 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_12_75 choices (phase inputs) (C.final_state result)
  <->scope lane_1 choices inputs result).
Proof. exact (equivalent lane_1 choices inputs result member_1). Qed.
Theorem exact74 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_13_74 choices (phase inputs) (C.final_state result)
  <->scope lane_2 choices inputs result).
Proof. exact (equivalent lane_2 choices inputs result member_2). Qed.
Theorem exact73 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_14_73 choices (phase inputs) (C.final_state result)
  <->scope lane_3 choices inputs result).
Proof. exact (equivalent lane_3 choices inputs result member_3). Qed.
Theorem exact72 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_15_72 choices (phase inputs) (C.final_state result)
  <->scope lane_4 choices inputs result).
Proof. exact (equivalent lane_4 choices inputs result member_4). Qed.
Theorem exact71 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_16_71 choices (phase inputs) (C.final_state result)
  <->scope lane_5 choices inputs result).
Proof. exact (equivalent lane_5 choices inputs result member_5). Qed.
Theorem exact70 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_17_70 choices (phase inputs) (C.final_state result)
  <->scope lane_6 choices inputs result).
Proof. exact (equivalent lane_6 choices inputs result member_6). Qed.
Theorem exact69 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_18_69 choices (phase inputs) (C.final_state result)
  <->scope lane_7 choices inputs result).
Proof. exact (equivalent lane_7 choices inputs result member_7). Qed.
Theorem exact68 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_19_68 choices (phase inputs) (C.final_state result)
  <->scope lane_8 choices inputs result).
Proof. exact (equivalent lane_8 choices inputs result member_8). Qed.
Theorem exact67 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_20_67 choices (phase inputs) (C.final_state result)
  <->scope lane_9 choices inputs result).
Proof. exact (equivalent lane_9 choices inputs result member_9). Qed.
Theorem exact66 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_21_66 choices (phase inputs) (C.final_state result)
  <->scope lane_10 choices inputs result).
Proof. exact (equivalent lane_10 choices inputs result member_10). Qed.
Theorem exact65 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_22_65 choices (phase inputs) (C.final_state result)
  <->scope lane_11 choices inputs result).
Proof. exact (equivalent lane_11 choices inputs result member_11). Qed.
Theorem exact64 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_23_64 choices (phase inputs) (C.final_state result)
  <->scope lane_12 choices inputs result).
Proof. exact (equivalent lane_12 choices inputs result member_12). Qed.
Theorem exact63 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_24_63 choices (phase inputs) (C.final_state result)
  <->scope lane_13 choices inputs result).
Proof. exact (equivalent lane_13 choices inputs result member_13). Qed.
Theorem exact62 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_25_62 choices (phase inputs) (C.final_state result)
  <->scope lane_14 choices inputs result).
Proof. exact (equivalent lane_14 choices inputs result member_14). Qed.
Theorem exact61 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_26_61 choices (phase inputs) (C.final_state result)
  <->scope lane_15 choices inputs result).
Proof. exact (equivalent lane_15 choices inputs result member_15). Qed.
Theorem exact60 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_27_60 choices (phase inputs) (C.final_state result)
  <->scope lane_16 choices inputs result).
Proof. exact (equivalent lane_16 choices inputs result member_16). Qed.
Theorem exact59 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_28_59 choices (phase inputs) (C.final_state result)
  <->scope lane_17 choices inputs result).
Proof. exact (equivalent lane_17 choices inputs result member_17). Qed.
Theorem exact58 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_29_58 choices (phase inputs) (C.final_state result)
  <->scope lane_18 choices inputs result).
Proof. exact (equivalent lane_18 choices inputs result member_18). Qed.
Theorem exact57 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_30_57 choices (phase inputs) (C.final_state result)
  <->scope lane_19 choices inputs result).
Proof. exact (equivalent lane_19 choices inputs result member_19). Qed.
Theorem exact56 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_31_56 choices (phase inputs) (C.final_state result)
  <->scope lane_20 choices inputs result).
Proof. exact (equivalent lane_20 choices inputs result member_20). Qed.
Theorem exact55 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_32_55 choices (phase inputs) (C.final_state result)
  <->scope lane_21 choices inputs result).
Proof. exact (equivalent lane_21 choices inputs result member_21). Qed.
Theorem exact54 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_33_54 choices (phase inputs) (C.final_state result)
  <->scope lane_22 choices inputs result).
Proof. exact (equivalent lane_22 choices inputs result member_22). Qed.
Theorem exact53 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_34_53 choices (phase inputs) (C.final_state result)
  <->scope lane_23 choices inputs result).
Proof. exact (equivalent lane_23 choices inputs result member_23). Qed.
Theorem exact52 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_35_52 choices (phase inputs) (C.final_state result)
  <->scope lane_24 choices inputs result).
Proof. exact (equivalent lane_24 choices inputs result member_24). Qed.
Theorem exact51 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_36_51 choices (phase inputs) (C.final_state result)
  <->scope lane_25 choices inputs result).
Proof. exact (equivalent lane_25 choices inputs result member_25). Qed.
Theorem exact50 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_37_50 choices (phase inputs) (C.final_state result)
  <->scope lane_26 choices inputs result).
Proof. exact (equivalent lane_26 choices inputs result member_26). Qed.
Theorem exact49 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_38_49 choices (phase inputs) (C.final_state result)
  <->scope lane_27 choices inputs result).
Proof. exact (equivalent lane_27 choices inputs result member_27). Qed.
Theorem exact48 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_39_48 choices (phase inputs) (C.final_state result)
  <->scope lane_28 choices inputs result).
Proof. exact (equivalent lane_28 choices inputs result member_28). Qed.
Theorem exact47 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_40_47 choices (phase inputs) (C.final_state result)
  <->scope lane_29 choices inputs result).
Proof. exact (equivalent lane_29 choices inputs result member_29). Qed.
Theorem exact46 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_41_46 choices (phase inputs) (C.final_state result)
  <->scope lane_30 choices inputs result).
Proof. exact (equivalent lane_30 choices inputs result member_30). Qed.
Theorem exact45 choices inputs result:
 generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_42_45 choices (phase inputs) (C.final_state result)
  <->scope lane_31 choices inputs result).
Proof. exact (equivalent lane_31 choices inputs result member_31). Qed.
End RFJointLaneHistory.
Definition lane_history_audit:=
 (@RFJointWriteOrigin.actual,
  @RFJointWriteOrigin.history,
  @RFJointReadOrigin.state,
  @RFJointLaneHistory.equivalent,
  @RFJointLaneHistory.exact75,
  @RFJointLaneHistory.exact74,
  @RFJointLaneHistory.exact73,
  @RFJointLaneHistory.exact72,
  @RFJointLaneHistory.exact71,
  @RFJointLaneHistory.exact70,
  @RFJointLaneHistory.exact69,
  @RFJointLaneHistory.exact68,
  @RFJointLaneHistory.exact67,
  @RFJointLaneHistory.exact66,
  @RFJointLaneHistory.exact65,
  @RFJointLaneHistory.exact64,
  @RFJointLaneHistory.exact63,
  @RFJointLaneHistory.exact62,
  @RFJointLaneHistory.exact61,
  @RFJointLaneHistory.exact60,
  @RFJointLaneHistory.exact59,
  @RFJointLaneHistory.exact58,
  @RFJointLaneHistory.exact57,
  @RFJointLaneHistory.exact56,
  @RFJointLaneHistory.exact55,
  @RFJointLaneHistory.exact54,
  @RFJointLaneHistory.exact53,
  @RFJointLaneHistory.exact52,
  @RFJointLaneHistory.exact51,
  @RFJointLaneHistory.exact50,
  @RFJointLaneHistory.exact49,
  @RFJointLaneHistory.exact48,
  @RFJointLaneHistory.exact47,
  @RFJointLaneHistory.exact46,
  @RFJointLaneHistory.exact45).
Print Assumptions lane_history_audit.
