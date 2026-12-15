From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require EXFunctionHistoryRaw EXTokenHistoryValidity EXValidFields EXValidBindings MscratchPhaseBindings MscratchPhaseControl DUTTrapRedirect DUTTrapRedirectBindings EffectiveWriteIntent.
Module EXOwnerUnflushedInstrValid.





Definition positions := [::21660;21661;22013].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21660;lo_module_0_stmt_21661;lo_module_0_stmt_22013].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter Member).
Qed.
Print Assumptions pending.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Theorem actual_instr_valid choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->is_zero(Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 41496%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Origin Slot Flush.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores Origin.
 have[EXValid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens Tokens(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite Slot /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active in EXValid.
 have Active:is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in EXValid|-*;first discriminate EXValid. reflexivity. }
 have TV:=EXValidFields.EXValidFields.control_type view 8009%num 1 ltac:(cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto).
 have[v Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 8009%num 7680%num
 ltac:(apply EXValidBindings.EXValidBindings.control_equation_pending;cbn[EXValidBindings.EXValidBindings.control_equation_statements List.In];tauto)TV.
 have ValidWord:Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Valid in Active. destruct v;last discriminate Active. exact Valid. }
 have[_ Width]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width view.
 have FlushWord:Store.acc 7951%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by rewrite(is_zero_zeros Flush)Width.
 have TF:=MscratchPhaseBindings.MscratchPhaseBindings.wire_type choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states view 7951%num 1 ltac:(cbn[MscratchPhaseBindings.MscratchPhaseBindings.wires List.In];tauto).
 have[TC Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::]_ _ 41799%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41799%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7951%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 41799%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in TC.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite TF FlushWord in Compare.
 change(Store.acc 41799%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Compare.
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 41495%num 8009%num 41799%num true true ltac:(member)TV TC ValidWord Compare.
 have WireType:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier List.In];tauto).
 have Output:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41496%num 41495%num 1 ltac:(member)WireType.
 by rewrite Output Gate.
Qed.
End EXOwnerUnflushedInstrValid.
Print Assumptions EXOwnerUnflushedInstrValid.actual_instr_valid.
