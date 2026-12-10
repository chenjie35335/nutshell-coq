From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require IMNoExceptionExecutionDomain IMNoExceptionActualPoint IMInterruptPayloadStrictRun DUTTrapRedirect DUTTrapRedirectBindings BooleanNodeZero EffectiveWriteIntent ReferenceMemoryZeroStoreValues MscratchWriteOwnerZero ReferencePCExactNextPriority ReferenceArchitecturalPCStep LoadSynchronizedReceiptExecution.
Module IMNoExceptionPCControl.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.
Module Z:=ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module Domain:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Definition positions := [::22013;44141;44142].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_22013;lo_module_0_stmt_44141;lo_module_0_stmt_44142].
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
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Ltac trap_member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem dut_raise_clear:
 Domain.dut_clear(A.lane_store view) ->
 is_zero(Store.acc 1297%num(A.lane_store view))=true ->
 Store.acc 42657%num(A.lane_store view)=[::false] ->
 Store.acc 42680%num(A.lane_store view)=[::false].
Proof.
 move=>NoException Reset IRQ.
 have E42038:=V.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member).
 have[T42038 _]:=P.node_legacy choices phase[::]_ _ _ _ E42038 Logic.eq_refl.
 change(TE.vtyp 42038%num(V.view_types view)=Fuint 1)in T42038.
 have E42657:=V.view_nodes view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member).
 have[T42657 _]:=P.node_legacy choices phase[::]_ _ _ _ E42657 Logic.eq_refl.
 change(TE.vtyp 42657%num(V.view_types view)=Fuint 1)in T42657.
 have E43246:=V.view_nodes view 43246%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(trap_member).
 have[T43246 _]:=P.node_legacy choices phase[::]_ _ _ _ E43246 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43246. rewrite T42038 T42657 in T43246.
 have T41496:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[B.frontier List.In];tauto).
 have[valid Valid]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 41496%num 41495%num ltac:(member)T41496.
 have Gate:=V.view_nodes view 42680%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 43246%num)(@Eref VarOrder.T 41496%num))ltac:(trap_member).
 case Active:(is_zero(Store.acc 41496%num(A.lane_store view))).
 - have Inactive:Store.acc 41496%num(A.lane_store view)=[::false].
   { rewrite Valid in Active. destruct valid;first discriminate Active. exact Valid. }
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::]_ _ 42680%num 43246%num 41496%num T43246 T41496(or_intror Inactive)Gate).
 - have Clear:=NoException Reset Active.
   have[exception Exception]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member)T42038.
   have None:Store.acc 42038%num(A.lane_store view)=[::false].
   { rewrite Exception in Clear. destruct exception;first discriminate Clear. exact Exception. }
   have Combined:=BooleanNodeZero.BooleanNodeZero.or_zero choices phase[::]_ _ 43246%num 42038%num 42657%num T42038 T42657 None IRQ E43246.
   exact(BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::]_ _ 42680%num 43246%num 41496%num T43246 T41496(or_introl Combined)Gate).
Qed.
(* Invalid reference bubbles mask candidate exceptions in the real mux.
   Candidate22227 is unrestricted, including the initial mode0 phase. *)
Theorem reference_bubble_clear:
 is_zero(Store.acc 9772%num(A.lane_store view))=true ->
 is_zero(Store.acc 14810%num(A.lane_store view))=true.
Proof.
 move=>Idle.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ 22226%num _
 (V.view_nodes view 22226%num(@Emux VarOrder.T(@Eref VarOrder.T 9772%num)(@Eref VarOrder.T 22227%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 have Clear:is_zero(Store.acc 22226%num(A.lane_store view))=true.
 { rewrite Value. apply W.zero_fit. rewrite P.value_mux !P.value_ref Idle.
   cbn[LoFirrtl.type_of_fexpr]. destruct(TE.vtyp 22227%num(V.view_types view));try reflexivity.
   rewrite P.value_literal. apply W.zero_zext. reflexivity. }
 exact(Z.ref_zero view 14810%num 22226%num Clear
 (V.view_nodes view 14810%num(@Eref VarOrder.T 22226%num)ltac:(member))).
Qed.
Theorem reference_raise_clear:
 Domain.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 is_zero(Store.acc 14810%num(A.lane_store view))=true.
Proof.
 move=>NoException Reset. case Idle:(is_zero(Store.acc 9772%num(A.lane_store view))).
 - exact(reference_bubble_clear Idle).
 - exact(NoException Reset Idle).
Qed.
Theorem reference_next_no_exception:
 Domain.reference_clear(A.lane_store view) ->
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if is_zero(Store.acc 9772%num(A.lane_store view))then Store.acc 14718%num(A.lane_store view)else
 if is_zero(Store.acc 15241%num(A.lane_store view))then low 64(Store.acc 15239%num(A.lane_store view))else low 64(Store.acc 15240%num(A.lane_store view)))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>NoException. rewrite(ReferencePCExactNextPriority.ReferencePCExactNextPriority.actual_next_priority view).
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view)));last reflexivity.
 by rewrite(reference_raise_clear NoException Reset).
Qed.
End Actual.
Theorem actual_dut_raise_clear choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 Domain.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 1297%num(A.lane_store(Point.actual choices current)))=true ->
 Store.acc 42680%num(A.lane_store(Point.actual choices current))=[::false].
Proof.
 move=>Init Scope current records Execution Reset.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Execution.
 have Clear:=Domain.reached_dut_clear choices initial whole(Point.cycle choices current)(A.lane_store(Point.actual choices current))Scope Reached.
 exact(dut_raise_clear(Point.actual choices current)Clear Reset
 (IMInterruptPayloadStrictRun.IMInterruptPayloadStrictRun.raise_intr_zero choices reset_sample initial whole Init(Domain.im_domain choices initial whole Scope)current records Execution)).
Qed.
Theorem actual_reference_next choices initial whole current records:
 Domain.domain choices initial whole ->S.execution choices initial whole current records ->
 let view:=Point.actual choices current in
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 (if is_zero(Store.acc 9772%num(A.lane_store view))then Store.acc 14718%num(A.lane_store view)else
 if is_zero(Store.acc 15241%num(A.lane_store view))then low 64(Store.acc 15239%num(A.lane_store view))else low 64(Store.acc 15240%num(A.lane_store view)))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Scope Execution.
 have Reached:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole current records Execution.
 exact(reference_next_no_exception(Point.actual choices current)(Domain.reached_reference_clear choices initial whole(Point.cycle choices current)(A.lane_store(Point.actual choices current))Scope Reached)).
Qed.
Print Assumptions actual_dut_raise_clear.
Print Assumptions actual_reference_next.
End IMNoExceptionPCControl.
