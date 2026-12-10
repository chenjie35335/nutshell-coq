From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTEventValidBindings DUTTrapRedirect DUTTrapRedirectBindings EffectiveWriteIntent IMNoExceptionExecutionDomain IMNoExceptionTrapClear IMIntrNOObservation RFInitializationBase LoadSynchronizedReceiptExecution ParameterizedRFTransitionCone.
Module DUTEventValidNoException.
Module B:=DUTEventValidBindings.DUTEventValidBindings.
Module TB:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.
Module Trap:=DUTTrapRedirect.DUTTrapRedirect.
Module E:=EffectiveWriteIntent.EffectiveWriteIntent.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module Point:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac trap_member:=apply TB.control_equation_pending;cbn[TB.control_equation_statements List.In];tauto.
Theorem source_is_trap{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 TE.vtyp 41926%num(V.view_types view)=Fuint 1 /\
 Store.acc 41926%num(A.lane_store view)=Store.acc 42680%num(A.lane_store view).
Proof.
 have EX:=V.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member).
 have TX:=proj1 EX. change(TE.vtyp 42038%num(V.view_types view)=Fuint 1)in TX.
 have EI:=V.view_nodes view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member).
 have TI:=proj1 EI. change(TE.vtyp 42657%num(V.view_types view)=Fuint 1)in TI.
 have TV:=Trap.frontier_type view 41496%num(Fuint 1)ltac:(cbn[TB.frontier List.In];tauto).
 have[x X]:=E.node_bit view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(trap_member)TX.
 have[i I]:=E.node_bit view 42657%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(trap_member)TI.
 have[v Valid]:=E.connection_bit view 41496%num 41495%num ltac:(member)TV.
 have N59:=V.view_nodes view 42659%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 42657%num)(@Eref VarOrder.T 41496%num))ltac:(member).
 have T59:=proj1 N59. cbn[LoFirrtl.type_of_fexpr]in T59. rewrite TI TV in T59.
 have V59:=E.band_value view 42659%num 42657%num 41496%num i v ltac:(member)TI TV I Valid.
 have N58:=V.view_nodes view 42658%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 41496%num))ltac:(member).
 have T58:=proj1 N58. cbn[LoFirrtl.type_of_fexpr]in T58. rewrite TX TV in T58.
 have V58:=E.band_value view 42658%num 42038%num 41496%num x v ltac:(member)TX TV X Valid.
 have VSource:=Trap.bor_value view 41926%num 42659%num 42658%num(i&&v)(x&&v)ltac:(member)T59 T58 V59 V58.
 have NS:=V.view_nodes view 41926%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42659%num)(@Eref VarOrder.T 42658%num))ltac:(member).
 have TS:=proj1 NS. cbn[LoFirrtl.type_of_fexpr]in TS. rewrite T59 T58 in TS.
 have VO:=Trap.bor_value view 43246%num 42038%num 42657%num x i ltac:(trap_member)TX TI X I.
 have NO:=V.view_nodes view 43246%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(trap_member).
 have TO:=proj1 NO. cbn[LoFirrtl.type_of_fexpr]in TO. rewrite TX TI in TO.
 have VTrap:=E.band_value view 42680%num 43246%num 41496%num(x||i)v ltac:(trap_member)TO TV VO Valid.
 split;first exact TS. rewrite VSource VTrap. destruct x,i,v;reflexivity.
Qed.
Lemma next_value{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)delay:
 Store.acc(B.reg delay)(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 41544%num(A.lane_store view))then C.fit(Fuint 1)(Store.acc(B.source delay)(A.lane_store view))else[::false].
Proof.
 have SourceType:TE.vtyp(B.source delay)(V.view_types view)=Fuint 1.
 { destruct delay;first exact(B.field_type view 41924%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)). exact(proj1(source_is_trap view)). }
 have[word[Value Next]]:=A.lane_driver_value view(B.reg delay)1 41545%num(B.decl_prefix delay)(B.decl_suffix delay)(B.drive_prefix delay)(B.drive_suffix delay)(B.driver delay)(B.decl_split delay)(B.drive_split delay)(B.is_reg delay)(B.decl_before delay)(B.decl_after delay)(B.drive_after delay).
 rewrite(F.invalid_free_value(B.driver delay)choices phase[::](F.ConnectionBody(B.reg delay))(A.lane_store view)(V.view_types view)ltac:(destruct delay;reflexivity))in Value.
 have Word:=Some_inj Value. rewrite Next -Word /B.driver P.value_mux.
 cbn[LoFirrtl.type_of_fexpr]. rewrite SourceType !P.value_ref !P.value_literal ?zext0.
 case:(is_zero(Store.acc 41544%num(A.lane_store view)));reflexivity.
Qed.
Lemma first_zero choices reset_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states)delay:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 Store.acc(B.reg delay)(A.lane_store view)=[::false].
Proof.
 move=>Init.
 have[root[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs initial lo_module_0_ports lo_module_0_stmts(B.reg delay)1 41545%num(B.decl_prefix delay)(B.decl_suffix delay)Logic.eq_refl(B.decl_split delay)(B.decl_after delay)(B.pending_frame delay)Init.
 have Carry:=A.lane_current_carry view(B.reg delay)1 41545%num(B.decl_prefix delay)(B.decl_suffix delay)root Root(B.decl_split delay)(B.decl_after delay)(B.pending_frame delay).
 by rewrite Carry Next.
Qed.
Theorem report_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall delay,Store.acc(B.reg delay)(A.lane_store(Point.actual choices current))=[::false].
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>delay. exact(first_zero choices reset_inputs initial(F.Cycle 0)inputs states view delay Init).
 - have Clear:=IMNoExceptionTrapClear.IMNoExceptionTrapClear.actual_trap_clear choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[Point.point_of Point.cycle Point.states Point.inputs Point.actual Point.tokens Point.stores]in IH,Clear|-*.
   move=>delay.
   have Carry:=A.lane_current_carry v1(B.reg delay)1 41545%num(B.decl_prefix delay)(B.decl_suffix delay)(V.view_state v0)(V.view_root v0)(B.decl_split delay)(B.decl_after delay)(B.pending_frame delay).
   rewrite Carry(next_value v0 delay). case Reset:(is_zero(Store.acc 41544%num(A.lane_store v0)));last reflexivity.
   apply(IMIntrNOObservation.IMIntrNOObservation.fit_zero 1).
   destruct delay.
   + change(is_zero(Store.acc 41924%num(A.lane_store v0))=true). by rewrite(IH false).
   + change(is_zero(Store.acc 41926%num(A.lane_store v0))=true). rewrite(proj2(source_is_trap v0)). exact(Clear Reset).
Qed.
End DUTEventValidNoException.
Print Assumptions DUTEventValidNoException.report_zero.
