From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTTrapRedirect DUTTrapRedirectBindings CSRPortInactiveControl CSRSretActiveSignal CSRSretActiveBindings MscratchWriteOwnerSignal MscratchWriteOwnerZero ReferenceMemoryZeroWriteValues UIntBitwiseZero ReferenceImmediateMuxSemantics ReferenceRFActiveEffectBindings JumpRedirectTargetTransport ParameterizedRFTransitionCone.
Module ALUNormalResolvedPriority.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module B:=DUTTrapRedirectBindings.DUTTrapRedirectBindings.
Module Z:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module Zero:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.
Definition extra_targets:=[::43723%num;43314%num].
Lemma extra_types:check_type_targets extra_targets(Fuint 1)(propagate_node_types B.type_nodes(frontier_type_table B.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alias_not_register:(41418%num \in C.reg_ids lo_module_0_stmts)=false.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids.
Lemma alias_pending:List.In lo_module_0_stmt_22060(C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member(172,44)Logic.eq_refl).
 - change(~~(41418%num \in C.reg_ids lo_module_0_stmts)=true). by rewrite alias_not_register.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Lemma extra_type id:List.In id extra_targets ->TE.vtyp id(V.view_types view)=Fuint 1.
Proof.
 move=>Member. apply(checked_type_targets_sound B.frontier B.type_nodes extra_targets(Fuint 1)(V.view_types view)).
 - apply List.Forall_forall. move=>[key typ]At. exact(DUTTrapRedirect.DUTTrapRedirect.frontier_type view key typ At).
 - apply(formal_node_equations_give_type_equations choices phase[::](V.view_types view)(A.lane_store view)B.type_nodes).
   apply List.Forall_forall. move=>st At.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ B.type_tags At.
   have Pending:=B.control_equation_pending st(B.type_included st At).
   destruct st;try discriminate Tag. exact(V.view_nodes view _ _ Pending).
 - exact extra_types.
 - exact Member.
Qed.
Lemma band_left sink left right position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 is_zero(Store.acc left(A.lane_store view))=true ->is_zero(Store.acc sink(A.lane_store view))=true.
Proof.
 move=>Row Valid Clear.
 have[_ Value]:=P.node_legacy _ _ _ _ _ _ _(M.equation view position sink _ Row Valid)Logic.eq_refl.
 rewrite Value value_binary !P.value_ref. apply W.zero_fit. exact(W.zero_band_left _ _ _ _ Clear).
Qed.
Theorem non_mou:
 Store.acc 7967%num(A.lane_store view)=from_nat 3 0 ->
 is_zero(Store.acc 41765%num(A.lane_store view))=true.
Proof.
 move=>Unit.
 have FT:=CSRSretActiveSignal.CSRSretActiveSignal.field_type view 7967%num(Fuint 3)ltac:(cbn[CSRSretActiveBindings.CSRSretActiveBindings.fields List.In];tauto).
 have[_ Compare]:=P.node_legacy _ _ _ _ _ _ _
 (M.equation view(169,15)41811%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7967%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary P.value_ref P.value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite FT Unit in Compare.
 have Clear:is_zero(Store.acc 41811%num(A.lane_store view))=true by rewrite Compare.
 have First:=band_left 41810%num 41811%num 8009%num(169,16)Logic.eq_refl Logic.eq_refl Clear.
 have Second:=band_left 41704%num 41810%num 41809%num(169,18)Logic.eq_refl Logic.eq_refl First.
 have Alias:=Zero.ref_zero view 41417%num 41704%num Second
 (M.equation view(169,125)41417%num(@Eref VarOrder.T 41704%num)Logic.eq_refl Logic.eq_refl).
 have Port:=Zero.connection_zero view 41418%num 41417%num Alias
 (V.view_connections view 41418%num(@Eref VarOrder.T 41417%num)alias_pending).
 exact(Zero.connection_zero view 41765%num 41418%num Port(V.view_connections view 41765%num(@Eref VarOrder.T 41418%num)ltac:(member))).
Qed.
Lemma bor_clear sink left right:
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(A.lane_store view)sink
 (@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 TE.vtyp left(V.view_types view)=Fuint 1 ->TE.vtyp right(V.view_types view)=Fuint 1 ->
 is_zero(Store.acc left(A.lane_store view))=true ->is_zero(Store.acc right(A.lane_store view))=true ->
 is_zero(Store.acc sink(A.lane_store view))=true.
Proof.
 move=>Equation LeftType RightType LeftZero RightZero.
 have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Equation Logic.eq_refl.
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LeftType RightType in Value. rewrite Value. apply W.zero_fit.
 change(is_zero(orB(zext 0(Store.acc left(A.lane_store view)))(zext 0(Store.acc right(A.lane_store view))))=true).
 by rewrite !zext0 UIntBitwiseZero.UIntBitwiseZero.or_zero_test LeftZero RightZero.
Qed.
Theorem non_csr_redirect:
 is_zero(Store.acc 41543%num(A.lane_store view))=true ->
 is_zero(Store.acc 42680%num(A.lane_store view))=true ->
 is_zero(Store.acc 41764%num(A.lane_store view))=true.
Proof.
 move=>Inactive TrapClear.
 have Z42:=Z.node_band_zero_left view 44042%num 41543%num 44045%num ltac:(member)Inactive.
 have Z40:=Z.node_band_zero_left view 44040%num 44042%num 44041%num ltac:(member)Z42.
 have Z314:=Z.node_band_zero_left view 43314%num 44040%num 44039%num ltac:(member)Z40.
 have[_ Value]:=P.node_legacy _ _ _ _ _ _ _(V.view_nodes view 43136%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 43723%num)(@Eref VarOrder.T 43314%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(extra_type 43723%num ltac:(cbn[extra_targets List.In];tauto))(extra_type 43314%num ltac:(cbn[extra_targets List.In];tauto))in Value.
 have Z136:is_zero(Store.acc 43136%num(A.lane_store view))=true.
 { rewrite Value. apply W.zero_fit. exact(W.zero_band_uint_right _ _ _ _ Z314). }
 have Z244:=Z.node_band_zero_left view 43244%num 41543%num 43245%num ltac:(member)Inactive.
 have Z243:=bor_clear 43243%num 43244%num 42680%num
 (V.view_nodes view 43243%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43244%num)(@Eref VarOrder.T 42680%num))ltac:(member))
 (DUTTrapRedirect.DUTTrapRedirect.bit_type view 43244%num Logic.eq_refl)
 (DUTTrapRedirect.DUTTrapRedirect.bit_type view 42680%num Logic.eq_refl)Z244 TrapClear.
 have Z044:=bor_clear 42044%num 43243%num 43136%num
 (V.view_nodes view 42044%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 43243%num)(@Eref VarOrder.T 43136%num))ltac:(member))
 (DUTTrapRedirect.DUTTrapRedirect.bit_type view 43243%num Logic.eq_refl)
 (DUTTrapRedirect.DUTTrapRedirect.bit_type view 43136%num Logic.eq_refl)Z243 Z136.
 exact(Zero.connection_zero view 41764%num 42044%num Z044(V.view_connections view 41764%num(@Eref VarOrder.T 42044%num)ltac:(member))).
Qed.
Theorem actual_priority:
 Store.acc 7967%num(A.lane_store view)=from_nat 3 0 ->
 is_zero(Store.acc 42680%num(A.lane_store view))=true ->
 Store.acc 41701%num(A.lane_store view)=low 39(Store.acc 41782%num(A.lane_store view)).
Proof.
 move=>Unit TrapClear.
 have NoMOU:=non_mou Unit.
 have Inactive:=CSRPortInactiveControl.CSRPortInactiveControl.non_csr_fu view ltac:(rewrite Unit;discriminate).
 have NoCSR:=non_csr_redirect Inactive TrapClear.
 by rewrite(JumpRedirectTargetTransport.JumpRedirectTargetTransport.actual_ex_priority view)NoMOU NoCSR P.fit_idempotent P.fit_uint_low.
Qed.
End Actual.
End ALUNormalResolvedPriority.
Print Assumptions ALUNormalResolvedPriority.actual_priority.
