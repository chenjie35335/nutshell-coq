From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUExceptionSources InterruptPayloadLSUNoIntr DUTTrapRedirect DUTMisalignmentException DUTLSUPFRoute DUTPageFaultSources BooleanNodeZero ParameterizedRFTransitionCone.
Module DUTLSUHealthyNoTrap.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Theorem same_owner_fault_flags_no_trap choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 is_zero(Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1055%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 1053%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Slot FU Read Write LoadPF StorePF.
 have Vector:=DUTLSUExceptionSources.DUTLSUExceptionSources.same_owner_exception_sources choices k states tokens stores previous inputs view owner History Slot FU.
 rewrite Read Write LoadPF StorePF in Vector.
 have Intr:=InterruptPayloadLSUNoIntr.InterruptPayloadLSUNoIntr.same_owner_lsu_no_intr choices k states tokens stores previous inputs view owner History Slot FU.
 have Eq42038:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member).
 have[T42038 Raised]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices(LoFormalExpr.LoFormalExpr.Cycle k)[::] _ _ 42038%num _ Eq42038(erefl true).
 change(TE.vtyp 42038%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T42038.
 change(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Raised.
 rewrite DUTMisalignmentException.DUTMisalignmentException.fold_or_zero Vector in Raised.
 change(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Raised.
 have EqIntr:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42657%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43327%num))ltac:(member).
 have TIntr:=proj1 EqIntr. change(TE.vtyp 42657%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in TIntr.
 have Combined:=DUTTrapRedirect.DUTTrapRedirect.bor_value view 43246%num 42038%num 42657%num false false ltac:(member)T42038 TIntr Raised Intr.
 have EqCombined:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43246%num (@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 42038%num)(@Eref VarOrder.T 42657%num))ltac:(member).
 have TCombined:=proj1 EqCombined. cbn[LoFirrtl.type_of_fexpr]in TCombined. rewrite T42038 TIntr in TCombined.
 have TValid:=DUTTrapRedirect.DUTTrapRedirect.frontier_type view 41496%num(Fuint 1)ltac:(cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.frontier List.In];tauto).
 exact(BooleanNodeZero.BooleanNodeZero.and_zero choices(LoFormalExpr.LoFormalExpr.Cycle k)[::] _ _ 42680%num 43246%num 41496%num TCombined TValid(or_introl Combined)(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42680%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 43246%num)(@Eref VarOrder.T 41496%num))ltac:(member))).
Qed.
Theorem same_owner_no_trap choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1 ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 41561%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Slot FU Read Write PF.
 have[lp[sp[LoadPF[StorePF[Combined Rest]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources view.
 have Alias:=DUTLSUPFRoute.DUTLSUPFRoute.page_fault_alias view. rewrite PF Combined in Alias.
 destruct lp,sp;try discriminate Alias.
 apply(same_owner_fault_flags_no_trap choices k states tokens stores previous inputs view owner History Slot FU);by rewrite ?Read ?Write ?LoadPF ?StorePF.
Qed.
Print Assumptions same_owner_fault_flags_no_trap.
Print Assumptions same_owner_no_trap.
End DUTLSUHealthyNoTrap.
