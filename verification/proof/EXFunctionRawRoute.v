From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTIssueControlHold.
Module EXFunctionRawRoute.
Lemma observed_function choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7966%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (7594%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 apply (DUTIssueControlContract.DUTIssueControlContract.issue_reference view).
 - cbn [DUTIssueControlBindings.DUTIssueControlBindings.control_equation_statements List.In]; tauto.
 - cbn [DUTIssueControlTypes.dut_issue_control_type_frontier List.In]; tauto.
Qed.
Theorem raw_function_transition choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 Store.acc (7594%num) (ActualRegisterLane.ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit (Fuint 7)
 (if is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))
 then Store.acc (7594%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)
 else Store.acc (8336%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0)).
Proof.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (7594%num) 7 (1298%num)
 DUTIssueControlBindings.DUTIssueControlBindings.func_decl_prefix
 DUTIssueControlBindings.DUTIssueControlBindings.func_decl_suffix
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 DUTIssueControlBindings.DUTIssueControlBindings.func_decl_split
 DUTIssueControlBindings.DUTIssueControlBindings.func_decl_after
 DUTIssueControlBindings.DUTIssueControlBindings.func_pending_frame.
 rewrite Carry.
 case Capture:(is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - exact (DUTIssueControlHold.DUTIssueControlHold.hold_func v0 Capture).
 - exact (DUTIssueControlContract.DUTIssueControlContract.capture_func v0 Capture).
Qed.
Print Assumptions observed_function.
Print Assumptions raw_function_transition.
End EXFunctionRawRoute.
