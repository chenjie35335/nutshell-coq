From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaSameOwnerImmediateUpdates DUTMisaReadRouteValues CSRReadCheckerAddressTransport CSRCheckerRawPatternTransport CSRReferenceAddressFields MisaActualNoChangeCompatibility.
Module MisaSameOwnerImmediateRead.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module U:=MisaSameOwnerImmediateUpdates.MisaSameOwnerImmediateUpdates.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module N:=MisaActualNoChangeCompatibility.MisaActualNoChangeCompatibility.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_active_read choices k older i0 s0 i1 s1 i2 s2 tokens stores owner
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)kind:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 S.choice_10205(A.lane_store reference)=Some(U.operation kind) ->
 is_zero(Store.acc 43903%num(A.lane_store dut))=false ->
 Store.acc 43683%num(A.lane_store dut)=from_nat 12 769 /\
 Store.acc 42046%num(A.lane_store dut)=C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut)).
Proof.
 move=>History Slot Selected Active.
 have[Pattern[Valid[Decode[Address Index]]]]:=U.selected_fields reference kind Selected.
 have Class:=U.code_class kind.
 have Raw:=CSRCheckerRawPatternTransport.CSRCheckerRawPatternTransport.actual_ex_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference(U.code kind)Class Pattern.
 have Operation:=U.active_function choices k s0 tokens stores older i0 dut owner kind History Slot Raw Active.
 have DutAddress:=CSRReadCheckerAddressTransport.CSRReadCheckerAddressTransport.same_owner_reference_address choices k older i0 s0 i1 s1 i2 s2 tokens stores dut middle reference owner(U.code kind)History Slot Class Pattern Operation.
 have RefAddress:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address reference(U.code kind)Class Pattern.
 have Target:Store.acc 43683%num(A.lane_store dut)=from_nat 12 769 by rewrite DutAddress -RefAddress Address.
 split;first exact Target. exact(DUTMisaReadRouteValues.DUTMisaReadRouteValues.value_42046 dut Target).
Qed.
(* The whole immediate update retains a real inactive-write branch. Neither
   misa MXL nor privilege is restricted; DUT read routing is full-width. *)
Theorem actual_pair_with_misa_read choices k older i0 s0 i1 s1 i2 s2 tokens stores owner
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2)kind:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 S.choice_10205(A.lane_store reference)=Some(U.operation kind) ->
 exists zimm,size zimm = 5 /\Store.acc 21679%num(A.lane_store reference)=zimm /\
 zimm=extract 19 15(Store.acc 7678%num(A.lane_store dut)) /\
 Store.acc 41911%num(C.next_registers(V.view_state dut))=
 (if is_zero(Store.acc 43903%num(A.lane_store dut))then C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut))
 else C.fit(Fuint 64)(U.update kind(C.fit(Fuint 64)(Store.acc 41911%num(A.lane_store dut)))(zext 59 zimm))) /\
 Store.acc 9848%num(A.lane_store reference)=C.fit(Fuint 64)(U.update kind(N.read_old(A.lane_store reference))(zext 59 zimm)).
Proof.
 move=>History Slot Selected.
 have[zimm[Width[Index[Raw[Dut Ref]]]]]:=U.actual_pair choices k older i0 s0 i1 s1 i2 s2 tokens stores owner dut middle reference kind History Slot Selected.
 exists zimm. split;first exact Width. split;first exact Index. split;first exact Raw. split;last exact Ref.
 rewrite Dut. case Active:(is_zero(Store.acc 43903%num(A.lane_store dut)));first reflexivity.
 have[Address Read]:=actual_active_read choices k older i0 s0 i1 s1 i2 s2 tokens stores owner dut middle reference kind History Slot Selected Active.
 by rewrite Read.
Qed.
Print Assumptions actual_active_read.
Print Assumptions actual_pair_with_misa_read.
End MisaSameOwnerImmediateRead.
