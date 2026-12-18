From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
Module RFJointBusyValid.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEntryRegister.CSRPortEntryRegister ForwardNodes.ForwardNodes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma survives {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let s:=C.current_values st in
 is_zero (Store.acc 8409%num s)=false -> is_zero (Store.acc 8856%num s)=true ->
 is_zero (Store.acc 8924%num s)=true -> is_zero (Store.acc 8981%num s)=true ->
 Store.acc 7679%num s=[::true].
Proof.
 cbn zeta. move=> Live Stop Empty Clear.
 rewrite (RFJointEntry.issue snap) in Empty. rewrite (RFJointEntry.fire snap) in Stop.
 have [TA A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93366)) Logic.eq_refl.
 have [TB B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93368)) Logic.eq_refl.
 have [TC D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93369)) Logic.eq_refl.

 rewrite value_mux !value_ref value_literal in A. rewrite value_mux !value_ref value_literal in B. rewrite value_mux !value_ref value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in A,B,D,TA,TB,TC.
 rewrite (wire snap _ _ RFJointEntry.t7680) in A TA.
 change (TE.vtyp 8982%num te=Fuint 1) in TA.
 rewrite TA in B TB. change (TE.vtyp 8980%num te=Fuint 1) in TB.
 rewrite TB in D TC. 
 have [b V]:=RFJointClockPins.bit _ (RFJointNoAGates.w8409 snap). rewrite V in Live.
 destruct b;last discriminate. rewrite (path_value snap _ _ _ _ RFJointNoAGates.p8409) in V.
 rewrite D B A Clear Empty Stop.
 change (C.fit (Fuint 1) (zext 0 (C.fit (Fuint 1) (zext 0
    (C.fit (Fuint 1) (zext 0 (Store.acc 7680%num (C.current_values st)))))))=[::true]).
 by rewrite !zext0 V.
Qed.
Theorem carry_entry {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 is_zero (Store.acc 8409%num (lane_store v))=false ->
 is_zero (Store.acc 8856%num (lane_store v))=true ->
 is_zero (Store.acc 8924%num (lane_store v))=true ->
 is_zero (Store.acc 8981%num (lane_store v))=true ->
 is_zero (Store.acc 1297%num (lane_store v))=true ->
 is_zero (Store.acc 8409%num (lane_store w))=false.
Proof.
 move=> Live Stop Empty Clear Low.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Valid:=survives Snap Live Stop Empty Clear.
 have Hold:=carry w Entry _ (view_root v).
 rewrite (next v Entry) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store] in Hold.
 rewrite (RFJointEntryHistory.width7679 Snap) in Hold.
 unfold lane_store in Low |- *.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ RFJointNoAGates.p8409) Hold Low Valid.
 reflexivity.
Qed.
Print Assumptions carry_entry.
End RFJointBusyValid.
