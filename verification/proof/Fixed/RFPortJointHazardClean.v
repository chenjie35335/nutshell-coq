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
From NutFixed Require Import RFPortJointEntryHistory RFPortJointWritePulse.
From NutFixed Require Import RFPortJointFlushLine RFPortJointBits RFPortJointNoAGates.
Module RFJointHazardClean.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma m8920 : check_node dictionary lo_module_0_stmt_93481.
Proof. vm_compute;reflexivity. Qed.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Section Issue.
Import CSRPortEntryRegister.CSRPortEntryRegister.
Theorem clean :
 is_zero (Store.acc 7680%num (lane_store w))=false ->
 is_zero (Store.acc 1297%num (lane_store v))=true /\
 Store.acc 8351%num (lane_store v)=[::false] /\
 is_zero (Store.acc 8920%num (lane_store v))=true.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Hold:=carry w Entry _ (view_root v).
 rewrite (next v Entry) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store] in Hold.
 rewrite (RFJointEntryHistory.width7679 Snap) in Hold.
 unfold lane_store. rewrite Hold. case L:(is_zero (Store.acc 1297%num _));last discriminate.
 move=> H. split;first reflexivity.
 have A:=proj1 (S.nodes Snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointEntry.m93366)).
 have B:=proj1 (S.nodes Snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointEntry.m93368)).
 have [_ D]:=node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _
   (ForwardNodes.ForwardNodes.find_member _ RFJointEntry.m93369)) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in A,B,D.
 rewrite (wire Snap _ _ RFJointEntry.t7680) in A. change (TE.vtyp 8982%num (view_types v)=Fuint 1) in A.
 rewrite A in B. change (TE.vtyp 8980%num (view_types v)=Fuint 1) in B. rewrite B in D.
 rewrite D in H. case E:(is_zero (Store.acc 8981%num (C.current_values (view_state v))));last by rewrite E in H.
 rewrite (proj1 (RFJointFlushLine.both Snap)) in E.
 have Off:=EventPortCommit.EventPortCommit.bit_false _ (RFJointNoAGates.w8351 Snap) E.
 split;first exact Off.
 have [_ [P W]]:=RFJointBits.raw Snap 8920%num 1072%num 1 1 m8920.
 have [_ [Q _]]:=RFJointBits.raw Snap 8350%num 1072%num 1 1 RFJointFlushLine.m8350.
 rewrite (path_value Snap _ _ _ _ RFJointNoAGates.p8351) Q -P in Off.
 change (size (extract 1 1 (Store.acc 1072%num (C.current_values (view_state v)))) = 1) in W.
 rewrite -P in W. rewrite (fit_at_width _ _ W) in Off. by rewrite Off.
Qed.
End Issue.
Section WB.
Import EventPortCommitRegisters.EventPortCommitRegisters.
Theorem captured :
 is_zero (Store.acc 7680%num (lane_store w))=false ->
 is_zero (Store.acc 8856%num (lane_store v))=false ->
 Store.acc 8321%num (lane_store w)=[::true].
Proof.
 move=> Live Fire. have [R [_ Clear]]:=clean Live.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [T E]:=EventPortCommit.EventPortCommit.valid_mux Snap.
 have Hold:=carry w ValidWB _ (view_root v).
 rewrite (next v ValidWB) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store reset data] in Hold.
 unfold lane_store in *.
 rewrite T E R Clear Fire in Hold.
 by rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) Hold.
Qed.
End WB.
End Step.
Print Assumptions captured.
End RFJointHazardClean.
