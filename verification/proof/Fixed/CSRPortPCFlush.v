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
From NutFixed Require Import RFPortJointFlushLine RFPortJointEntryHistory CSRPortPCPulse.
Module CSRPortPCFlush.
Import ForwardNodes RFJointEntry RFJointEntryHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEntryRegister.CSRPortEntryRegister.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.

Lemma ungated {choices phase states state te} (snap:S.snapshot choices phase states state te):
 is_zero (Store.acc 7679%num (C.current_values state))=false ->
 is_zero (Store.acc 8981%num (C.current_values state))=true.
Proof.
 have [TA A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93366)) Logic.eq_refl.
 have [TB B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93368)) Logic.eq_refl.
 have [TC D]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m93369)) Logic.eq_refl.

 rewrite value_mux !value_ref value_literal in A. rewrite value_mux !value_ref value_literal in B. rewrite value_mux !value_ref value_literal in D.
 cbn [LoFirrtl.type_of_fexpr] in A,B,D,TA,TB,TC.
 rewrite (wire snap _ _ t7680) in A TA.
 change (TE.vtyp 8982%num te=Fuint 1) in TA.
 rewrite TA in B TB. change (TE.vtyp 8980%num te=Fuint 1) in TB.
 rewrite TB in D TC.
 rewrite D. by case:(is_zero (Store.acc 8981%num (C.current_values state))).
Qed.
Local Transparent S.table.
Lemma redirect:chain S.table S.base regs 1 8559%num 9611%num [::93043].
Proof. vm_compute;reflexivity. Qed.
Local Opaque S.table.
Theorem unflushed {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 is_zero (Store.acc 7680%num (lane_store w))=false ->
 is_zero (Store.acc 8559%num (lane_store v))=true.
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Hold:=carry w Entry _ (view_root v).
 rewrite (next v Entry) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store] in Hold.
 rewrite (width7679 Snap) in Hold.
 unfold lane_store. rewrite Hold. case:(is_zero (Store.acc 1297%num _));last discriminate.
 move=> Ready. rewrite (path_value Snap _ _ _ _ redirect) -(path_value Snap _ _ _ _ RFJointFlushLine.p81799).
 have Line:=proj2 (RFJointFlushLine.both Snap).
 suff L:is_zero (Store.acc 8981%num (C.current_values (view_state v)))=true.
 { rewrite Line in L. by case:(is_zero (Store.acc 81799%num (C.current_values (view_state v)))) L. }
 apply (ungated Snap).
 change (is_zero (C.fit (Fuint 1) (zext 0 (Store.acc 7679%num (lane_store v))))=false) in Ready.
 rewrite zext0 in Ready. exact (EventPortCommit.EventPortCommit.unfit _ _ Ready).
Qed.

Theorem no_write {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 is_zero (Store.acc 8856%num (lane_store v))=true ->
 CSRPortPCPulse.CSRPortPCPulse.fires (lane_store w)=false.
Proof.
 move=> Stop. unfold CSRPortPCPulse.CSRPortPCPulse.fires.
 case E:(is_zero (Store.acc 8321%num (lane_store w)));first by rewrite andbF.
 unfold lane_store in E. rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ RFJointFlushLine.p8321) in E.
 have [T V]:=EventPortCommit.EventPortCommit.valid_mux (PCPortRegisters.PCPortRegisters.snap v).
 have D:=EventPortCommitRegisters.EventPortCommitRegisters.live v EventPortCommitRegisters.EventPortCommitRegisters.ValidWB w T (EventPortCommit.EventPortCommit.unfit _ _ E).
 unfold lane_store in Stop. rewrite V in D. have [_ Fire]:=EventPortCommit.EventPortCommit.decompose _ _ D.
 by rewrite Fire in Stop.
Qed.
Print Assumptions unflushed.
Print Assumptions no_write.
End CSRPortPCFlush.
