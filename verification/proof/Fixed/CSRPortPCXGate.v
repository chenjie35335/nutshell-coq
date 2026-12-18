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
From NutFixed Require Import CSRPortPCFIFO CSRPortPCSpan CSRPortPCFlush RFPortJointWritePulse.
Module CSRPortPCXGate.
Import CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCSpan.CSRPortPCSpan.
Import ForwardNodes RFJointEntry RFJointEntryHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEntryRegister.CSRPortEntryRegister.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.

Definition launched s:= ~~is_zero (Store.acc 8856%num s).
Definition arriving s:= ~~cold s && ~~clear s && (pop s || (~~launched s && occupied s)).
Local Transparent S.table S.base.
Lemma rst:chain S.table S.base regs 1 1297%num 2%num [::102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque S.table S.base.
Lemma one x:size x= 1 -> x=[:: ~~is_zero x].
Proof. by case:x=>[|[|][|z zs]]. Qed.
Section Beat.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma flushed:Store.acc 8981%num s=[::clear s].
Proof.
 rewrite /clear (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
  -(path_value snap _ _ _ _ RFJointFlushLine.p81799).
 exact (proj2 (RFJointFlushLine.both snap)).
Qed.
Lemma armed (Width:Store.acc 7680%num s=[::occupied s]):
 Store.acc 7679%num s=[:: ~~clear s && (pop s || (~~launched s && occupied s))].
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

 rewrite D B A -(RFJointEntry.issue snap) -(RFJointEntry.fire snap) flushed.
 unfold pop,launched,occupied.
 case:(clear s);case:(is_zero (Store.acc 8924%num s));case:(is_zero (Store.acc 8856%num s));try reflexivity.
 unfold occupied in Width. rewrite Width. by case:(is_zero (Store.acc 7680%num s)).
Qed.
End Beat.
Theorem entry {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 size (Store.acc 7680%num (lane_store v))= 1 ->
 size (Store.acc 2%num (lane_store v))= 1 ->
 Store.acc 7680%num (lane_store w)=[::arriving (lane_store v)].
Proof.
 move=> Width Reset. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Hold:=carry w Entry _ (view_root v).
 rewrite (next v Entry) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store] in Hold.
 rewrite (width7679 Snap) (armed Snap (one _ Width)) (path_value Snap _ _ _ _ rst) in Hold.
 unfold lane_store,arriving,cold. unfold lane_store in Reset.
 rewrite Hold. move:Reset. by case:(Store.acc 2%num (C.current_values (view_state v)))=>[|[|][|b bs]].
Qed.
Print Assumptions entry.
End CSRPortPCXGate.
