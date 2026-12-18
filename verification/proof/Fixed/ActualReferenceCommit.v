From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutFixed Require Import ActualCommitPipeline.
Module ActualReferenceCommit.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem word {choices phase previous sample states}(view:edge_view choices phase previous sample states):
 Store.acc 11610%num(lane_store view)=Store.acc 9943%num(lane_store view).
Proof.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Typ:=wire Snap _ 1 CSRPortCursorBase.CSRPortCursorBase.enable_wire.
 have Path:=path_value Snap 1 9943%num 8990%num [::92390;93049]CSRPortCursorBase.CSRPortCursorBase.enable.
 have[b Bit]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit(Store.acc 8990%num(lane_store view)).
 have Source:=Logic.eq_trans Path Bit.
 have Present:=EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(unfold EventPortCommit.EventPortCommit.all_nodes; do 7 right; by left).
 have[_ Node]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]
 (view_types view)(lane_store view)9959%num _ (view_nodes view _ _ (snode_is_pending _ _ _ Present))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Node. rewrite Typ in Node.
 rewrite LoExpressionFacts.value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Node.
 cbn[LoFirrtl.type_of_fexpr]in Node. rewrite Typ Source in Node.
 have Exact:Store.acc 9959%num(lane_store view)=[::b].
 { rewrite Node. destruct b;reflexivity. }
 rewrite(path_value Snap 1 11610%num 9959%num [::91019;92075]EventPortCommit.EventPortCommit.ref_valid)Exact ActualCommitPipeline.ActualCommitPipeline.fit_bit.
 exact(Logic.eq_sym Source).
Qed.
Theorem pipeline {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)(w:edge_view choices p1 s0 i1 s1)(u:edge_view choices p2 s1 i2 s2):
 Store.acc 11610%num(lane_store u)=[::is_zero(Store.acc 8322%num(lane_store w)) &&
 (is_zero(Store.acc 1297%num(lane_store v)) &&
 (is_zero(Store.acc 8920%num(lane_store v)) && ~~is_zero(Store.acc 8856%num(lane_store v))))].
Proof. rewrite(word u). exact(ActualCommitPipeline.ActualCommitPipeline.valid v w u). Qed.
Print Assumptions word.
Print Assumptions pipeline.
End ActualReferenceCommit.
