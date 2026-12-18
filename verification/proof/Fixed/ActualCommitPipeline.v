From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
Module ActualCommitPipeline.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma wb_path:chain S.table S.base regs 1 8321%num 7568%num [::94130].
Proof. vm_compute;reflexivity. Qed.
Lemma wb_wire:check_wire S.table S.base 8321%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma fit_bit b:LoCircuit.LoCircuit.fit(Fuint 1)[::b]=[::b].
Proof. destruct b;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem next_bit {choices phase previous sample states}(view:edge_view choices phase previous sample states)b bit:
 TE.vtyp(EventPortCommitRegisters.EventPortCommitRegisters.data b)(view_types view)=Fuint 1 ->
 Store.acc(EventPortCommitRegisters.EventPortCommitRegisters.data b)(lane_store view)=[::bit] ->
 Store.acc(EventPortCommitRegisters.EventPortCommitRegisters.reg b)(C.next_registers(view_state view))=
 [::is_zero(Store.acc(EventPortCommitRegisters.EventPortCommitRegisters.reset b)(lane_store view)) && bit].
Proof.
 move=> Typ Word.
 rewrite(EventPortCommitRegisters.EventPortCommitRegisters.next view b).
 unfold EventPortCommitRegisters.EventPortCommitRegisters.body,EventPortCommitRegisters.EventPortCommitRegisters.ref.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal
 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn[LoFirrtl.type_of_fexpr EventPortCommitRegisters.EventPortCommitRegisters.width]. rewrite Typ Word.
 case:(is_zero(Store.acc(EventPortCommitRegisters.EventPortCommitRegisters.reset b)(lane_store view))); destruct bit;reflexivity.
Qed.
Theorem valid {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)(w:edge_view choices p1 s0 i1 s1)(u:edge_view choices p2 s1 i2 s2):
 Store.acc 9943%num(lane_store u)=[::is_zero(Store.acc 8322%num(lane_store w)) &&
 (is_zero(Store.acc 1297%num(lane_store v)) &&
 (is_zero(Store.acc 8920%num(lane_store v)) && ~~is_zero(Store.acc 8856%num(lane_store v))))].
Proof.
 have SnapV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SnapW:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have SnapU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 have[Typ Data]:=EventPortCommit.EventPortCommit.valid_mux SnapV.
 have First:=next_bit v EventPortCommitRegisters.EventPortCommitRegisters.ValidWB _ Typ Data.
 have CarryW:=EventPortCommitRegisters.EventPortCommitRegisters.carry w EventPortCommitRegisters.EventPortCommitRegisters.ValidWB _ (view_root v).
 have WB:Store.acc 7568%num(lane_store w)=[::is_zero(Store.acc 1297%num(lane_store v)) &&
 (is_zero(Store.acc 8920%num(lane_store v)) && ~~is_zero(Store.acc 8856%num(lane_store v)))].
 { exact(Logic.eq_trans CarryW First). }
 have Capture:=path_value SnapW 1 8321%num 7568%num [::94130]wb_path.
 rewrite WB fit_bit in Capture.
 have Second:=next_bit w EventPortCommitRegisters.EventPortCommitRegisters.ValidCommit _ (wire SnapW _ 1 wb_wire)Capture.
 have CarryU:=EventPortCommitRegisters.EventPortCommitRegisters.carry u EventPortCommitRegisters.EventPortCommitRegisters.ValidCommit _ (view_root w).
 rewrite(path_value SnapU 1 9943%num 8990%num [::92390;93049]CSRPortCursorBase.CSRPortCursorBase.enable).
 rewrite CarryU Second fit_bit. reflexivity.
Qed.
Print Assumptions next_bit.
Print Assumptions valid.
End ActualCommitPipeline.
