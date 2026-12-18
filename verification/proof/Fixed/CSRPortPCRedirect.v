From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCCapture CSRPortPCRegisters
 CSRPortPCResolved CSRPortPCPulse.
Module CSRPortPCRedirect.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma flag:chain S.table S.base regs 1 8912%num 76397%num [::23135].
Proof. vm_compute; reflexivity. Qed.
Lemma target:chain S.table S.base regs 39 8914%num 76399%num [::23133].
Proof. vm_compute; reflexivity. Qed.
Lemma redirect:chain S.table S.base regs 1 8559%num 9611%num [::93043].
Proof. vm_compute; reflexivity. Qed.
Lemma input_flag:chain S.table S.base regs 1 8315%num 7556%num [::94136].
Proof. vm_compute; reflexivity. Qed.
Lemma bx:check_wire S.table S.base 8315%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma location:CheckerWiring.select [::92707]=[::lo_module_0_stmt_92707].
Proof. vm_compute; reflexivity. Qed.
Lemma bound:92707<size lo_module_0_stmts.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma gate:List.In lo_module_0_stmt_92707 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_92707 (CheckerWiring.select [::92707]) by rewrite location;left.
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::92707]).
 - move=> i [<-|[]]. exact bound.
 exact M.
Qed.
Lemma wire_live {choices phase states st te} (snap:S.snapshot choices phase states st te):
 is_zero (Store.acc 8321%num (C.current_values st))=false ->
 Store.acc 8559%num (C.current_values st)=C.fit (Fuint 1) (Store.acc 8315%num (C.current_values st)).
Proof.
 move=> Live.
 have /andP[_ /andP[A _]]:=EventPortCommit.EventPortCommit.bits1.
 have Width:size (Store.acc 8321%num (C.current_values st))= 1
  by rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) fit_uint_low size_low.
 have [_ Eq]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ gate) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in Eq. cbn [L.type_of_fexpr] in Eq.
 rewrite (wire snap _ _ bx) (wire snap _ _ A) (EventPortCommit.EventPortCommit.bit_true _ Width Live) in Eq.
 rewrite (path_value snap _ _ _ _ redirect) Eq.
 have W:size (Store.acc 8315%num (C.current_values st))= 1
  by rewrite (path_value snap _ _ _ _ input_flag) fit_uint_low size_low.
 move:W. by case:(Store.acc 8315%num (C.current_values st))=> [|[|][|r t]].
Qed.
Definition execute x:=CSRPortPCResolved.CSRPortPCResolved.pc
 (if is_zero (C.fit (Fuint 1) (Store.acc 76397%num x)) then Store.acc 8406%num x
  else C.fit (Fuint 39) (Store.acc 76399%num x)).
Theorem observed {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) past :
 CSRPortPCPulse.CSRPortPCPulse.fires (lane_store w)=true ->
 CSRPortPCResolved.CSRPortPCResolved.next (lane_store w) (lane_store v::past)=execute (lane_store v).
Proof.
 move=> Live.
 have Z:=proj1 (CSRPortPCPulse.CSRPortPCPulse.pulse w u).
 rewrite Live in Z.
 have [Hit _]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Z).
 have /andP[_ WB]:=Live.
 have G:=wire_live (ActualEdgeSnapshot.ActualEdgeSnapshot.snap w) (negbTE WB).
 have F0:=CSRPortPCCapture.CSRPortPCCapture.step v w CSRPortPCRegisters.CSRPortPCRegisters.Flag.
 have T0:=CSRPortPCCapture.CSRPortPCCapture.step v w CSRPortPCRegisters.CSRPortPCRegisters.Target.
 unfold CSRPortPCCapture.CSRPortPCCapture.captured in F0,T0.
 cbn [CSRPortPCRegisters.CSRPortPCRegisters.enable] in F0,T0.
 rewrite Hit in F0 T0.
 change (Store.acc 8315%num (lane_store w)=C.fit (Fuint 1) (Store.acc 8912%num (lane_store v))) in F0.
 change (Store.acc 8561%num (lane_store w)=C.fit (Fuint 39) (Store.acc 8914%num (lane_store v))) in T0.
 unfold CSRPortPCResolved.CSRPortPCResolved.next,execute. unfold lane_store in F0,T0 |- *.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 by rewrite G F0 T0 (path_value Snap _ _ _ _ flag) (path_value Snap _ _ _ _ target) !fit_idempotent.
Qed.
Print Assumptions observed.
End CSRPortPCRedirect.
