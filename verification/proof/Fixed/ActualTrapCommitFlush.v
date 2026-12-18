From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutFixed Require Import ActualCommitPipeline ActualEventOrigin CSRPortIFUTrapCommit CSRPortPCWGate CSRPortPCXGate CSRPortPCFIFO.
Module ActualTrapCommitFlush.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma p205:chain S.table S.base regs 1 205%num 2%num [::102773].
Proof. vm_compute;reflexivity. Qed.
Lemma p1297:chain S.table S.base regs 1 1297%num 2%num [::102334].
Proof. vm_compute;reflexivity. Qed.
Lemma gates a b c d:is_zero[::a && (b && (c && ~~d))]=false ->a=true /\ b=true /\ c=true /\ d=false.
Proof. destruct a,b,c,d; simpl;intros H;try discriminate;repeat split;reflexivity. Qed.
Lemma clear_bit b:is_zero[::b]=true ->b=false.
Proof. destruct b; simpl; intros H; [discriminate H|reflexivity]. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem flush {choices p0 p1 p2 previous input state next_input next_state last_input last_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)
 (u:edge_view choices p2 next_state last_input last_state):
 is_zero(Store.acc 9943%num(lane_store u))=false ->is_zero(Store.acc 9942%num(lane_store u))=false ->
 is_zero(Store.acc 8981%num(lane_store w))=false.
Proof.
 move=> Valid Raised.
 have Pulse:=ActualCommitPipeline.ActualCommitPipeline.valid v w u.
 rewrite Pulse in Valid.
 have[ResetW[ResetV[ClearV Fire]]]:=gates _ _ _ _ Valid.
 have SnapV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SnapW:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap w.
 have Same:Store.acc 205%num(lane_store v)=Store.acc 1297%num(lane_store v).
 { rewrite(path_value SnapV 1 205%num 2%num _ p205)(path_value SnapV 1 1297%num 2%num _ p1297). reflexivity. }
 have Reset:is_zero(Store.acc 205%num(lane_store v))=true by rewrite Same ResetV.
 have Clear:CSRPortPCFIFO.CSRPortPCFIFO.clear(lane_store v)=false.
 { rewrite(CSRPortPCWGate.CSRPortPCWGate.cancelled SnapV)in ClearV.
   exact(clear_bit _ ClearV). }
 have Trap:=ActualEventOrigin.ActualEventOrigin.trap_origin v w u Raised.
 have Redirect:=CSRPortIFUTrapCommit.CSRPortIFUTrapCommit.commit v w Reset Clear Fire Trap.
 rewrite(CSRPortPCXGate.CSRPortPCXGate.flushed SnapW)Redirect. reflexivity.
Qed.
Print Assumptions flush.
End ActualTrapCommitFlush.
