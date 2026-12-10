From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDULaunchOwner MDURequestControl MscratchPhaseControl PipelineFlushCoherence EffectiveWriteIntent DUTIssueCaptureProgress.
Module MDULaunchNoFlush.
Theorem active_request_no_flush {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Active. have[FU Live]:=MDULaunchOwner.MDULaunchOwner.active_input_live_fu view Active.
 have[bit Word]:=DUTIssueCaptureProgress.ICP.connection_bit choices phase previous inputs states view 8009%num(@Eref VarOrder.T 7680%num)
 ltac:(cbn[DUTIssueCaptureProgress.ICP.wires List.In];tauto)
 ltac:(cbn[DUTIssueCaptureProgress.ICP.statements List.In];tauto).
 have LiveWord:Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite Word in Live. destruct bit;first exact Word. discriminate Live. }
 have[CSRFlush Width]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width view.
 have[flush FlushWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have Request:=MDURequestControl.MDURequestControl.fu2_input_valid view true flush FU LiveWord FlushWord.
 have Clear:Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct flush;last exact FlushWord. by rewrite Request in Active. }
 have[_ EXFlush]:=PipelineFlushCoherence.PipelineFlushCoherence.pipeline_flush_equal choices phase previous inputs states view.
 split;first exact Clear. split.
 - by rewrite EXFlush -CSRFlush.
 - by rewrite -CSRFlush.
Qed.
Print Assumptions active_request_no_flush.
End MDULaunchNoFlush.
