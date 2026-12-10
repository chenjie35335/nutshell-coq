From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require EXWBCheckerTokenStep PipelineEmptyWBNoFlush.
Module PipelineEmptyWBTokenNoFlush.
Theorem no_wb_token_no_flush {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) tokens :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (ActualRegisterLane.ActualRegisterLane.lane_store view) tokens ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None ->
 Store.acc 7951%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\
 Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> [_ [Valid _]] Empty.
 rewrite Empty in Valid. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied] in Valid.
 apply(PipelineEmptyWBNoFlush.PipelineEmptyWBNoFlush.empty_wb_no_flush view).
 rewrite(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean view) -Valid. reflexivity.
Qed.
Print Assumptions no_wb_token_no_flush.
End PipelineEmptyWBTokenNoFlush.
