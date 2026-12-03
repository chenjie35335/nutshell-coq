From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane DUTDecodedQueueStallADDOperands DUTDecodedQueueStallControlHistory ADDRawControlChecker DUTAddOperandDecodeFlow DUTQueueTailStallFlow.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Theorem decoded_add_five_views_checker choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2)
 (v3:V.edge_view choices p3 s2 i3 s3)
 (v4:V.edge_view choices p4 s3 i4 s4) ex1 wb1 ex2 wb2 ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_frontier ->
 Store.acc identifier (L.lane_store v0)=word) ->
 Store.acc (314%num) (L.lane_store v0)=from_nat 2 0 ->
 Store.acc (2223%num) (L.lane_store v0)=from_nat 1 1 ->
 Store.acc (2%num) (L.lane_store v0)=[::false] ->
 (forall identifier typ word, List.In (identifier,(typ,word))
   (queue_tail_stall_frontier false false ready0 ready1 valid0 valid1 f0 f2 f3) ->
   Store.acc identifier (L.lane_store v0)=word) ->
 is_zero(Store.acc (8324%num) (L.lane_store v1))=false ->
 Store.acc (46007%num) (L.lane_store v1)=[::ex1] ->
 Store.acc (46181%num) (L.lane_store v1)=[::wb1] ->
 Store.acc (46006%num) (L.lane_store v1)=[::ex2] ->
 Store.acc (46130%num) (L.lane_store v1)=[::wb2] ->
 OX_R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 OX_R.eval_module choices p3 1 [::lo_module_0] (0%num) [::] s2 i3 false = Some s3 ->
 OX_R.eval_module choices p4 1 [::lo_module_0] (0%num) [::] s3 i4 false = Some s4 ->
 is_zero(Store.acc (8256%num) (L.lane_store v2))=false ->
 is_zero(Store.acc (1297%num) (L.lane_store v2))=true ->
 is_zero(Store.acc (8320%num) (L.lane_store v2))=true ->
 is_zero(Store.acc (8144%num) (L.lane_store v3))=true ->
 is_zero(Store.acc (7922%num) (L.lane_store v3))=true ->
 Store.acc (9626%num) (L.lane_store v4)=[::true;true] ->
 to_Zpos(low 64 (if ex1 then Store.acc (8017%num) (L.lane_store v1)
 else if wb1 then Store.acc (8025%num) (L.lane_store v1)
 else Store.acc (45960%num) (L.lane_store v1))) =
 to_Zpos(Store.acc (9759%num) (L.lane_store v4)) ->
 to_Zpos(low 64 (if ex2 then Store.acc (8017%num) (L.lane_store v1)
 else if wb2 then Store.acc (8025%num) (L.lane_store v1)
 else Store.acc (45957%num) (L.lane_store v1))) =
 to_Zpos(Store.acc (9757%num) (L.lane_store v4)) ->
 Store.acc (8768%num) (L.lane_store v4)=[::true].
Proof.
 move=> No0 No1 Decoded Head Valid Reset TailValues Capture Ex1 Wb1 Ex2 Wb2
 Run2 Run3 Run4 Commit Reset2 Flush ResetRF ResetCommit Privilege Left Right.
 have [Operand1 Operand2]:=decoded_queue_with_stalled_tail_to_add_operands
 choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2
 ex1 wb1 ex2 wb2 ready0 ready1 valid0 valid1 f0 f2 f3
 No0 No1 Decoded Head Valid Reset TailValues Capture Ex1 Wb1 Ex2 Wb2.
 have [Op [Fu [Dest [Wen Inst]]]]:=decoded_queue_stalled_add_controls_three_views
 choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2
 ready0 ready1 valid0 valid1 f0 f2 f3
 No0 No1 Decoded Head Valid Reset TailValues Capture.
 have LeftAligned:to_Zpos(Store.acc (41619%num) (L.lane_store v2)) =
 to_Zpos(Store.acc (9759%num) (L.lane_store v4)) by rewrite Operand1.
 have RightAligned:to_Zpos(Store.acc (41618%num) (L.lane_store v2)) =
 to_Zpos(Store.acc (9757%num) (L.lane_store v4)) by rewrite Operand2.
 exact (add_three_views_raw_control_checker choices p2 p3 p4 s1 i2 s2 i3 s3 i4 s4
 v2 v3 v4 Run2 Run3 Run4 Inst Op Commit Reset2 Flush Fu Dest Wen
 ResetRF ResetCommit Privilege LeftAligned RightAligned).
Qed.
Print Assumptions decoded_add_five_views_checker.
