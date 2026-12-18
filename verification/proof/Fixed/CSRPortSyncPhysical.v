From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires FixedCSRPresence
 FixedCSRXLen CSRPortPlainRead CSRPortOpcode.
From NutFixed Require Import CSRPortPhysical CSRPortStored CSRPortUniform CSRPortGuardMasks CSRPortOldBank.
From NutFixed Require Import CSRPortPhysicalEvidence CSRPortSelectors CSRPortPlainAccess CSRPortWritePolicy
 CSRPortGuardPolicy CSRPortHistoryUpdate CSRPortHistoryPairs CSRPortSyncCells CSRPortSoftware.
Module CSRPortSyncPhysical.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPhysical.CSRPortPhysical
 CSRPortOpcode.CSRPortOpcode CSRPortPlainAccess.CSRPortPlainAccess CSRPortGuardPolicy.CSRPortGuardPolicy
 CSRPortSyncCells.CSRPortSyncCells CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition clean x y f n v i :=
 CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true -> match f with RW | RWI=> True | _=>nth false (CSRPortData.CSRPortData.read x v) i=false end.
Definition restriction x y f :=
 clean x y f 833 76583%num 0 /\
 clean x y f 773 76595%num 1 /\
 limits x y f 833 76583%num EPC 20529%num /\
 limits x y f 773 76595%num VEC 19340%num /\
 limits x y f 771 76589%num IRQ 21020%num /\
 limits x y f 770 76591%num EXC 21023%num.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Theorem derive f :
 CSRPortHistoryPairs.CSRPortHistoryPairs.invSync (Some s0) s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortSelectors.CSRPortSelectors.aligned x y ->
 selected y -> restriction x y f ->
 CSRPortOldBank.CSRPortOldBank.prior x y f /\ prior x y f.
Proof.
 move=> [[Trap _] [Guard _]] WB Warm [Same [Len _]] [n [Member Hit]] [Epc [Vec Conditions]].
 have Addr:=selected_address y n Len Hit.
 split.
 - unfold addresses in Member. cbn [List.In] in Member.
   destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]];last contradiction.
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.USepc f Trap Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UScause f Trap Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UMcause f Trap Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UMcounteren f Trap Warm WB Addr).
   + rewrite -E in Hit Addr. have K:=Epc Hit. destruct f;try exact Logic.I.
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.EPC RS Guard Warm WB Addr K).
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.EPC RC Guard Warm WB Addr K).
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.EPC RSI Guard Warm WB Addr K).
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.EPC RCI Guard Warm WB Addr K).
   + rewrite -E in Hit Addr. have K:=Vec Hit. destruct f;try exact Logic.I.
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.VEC RS Guard Warm WB Addr K).
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.VEC RC Guard Warm WB Addr K).
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.VEC RSI Guard Warm WB Addr K).
     * exact (guarded v w u CSRPortGuardMasks.CSRPortGuardMasks.VEC RCI Guard Warm WB Addr K).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UMideleg f Guard Warm WB Addr).
   + rewrite -E in Hit Addr. exact (unmasked v w u CSRPortUniform.CSRPortUniform.UMedeleg f Guard Warm WB Addr).
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.USepc (Logic.eq_trans Same (selected_address y 321 Len H))).
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UScause (Logic.eq_trans Same (selected_address y 322 Len H))).
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UMcause (Logic.eq_trans Same (selected_address y 834 Len H))).
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UMcounteren (Logic.eq_trans Same (selected_address y 774 Len H))).
 split;first exact (fun H _=>guarded_dut v CSRPortGuardMasks.CSRPortGuardMasks.EPC (Logic.eq_trans Same (selected_address y 833 Len H))).
 split;first exact (fun H _=>guarded_dut v CSRPortGuardMasks.CSRPortGuardMasks.VEC (Logic.eq_trans Same (selected_address y 773 Len H))).
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UMideleg (Logic.eq_trans Same (selected_address y 771 Len H))).
 split;first exact (fun H _=>unmasked_dut v CSRPortUniform.CSRPortUniform.UMedeleg (Logic.eq_trans Same (selected_address y 770 Len H))).
 exact Conditions.
Qed.
End Pair.
Print Assumptions derive.
End CSRPortSyncPhysical.
