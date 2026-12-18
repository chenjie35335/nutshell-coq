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
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortModeConditions CSRPortReturnBoundary CSRPortReturnSix CSRPortUnitRetire
 CSRPortTrapPulse CSRPortReturnActive CSRPortPlainIdle CSRPortPlainOther CSRPortTransaction CSRPortOpcode
 CSRPortDecode CSRPortLegalBits FixedCSRSelect CSRPortAlternate.
Module CSRPortModeRetire.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeTime.CSRPortModeTime CSRPortModeLogic.CSRPortModeLogic CSRPortModeConditions.CSRPortModeConditions
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortLegalBits.CSRPortLegalBits
 CSRPortReturnActive.CSRPortReturnActive CSRPortReturnBoundary.CSRPortReturnBoundary.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma no_returns {choices phase states st te} (snap:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in
 opcode (Store.acc 19145%num y)=literal32 f -> ms y=false /\ ss y=false.
Proof.
 move=> y Code.
 have Sel:FixedCSRSelect.FixedCSRSelect.active y (mapped f)=true.
 { unfold FixedCSRSelect.FixedCSRSelect.active.
   have E:FixedCSRSelect.FixedCSRSelect.literal32 (mapped f)=literal32 f by destruct f.
   rewrite E. change ((literal32 f==opcode (Store.acc 19145%num y))=true).
   by rewrite Code eqxx. }
 have [A [B [D [E [G [H [I0 [J [K L]]]]]]]]]:=CSRPortAlternate.CSRPortAlternate.closed snap (mapped f) Sel.
 unfold y,ms,ss,active. by rewrite K L.
Qed.
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) x y :=
 active x 76042%num=false ->
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y /\
 (active y 11610%num=true -> active y 19315%num=true ->
  norm (Store.acc 76591%num x)=Store.acc 21023%num y) /\
 (active y 11610%num=true -> active y 19315%num=false ->
  (CSRPortPlainOther.CSRPortPlainOther.unrelated y \/ Store.acc 8366%num x=zeros 7) ->
  packet x y).
Theorem controls choices inputs result :
 generated_lo_run choices inputs=Some result ->
 windows choices inputs source -> windows choices inputs conditions.
Proof.
 move=> Run Ledger start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB Clear.
 have [Align [Deleg Ret]]:=Ledger _ _ _ _ _ _ _ _ _ _ v w u Init Split Trace EX Mid WB Clear.
 split;first exact Align. split;first exact Deleg. move=> Quiet.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case Live:(active (lane_store u) 11610%num).
 - have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
   rewrite Quiet Live andTb in Pulse.
   have Residual:=Ret Live (Logic.eq_sym Pulse).
   case:(CSRPortPlainIdle.CSRPortPlainIdle.classify (lane_store u))=>[Away|[f Fetch]].
   + exact (enabled SV SU Live (Residual (or_introl Away))).
   case Z:(Store.acc 8366%num (lane_store v) == zeros 7).
   + exact (enabled SV SU Live (Residual (or_intror (eqP Z)))).
   have NZ:Store.acc 8366%num (lane_store v)<>zeros 7 by move=> Eq;rewrite Eq eqxx in Z.
   have Op:=CSRPortReturnSix.CSRPortReturnSix.operation v w u _ _ _ f Init Trace EX WB Fetch NZ.
   have [UU [SS MM]]:=six SV f Op.
   have [M S0]:=no_returns SU f (proj2 Fetch).
   rewrite /returns M S0 /lane_store UU SS MM.
   rewrite !andbF. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;discriminate]]].
 apply (off _ _ Live). apply (quiet SV).
 have MidSample:LoRunPrefixSamples.LoRunPrefixSamples.samples inputs = cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have [Next [MidAt _]]:=timing _ _ _ _ _ _ Run MidSample.
 have Low:C.lookup 2%num i1=Some [::false].
 { rewrite MidAt. have L:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Next.
   rewrite size_rcons in L |- *. exact L. }
 unfold ready,active. case E:(is_zero (Store.acc 76041%num (C.current_values (view_state v))));first reflexivity.
 have Contr:=CSRPortUnitRetire.CSRPortUnitRetire.forward v w u Clear Mid Low E.
 by rewrite Live in Contr.
Qed.
Print Assumptions controls.
End CSRPortModeRetire.
