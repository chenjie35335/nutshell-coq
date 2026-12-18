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
From NutFixed Require Import CSRPortTrapPulse CSRPortModeConditions CSRPortAlternate CSRPortReturnActive
 CSRPortStatusEvent CSRPortSyncTrap CSRPortSyncInput EventPortSources EventPortVector
 CSRPortDecode CSRPortLegalBits FixedCSRSelect CSRPortOpcode CSRPortTransaction.
Module CSRPortEventSignal.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortModeLogic.CSRPortModeLogic
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortLegalBits.CSRPortLegalBits
 CSRPortReturnActive.CSRPortReturnActive CSRPortTransaction.CSRPortTransaction
 EventPortSources.EventPortSources EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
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
Lemma delegated y: destination y -> active y 19320%num=active y 19152%num.
Proof.
 unfold destination,active. case:(is_zero (Store.acc 19152%num y));move=> [K _];by rewrite K.
Qed.
Lemma sync x y :
 active y 11610%num=true -> active y 19315%num=true ->
 CSRPortTrapPulse.CSRPortTrapPulse.alignment x y ->
 Store.acc 77856%num x=[::false] ->
 active y 19315%num=raised (physical y) ->
 links x y -> destination y -> CSRPortSyncTrap.CSRPortSyncTrap.pc x y ->
 CSRPortSyncInput.CSRPortSyncInput.source x y.
Proof.
 move=> Commit Fault [Fields _] Quiet Decision [Pulse [Dest _]] XL PC.
 have T:active x 77895%num=true by rewrite Pulse Commit Fault.
 have F:raised (physical y)=true by rewrite -Decision.
 exact (conj (Fields Commit) (conj Quiet (conj T (conj F
   (conj (Logic.eq_trans (Dest T) (delegated y XL)) (conj XL PC)))))).
Qed.
Lemma status x y :
 active x 76042%num=false -> active y 11610%num=true -> active y 19315%num=true ->
 links x y -> Store.acc 76658%num x=Store.acc 19164%num y ->
 CSRPortStatusEvent.CSRPortStatusEvent.trap x y.
Proof.
 move=> Warm Commit Fault [Pulse [Dest _]] Priv.
 have T:active x 77895%num=true by rewrite Pulse Commit Fault.
 exact (conj Warm (conj T (conj Commit (conj Fault (conj (Dest T) Priv))))).
Qed.
Lemma returning x y :
 active y 11610%num=true -> active y 19315%num=false ->
 links x y -> (ss y=true -> active y 45115%num=false) ->
 (ss y=true -> nth false (Store.acc 76599%num x) 17=false) ->
 CSRPortStatusEvent.CSRPortStatusEvent.back x y.
Proof.
 move=> Commit Good [Pulse [_ Returns]] Unique Saved.
 have Q:active x 77895%num=false by rewrite Pulse Good andbF.
 have [U [Sret [Mret _]]]:=Returns Q.
 rewrite Commit !andTb in Sret Mret.
 have S:active x 78131%num=ss y.
 { rewrite Sret. case E:(ss y);last by rewrite andbF. by rewrite /ms (Unique E). }
 split;first exact U. split;first exact S. split;first exact Mret.
 move=> Active. rewrite S in Active. exact (conj (Unique Active) (Saved Active)).
Qed.
Lemma regular {choices phase states st te} (snap:S.snapshot choices phase states st te) x f :
 let y:=C.current_values st in
 fetched f y -> active y 19315%num=false -> links x y -> idle x.
Proof.
 move=> y [Live Code] Normal [Pulse [_ Returns]].
 have Q:active x 77895%num=false by rewrite Pulse Normal andbF.
 have [U [Sret [Mret _]]]:=Returns Q.
 have [M S0]:=no_returns snap f Code.
 unfold y in Sret, Mret. rewrite S0 andbF in Sret. rewrite M andbF in Mret.
 exact (conj U (conj Sret Mret)).
Qed.
Print Assumptions regular.
Print Assumptions returning.
Print Assumptions sync.
End CSRPortEventSignal.
