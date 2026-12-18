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
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderFault CSRPortDecoderOverride.
From NutFixed Require Import CSRPortIFUIntrFlags CSRPortEventClear.
From NutFixed Require Import CSRPortPriority CSRPortIFUFaultInverse CSRPortIFUFaultInverseTable CSRPortInverseOverride CSRPortNonzero.
Module CSRPortPCOverrideClean.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.

Import CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Import CSRPortDecoderOverride.CSRPortDecoderOverride CSRPortIFUFaultInverse.CSRPortIFUFaultInverse.
Theorem ordinary p :
 C.fit (Fuint 3) (decoded FunctionalUnit p s)<>from_nat 3 3 ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear p s.
Proof.
 move=> OpUnit.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref in E1.
 rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr ref zero] in E1. rewrite TU in E1.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 rewrite (unit_value snap) in OpUnit.
 rewrite E1 !fitted_twice in OpUnit.
 have Sync:is_zero (Store.acc (uctl p) s) = true.
 { case Flag:(is_zero (Store.acc (uctl p) s));first reflexivity.
   rewrite Flag in OpUnit. exfalso. apply OpUnit. reflexivity. }
 change (is_zero (Store.acc (CSRPortInverseOverride.CSRPortInverseOverride.uflag p) s)=true) in Sync.
 rewrite (CSRPortInverseOverride.CSRPortInverseOverride.twins snap) in Sync.
 have [I [A P]]:=CSRPortIFUIntrFlags.CSRPortIFUIntrFlags.silent snap p Sync.
 apply (CSRPortEventClear.CSRPortEventClear.clear snap p).
 split;first by rewrite I.
 exact (conj A P).
Qed.
End Runtime.
Print Assumptions ordinary.
End CSRPortPCOverrideClean.
