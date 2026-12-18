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
From NutFixed Require Import CSRPortInverse CSRPortInverseTable.
From NutFixed Require Import CSRPortPriority CSRPortIFUFaultInverse CSRPortIFUFaultInverseTable CSRPortInverseOverride CSRPortNonzero.
Module CSRPortIFUSlowDecode.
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
 (C.fit (Fuint 3) (decoded FunctionalUnit p s) = from_nat 3 1 \/
  C.fit (Fuint 3) (decoded FunctionalUnit p s) = from_nat 3 2) ->
 is_zero (Store.acc (fflag p) s)=true /\ Store.acc (kind p) s <> zeros 4.
Proof.
 move=> OpUnit.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0. unfold ref in E1.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 cbn [L.type_of_fexpr ref zero] in E0,E1. rewrite TU in E1. rewrite TK in E0.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 rewrite (unit_value snap) in OpUnit.
 rewrite E1 !fitted_twice in OpUnit.
 have Sync:is_zero (Store.acc (uctl p) s) = true.
 { case Flag:(is_zero (Store.acc (uctl p) s));first reflexivity.
   rewrite Flag in OpUnit. destruct OpUnit; discriminate. }
 rewrite Sync zext0 fit_uint_low in OpUnit.
 have Base:slow (Store.acc (ubase p) s).
 { apply/orP. destruct OpUnit as [H|H];[left|right];apply/eqP;exact H. }
 change (is_zero (Store.acc (CSRPortInverseOverride.CSRPortInverseOverride.uflag p) s)=true) in Sync.
 rewrite (CSRPortInverseOverride.CSRPortInverseOverride.twins snap) in Sync.
 split;first exact Sync.
 have K:is_zero (Store.acc (kctl p) s)=true.
 { change (is_zero (Store.acc (kflag p) s)=true).
   rewrite (CSRPortNonzero.CSRPortNonzero.twins snap). exact Sync. }
 have E:CSRPortPriority.CSRPortPriority.equations choices phase s te (src p) (CSRPortDecoderTable.CSRPortDecoderTable.bottom p Kind) (program p Kind).
 { move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member _ _ _ M)). }
 have W:=CSRPortIFUFaultInverse.CSRPortIFUFaultInverse.count choices phase s te (src p) _ _ E.
 rewrite CSRPortIFUFaultInverseTable.CSRPortIFUFaultInverseTable.width4
   CSRPortIFUFaultInverseTable.CSRPortIFUFaultInverseTable.function_at in W.
 rewrite E0 K zext0. change (C.fit (Fuint 4) (Store.acc (kbase p) s)<>zeros 4).
 rewrite (dut_fit_at_width _ _ W).
 exact (CSRPortIFUFaultInverseTable.CSRPortIFUFaultInverseTable.invert snap p Base).
Qed.
End Runtime.
Print Assumptions ordinary.
End CSRPortIFUSlowDecode.
