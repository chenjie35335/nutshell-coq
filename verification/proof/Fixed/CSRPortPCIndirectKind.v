From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import RFPortJointKindInverse CSRPortPriority CSRPortDecoderOverride.
From NutFixed Require Import RFPortJointField.
From NutFixed Require Import RFPortJointWBEvaluate CSRPortDecoderFault.
From NutFixed Require Import CSRPortPCIndirectHit.
Module CSRPortPCIndirectKind.
Import CSRPortPriority.CSRPortPriority RFJointKindInverse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Definition test:=zext 32 (CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.test_bits).
Definition literal_i:=zext 32 (CSRPortPCIndirectHit.CSRPortPCIndirectHit.padded CSRPortPCIndirectHit.CSRPortPCIndirectHit.value_bits).
Definition answer:=from_nat 4 4.
Lemma lookup:RFJointWBEvaluate.evaluate test literal_i aKindend aKind=Some answer.
Proof. vm_compute;reflexivity. Qed.
Lemma length x:CSRPortPCIndirectHit.CSRPortPCIndirectHit.matches x ->extract 1 0 x=[::true;true].
Proof.
 move=> H.
 have Low:extract 1 0 test=ones 2 by reflexivity.
 have Q:=DecoderMaskExtract.fitted_masked_match_field 1 0 64 x test literal_i Logic.eq_refl Low H.
 by rewrite Q.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual:
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 CSRPortPCIndirectHit.CSRPortPCIndirectHit.matches (Store.acc 83858%num s) ->Store.acc 85433%num s=answer.
Proof.
 move=> Clean Pattern.
 have V:size test=64 by reflexivity.
 have Base:Store.acc (kbase true) s=answer.
 { refine (RFJointWBEvaluate.priority test V choices phase s te (src true) aKindend
    (wire snap _ _ (wires true)) aKind _ _ _ Pattern lookup).
   move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true Kind _ M)). }
 have Flag:=proj1 (CSRPortDecoderFault.CSRPortDecoderFault.normal snap true Clean).
 change (is_zero (Store.acc (kctl true) s)=true) in Flag.
 pose p:=true.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by unfold p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortDecoderOverride.CSRPortDecoderOverride.member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 unfold ref,zero in E0.
 rewrite value_mux !value_ref value_literal in E0.
 cbn [L.type_of_fexpr ref zero] in E0. rewrite TK in E0.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 unfold p in E0. rewrite Flag Base in E0.
 change (Store.acc (kind true) s=answer). rewrite E0. reflexivity.
Qed.
End Run.
Print Assumptions actual.
End CSRPortPCIndirectKind.
