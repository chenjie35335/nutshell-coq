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
From NutFixed Require Import RFPortJointField RFPortJointWBPriority CSRPortPCShortKind.
From NutFixed Require Import RFPortJointWBEvaluate CSRPortDecoderFault.
Module CSRPortPCSmallFormat.
Import CSRPortPriority.CSRPortPriority RFJointKindInverse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Import CSRPortPCShortKind.CSRPortPCShortKind.
Definition answer f:=from_nat 4 (match f with BEQZ|BNEZ=>1|J=>7|JR|JALR=>4 end).
Lemma wide f:indirect f=false ->RFJointWBEvaluate.evaluate (selector f) (opcode f) aKindend aKind=Some (answer f).
Proof. destruct f;intro H;try discriminate H;vm_compute;reflexivity. Qed.
Lemma register f:indirect f=true ->
 RFJointWBPriority.evaluate (selector f) 11 7 (zeros 5) (opcode f) aKindend aKind=Some (answer f).
Proof. destruct f;intro H;try discriminate H;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem actual f:
 CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 matches f (Store.acc 83858%num s) ->
 (indirect f=true ->extract 11 7 (Store.acc 83858%num s)<>zeros 5) ->Store.acc 85433%num s=answer f.
Proof.
 move=> Clean Pattern Valid.
 have V:size (selector f)=64 by destruct f;reflexivity.
 have Base:Store.acc (kbase true) s=answer f.
 { case E:(indirect f).
   - refine (RFJointWBPriority.priority (selector f) 11 7 (zeros 5) V choices phase s te (src true) aKindend
      (wire snap _ _ (wires true)) Logic.eq_refl (Valid E) aKind _ _ _ Pattern (register _ E)).
     move=> d e M. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member true Kind _ M)).
   refine (RFJointWBEvaluate.priority (selector f) V choices phase s te (src true) aKindend
    (wire snap _ _ (wires true)) aKind _ _ _ Pattern (wide _ E)).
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
 change (Store.acc (kind true) s=answer f). rewrite E0. by destruct f.
Qed.
End Run.
Print Assumptions actual.
End CSRPortPCSmallFormat.
