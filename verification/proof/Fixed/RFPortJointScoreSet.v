From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutProof Require DecoderMaskProjection.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import RFPortJointEntry EventPortCommit.
From NutFixed Require Import RFPortJointHazardFire RFPortJointBits RFPortJointFlushLine.
Module RFJointScoreSet.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 RFJointHazardFire.
Lemma t8431:check_wire S.table S.base 8431%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8431:chain S.table S.base regs 1 8431%num 8430%num [::94037].
Proof. vm_compute;reflexivity. Qed.
Lemma p8413:chain S.table S.base regs 1 8413%num 8412%num [::94046].
Proof. vm_compute;reflexivity. Qed.
Lemma m8412:check_node dictionary lo_module_0_stmt_93612.
Proof. vm_compute;reflexivity. Qed.
Lemma m81254:check_node dictionary lo_module_0_stmt_16730.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selected : Store.acc 81254%num s=Store.acc 8924%num s.
Proof.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93370)) Logic.eq_refl.
 have [_ B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81254)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 rewrite LoExpressionFacts.value_binary !value_ref in B. cbn [LoFirrtl.type_of_fexpr] in A,B.
 rewrite (wire snap _ _ t8979) (wire snap _ _ t8430) in A.
 rewrite (wire snap _ _ t8979) (wire snap _ _ t8431) in B.
 rewrite B A (path_value snap _ _ _ _ p8431). exact (Logic.eq_sym (RFJointEntry.comm _ _)).
Qed.
Lemma clear:Store.acc 8351%num s=[::false] -> Store.acc 8413%num s=[::false].
Proof.
 move=> Off. have [_ [A _]]:=RFJointBits.raw snap 8412%num 1072%num 0 0 m8412.
 have [_ [B _]]:=RFJointBits.raw snap 8981%num 1072%num 0 0 RFJointFlushLine.m8981.
 by rewrite (path_value snap _ _ _ _ p8413) A -B (proj1 (RFJointFlushLine.both snap)) Off.
Qed.
End Run.
Print Assumptions selected.
End RFJointScoreSet.
