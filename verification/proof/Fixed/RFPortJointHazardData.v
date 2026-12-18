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
From NutFixed Require Import RFPortJointHazardFire RFPortJointWBEnable.
Module RFJointHazardData.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 RFJointHazardFire.
Lemma p8421:chain S.table S.base regs 1 8421%num 8363%num [::94042;23200].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Theorem data {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in
 Store.acc 8409%num s=[::true] -> Store.acc 81261%num s=Store.acc 8363%num s.
Proof.
 move=> s Live.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m16476)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A. cbn [LoFirrtl.type_of_fexpr] in A.
 rewrite (wire snap _ _ t8421) (wire snap _ _ t8423) in A.
 have W:size (Store.acc 8363%num s) = 1
    by rewrite /s (path_value snap _ _ _ _ RFJointWBEnable.p8363) fit_uint_low size_low.
 rewrite A (path_value snap _ _ _ _ p8421) (path_value snap _ _ _ _ p8423) Live.
 unfold s in W |- *. generalize W. generalize (Store.acc 8363%num (C.current_values state)).
 by case=>[|[] [|a xs]].
Qed.
Print Assumptions data.
End RFJointHazardData.
