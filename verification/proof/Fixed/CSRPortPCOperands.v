From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutProof Require ValueFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate.
From NutFixed Require Import CSRPortPCNormal RFPortCSRInputs CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush.
Module CSRPortPCOperands.
Import CSRRead RFCSRFormat RFCSRImmediate CSRPortPCNormal.CSRPortPCNormal
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Lemma gate7 p:F.check_value_target (RFCSRFormat.pick p 85378%num 83992%num) [::true] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma clear7 p:F.check_value_target (RFCSRFormat.pick p 85726%num 84341%num) [::false] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma fields7 p : Store.acc (RFCSRFormat.pick p 85433%num 84048%num) s=from_nat 4 7 ->
 Store.acc (RFCSRFormat.pick p 85378%num 83992%num) s=[::true] /\ Store.acc (RFCSRFormat.pick p 85374%num 83988%num) s=zeros 5.
Proof.
 move=> Kind. split; first exact (fire snap p 7 _ _ Kind (gate7 p)).
 have [_ V]:=read snap _ _ (n85356 p) Logic.eq_refl.
 rewrite /gate T.value_mux T.value_ref (fire snap p 7 _ _ Kind (clear7 p)) in V.
 cbn [ref E.type_of_fexpr blank num] in V. rewrite (types snap _ _ (t85707 p)) in V. exact V.
Qed.
Theorem packet p (jump:bool): Store.acc (RFCSRFormat.pick p 85433%num 84048%num) s=from_nat 4 (if jump then 7 else 4) ->
 decoded SrcKind p s=[::true] /\ decoded RfSrc p s=zeros 5.
Proof.
 move=> Kind.
 have [K Z]:Store.acc (RFCSRFormat.pick p 85378%num 83992%num) s=[::true] /\ Store.acc (RFCSRFormat.pick p 85374%num 83988%num) s=zeros 5.
 { destruct jump;[exact (fields7 p Kind)|exact (fields snap p Kind)]. }
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rkind p).
 have B:=path_value snap _ _ _ _ (RFCSRInputs.rsource p).
 rewrite K in A. rewrite Z in B.
 unfold decoded, fitted. unfold CSRPortDecoderPaths.CSRPortDecoderPaths.entry in A,B.
 rewrite A B. split; reflexivity.
Qed.
End Runtime.
Print Assumptions packet.
End CSRPortPCOperands.
