From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes.
Import ReferenceTypes.
From NutFixed Require Import ForwardNodes.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutFixed Require Import DUTAdd64Cone.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate.
From NutFixed Require Import RFPortForwardDecode.
Module RFJointCompressedRoute.
Import RFForwardDecode CSRRead RFCSRFormat.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem packet p sp :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 4 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::false;sp] ->
 Store.acc (pick p 3349%num 2921%num) s=[::false] /\
 Store.acc (pick p 3345%num 2913%num) s=C.fit (Fuint 5) (Store.acc (pick p 85737%num 84352%num) s).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (seed p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (actual p).
 have /andP [X Y]:=ctrl p.
 have [TK K]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] te s Facts Eq X.
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Y.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 have Lit:Store.acc (pick p 85479%num 84094%num) s=[::true] by rewrite V2;destruct sp.

 have [_ S1]:=read snap _ _ (n85361 p) Logic.eq_refl.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 p))).
 have [TT T0]:=read snap _ _ (n85453 p) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 rewrite /gate T.value_mux !T.value_ref in T0.
 cbn [ref gate num E.type_of_fexpr] in S1,TT,T0,A1.
 rewrite TK K in S1.
 rewrite (alternative snap p) TR in TT T0.
 rewrite TT in A1. rewrite Z in A1.
 split.
 - rewrite (path_value snap _ _ _ _ (kind p)) S1.
   by case:(is_zero (Store.acc (pick p 85456%num 84071%num) s)).
 - rewrite (path_value snap _ _ _ _ (index p)) A1 T0 Lit.
   cbn -[C.fit extract]. by rewrite ?zext0 !T.fit_idempotent.
Qed.
End Runtime.
Print Assumptions packet.
End RFJointCompressedRoute.
