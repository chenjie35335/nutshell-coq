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
Module RFJointPCPacket.
Import CSRRead RFCSRFormat RFForwardDecode.
Lemma bits p : check_type_targets [::pick p 85729%num 84344%num] (Fuint 1)
 (propagate_node_types (controls p) (frontier_type_table [::])).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma first p : hit (pick p 85455%num 84070%num) (ref (pick p 85729%num 84344%num)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma equal p:hit (pick p 85728%num 84343%num) (bin (Bcomp Beq) (ref (pick p 85455%num 84070%num)) (num 1 [::true])).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma bit_type p : TE.vtyp (pick p 85729%num 84344%num) te=Fuint 1.
Proof.
 apply (checked_type_targets_sound [::] (controls p) [::pick p 85729%num 84344%num] (Fuint 1) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s (controls p)).
   exact (equations snap _ (actual p)).
 - exact (bits p).
 - by left.
Qed.
Theorem address p :
 Store.acc (pick p 3349%num 2921%num) s=[::true] ->
 Store.acc (pick p 3345%num 2913%num) s=zeros 5.
Proof.
 move=> Kind.
 have [TK VK]:=read snap _ _ (first p) Logic.eq_refl.
 rewrite /ref T.value_ref in VK. cbn [ref E.type_of_fexpr] in TK,VK.
 rewrite (bit_type p) in TK VK.
 have Len:size (Store.acc (pick p 85455%num 84070%num) s)= 1
   by rewrite VK T.fit_uint_low size_low.
 have [_ S1]:=read snap _ _ (n85361 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 cbn [ref gate num E.type_of_fexpr] in S1. rewrite TK in S1.
 rewrite (path_value snap _ _ _ _ (kind p)) S1 in Kind.
 have K:Store.acc (pick p 85455%num 84070%num) s=[::true].
 { case D:(Store.acc (pick p 85455%num 84070%num) s)=>[|b [|c t]] in Len Kind *;try discriminate.
   case:(is_zero (Store.acc (pick p 85456%num 84071%num) s)) in Kind;destruct b;try discriminate;reflexivity. }
 have [_ Z]:=read snap _ _ (equal p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in Z.
 cbn [ref E.type_of_fexpr num] in Z. rewrite TK K in Z.
 change (Store.acc (pick p 85728%num 84343%num) s=[::true]) in Z.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 p))).
 have [TT T0]:=read snap _ _ (n85453 p) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 cbn [ref gate num E.type_of_fexpr] in TT,A1.
 rewrite (alternative snap p) TR in TT. rewrite TT Z in A1.
 by rewrite (path_value snap _ _ _ _ (index p)) A1.
Qed.
End Runtime.
Print Assumptions address.
End RFJointPCPacket.
