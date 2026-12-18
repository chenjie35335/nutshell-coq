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
Module RFForwardDecode.
Import CSRRead RFCSRFormat.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Module P:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.
Definition path5 := [::lo_module_0_stmt_11274;lo_module_0_stmt_11208;lo_module_0_stmt_11275;lo_module_0_stmt_11286;lo_module_0_stmt_11209;lo_module_0_stmt_11276;lo_module_0_stmt_11287;lo_module_0_stmt_11210;lo_module_0_stmt_11277;
 lo_module_0_stmt_11288;lo_module_0_stmt_11211;lo_module_0_stmt_11278;lo_module_0_stmt_11289;lo_module_0_stmt_11212;lo_module_0_stmt_11279;lo_module_0_stmt_11290;lo_module_0_stmt_11222;lo_module_0_stmt_11223;
 lo_module_0_stmt_11230;lo_module_0_stmt_11224;lo_module_0_stmt_11231;lo_module_0_stmt_11225;lo_module_0_stmt_11232;lo_module_0_stmt_11226;lo_module_0_stmt_11233;lo_module_0_stmt_11227;lo_module_0_stmt_11234;
 lo_module_0_stmt_11228;lo_module_0_stmt_11235;lo_module_0_stmt_11229;lo_module_0_stmt_11236;lo_module_0_stmt_11280;lo_module_0_stmt_11281;lo_module_0_stmt_11291;lo_module_0_stmt_11246;lo_module_0_stmt_11247;
 lo_module_0_stmt_11254;lo_module_0_stmt_11248;lo_module_0_stmt_11255;lo_module_0_stmt_11249;lo_module_0_stmt_11256;lo_module_0_stmt_11250;lo_module_0_stmt_11257;lo_module_0_stmt_11251;lo_module_0_stmt_11258;
 lo_module_0_stmt_11252;lo_module_0_stmt_11259;lo_module_0_stmt_11253;lo_module_0_stmt_11260;lo_module_0_stmt_11282;lo_module_0_stmt_11283;lo_module_0_stmt_11292;lo_module_0_stmt_11284;lo_module_0_stmt_11293;
 lo_module_0_stmt_11285;lo_module_0_stmt_11294;lo_module_0_stmt_11353;lo_module_0_stmt_12821;lo_module_0_stmt_12755;lo_module_0_stmt_12822;lo_module_0_stmt_12833;lo_module_0_stmt_12756;lo_module_0_stmt_12823;
 lo_module_0_stmt_12834;lo_module_0_stmt_12757;lo_module_0_stmt_12824;lo_module_0_stmt_12835;lo_module_0_stmt_12758;lo_module_0_stmt_12825;lo_module_0_stmt_12836;lo_module_0_stmt_12759;lo_module_0_stmt_12826;
 lo_module_0_stmt_12837;lo_module_0_stmt_12769;lo_module_0_stmt_12770;lo_module_0_stmt_12777;lo_module_0_stmt_12771;lo_module_0_stmt_12778;lo_module_0_stmt_12772;lo_module_0_stmt_12779;lo_module_0_stmt_12773;
 lo_module_0_stmt_12780;lo_module_0_stmt_12774;lo_module_0_stmt_12781;lo_module_0_stmt_12775;lo_module_0_stmt_12782;lo_module_0_stmt_12776;lo_module_0_stmt_12783;lo_module_0_stmt_12827;lo_module_0_stmt_12828;
 lo_module_0_stmt_12838;lo_module_0_stmt_12793;lo_module_0_stmt_12794;lo_module_0_stmt_12801;lo_module_0_stmt_12795;lo_module_0_stmt_12802;lo_module_0_stmt_12796;lo_module_0_stmt_12803;lo_module_0_stmt_12797;
 lo_module_0_stmt_12804;lo_module_0_stmt_12798;lo_module_0_stmt_12805;lo_module_0_stmt_12799;lo_module_0_stmt_12806;lo_module_0_stmt_12800;lo_module_0_stmt_12807;lo_module_0_stmt_12829;lo_module_0_stmt_12830;
 lo_module_0_stmt_12839;lo_module_0_stmt_12831;lo_module_0_stmt_12840;lo_module_0_stmt_12832;lo_module_0_stmt_12841;lo_module_0_stmt_12900].
Definition controls (p:bool) := if p then [::lo_module_0_stmt_11162;lo_module_0_stmt_11170;lo_module_0_stmt_11163;lo_module_0_stmt_11171;lo_module_0_stmt_11178;lo_module_0_stmt_11164;lo_module_0_stmt_11172;lo_module_0_stmt_11179;lo_module_0_stmt_11165;
 lo_module_0_stmt_11173;lo_module_0_stmt_11180;lo_module_0_stmt_11166;lo_module_0_stmt_11174;lo_module_0_stmt_11181;lo_module_0_stmt_11167;lo_module_0_stmt_11175;lo_module_0_stmt_11182;lo_module_0_stmt_11168;
 lo_module_0_stmt_11176;lo_module_0_stmt_11183;lo_module_0_stmt_11169;lo_module_0_stmt_11177;lo_module_0_stmt_11184;lo_module_0_stmt_11359;lo_module_0_stmt_11360] else [::lo_module_0_stmt_12709;lo_module_0_stmt_12717;lo_module_0_stmt_12710;lo_module_0_stmt_12718;lo_module_0_stmt_12725;lo_module_0_stmt_12711;lo_module_0_stmt_12719;lo_module_0_stmt_12726;lo_module_0_stmt_12712;
 lo_module_0_stmt_12720;lo_module_0_stmt_12727;lo_module_0_stmt_12713;lo_module_0_stmt_12721;lo_module_0_stmt_12728;lo_module_0_stmt_12714;lo_module_0_stmt_12722;lo_module_0_stmt_12729;lo_module_0_stmt_12715;
 lo_module_0_stmt_12723;lo_module_0_stmt_12730;lo_module_0_stmt_12716;lo_module_0_stmt_12724;lo_module_0_stmt_12731;lo_module_0_stmt_12906;lo_module_0_stmt_12907]. 
Lemma checked : all (check_node dictionary) path5.
Proof. vm_compute. reflexivity. Qed.
Lemma wide p : check_type_targets [::pick p 85737%num 84352%num] (Fuint 5)
 (propagate_node_types path5 (frontier_type_table [::])).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma actual p : all (check_node dictionary) (controls p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma ctrl p :
 VT.check_typed_value_target (pick p 85455%num 84070%num) (Fuint 1) [::false] (V.run_value_flow (seed p) (controls p)) &&
 V.check_value_target (pick p 85728%num 84343%num) [::false] (V.run_value_flow (seed p) (controls p)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma n85361 p : hit (pick p 85379%num 83993%num) (gate (ref (pick p 85456%num 84071%num)) blank (ref (pick p 85455%num 84070%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma n85718 p : hit (pick p 85736%num 84351%num) (@Eprim_unop VarOrder.T (Uextr 19 15) (ref (pick p 83858%num 83813%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma n85453 p : hit (pick p 85471%num 84086%num) (gate (ref (pick p 85479%num 84094%num)) (ref (pick p 85737%num 84352%num)) (ref (pick p 85736%num 84351%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma n85357 p : hit (pick p 85375%num 83989%num) (gate (ref (pick p 85728%num 84343%num)) blank (ref (pick p 85471%num 84086%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma kind p : chain S.table S.base regs 1 (pick p 3349%num 2921%num) (pick p 85379%num 83993%num)
 (if p then [::15749;13363;11754] else [::15805;13419;13301]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma index p : chain S.table S.base regs 5 (pick p 3345%num 2913%num) (pick p 85375%num 83989%num)
 (if p then [::15753;13367;11758] else [::15809;13423;13305]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls path5.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma alternative p : TE.vtyp (pick p 85737%num 84352%num) te=Fuint 5.
Proof.
 apply (checked_type_targets_sound [::] path5 [::pick p 85737%num 84352%num] (Fuint 5) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s path5).
   exact (equations snap _ checked).
 - exact (wide p).
 - by left.
Qed.
Theorem packet p :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 4 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 3349%num 2921%num) s=[::false] /\
 Store.acc (pick p 3345%num 2913%num) s=extract 19 15 (Store.acc (pick p 83858%num 83813%num) s).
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
 change (Store.acc (pick p 85479%num 84094%num) s=[::false]) in V2.

 have [_ S1]:=read snap _ _ (n85361 p) Logic.eq_refl.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 p))).
 have [TT T0]:=read snap _ _ (n85453 p) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 rewrite /gate T.value_mux !T.value_ref in T0.
 cbn [ref gate num E.type_of_fexpr] in S1,TT,T0,A1.
 rewrite TK K in S1.
 rewrite (alternative p) TR in TT T0.
 rewrite TT in A1. match type of A1 with ?T => idtac T end. rewrite Z in A1.
 split.
 - rewrite (path_value snap _ _ _ _ (kind p)) S1.
   by case:(is_zero (Store.acc (pick p 85456%num 84071%num) s)).
 - rewrite (path_value snap _ _ _ _ (index p)) A1 T0 V2 R1.
   cbn -[C.fit extract]. rewrite ?zext0 !T.fit_idempotent.
   apply T.fit_at_width. by rewrite size_extract.
Qed.
End Runtime.
Print Assumptions packet.
End RFForwardDecode.
