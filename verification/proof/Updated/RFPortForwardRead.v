From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutUpdated Require Import DUTAdd64Cone.
From NutUpdated Require Import RFPortForwardTypes RFPortForwardSelect RFPortForwardBank RFPortForwardMux RFPortCSRPrefix.
Module RFForwardRead.
Import CSRRead RFForwardBank RFForwardSelectors.
Module W:=RFForwardTypes.
Definition zero_guard right : VarOrder.T := if right then (81298%num) else (81349%num).
Definition gated_output right : VarOrder.T := if right then (81293%num) else (81343%num).
Lemma zero_comparison_value te store source index :
 TE.vtyp source te = Fuint 5 -> Store.acc source store = from_nat 5 index -> index < 32 ->
 LoCircuit.LoCircuit.value
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T source)
   (@Econst VarOrder.T (Fuint 1) [::false])) store te = [::index == 0].
Proof.
 intros SourceType Value Bound.
 rewrite LoExpressionFacts.value_binary.
 cbn [LoFirrtl.type_of_fexpr].
 rewrite SourceType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite size_from_nat.
 change ([::from_nat 5 index == from_nat 5 0] = [::index == 0]).
 by rewrite (RFReadComparison.RFReadComparison.encoded_five_equal index 0 Bound Logic.eq_refl).
Qed.


Local Opaque DAC.fit.
Lemma operand_zero_gate_node choices phase path te store sink guard source enabled :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Econst VarOrder.T (Fuint 1) [::false])
 (@Eref VarOrder.T source)) ->
 TE.vtyp source te = Fuint 64 ->
 Store.acc guard store = [::enabled] ->
 TE.vtyp sink te = Fuint 64 /\
 Store.acc sink store = operand_mask64 (~~enabled) (Store.acc source store).
Proof.
 move=> Equation SourceType Guard.
 have [NodeType Value] := dut_add64_node_legacy_value _ _ _ _ _ _ _ Equation (Logic.eq_refl true).
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in NodeType, Value.
 rewrite SourceType in NodeType Value.
 split; first exact NodeType.
 unfold DAC.value in Value.
 cbn[DAC.L.eval_fexpr DAC.L.type_of_fexpr] in Value.
 rewrite SourceType in Value.
 cbn in Value.
 rewrite ?zext0 in Value.
 rewrite Guard in Value.
 destruct enabled; cbn[operand_mask64 is_zero] in Value |- *.
 - rewrite Value. reflexivity.
 - rewrite Value dut_fit_uint_low. reflexivity.
Qed.
Print Assumptions operand_zero_gate_node.

Local Transparent DAC.fit.
Lemma guard p : hit (zero_guard p) (bin (Bcomp Beq) (ref (src p)) blank).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma zero p : hit (gated_output p) (gate (ref (zero_guard p)) blank (ref (read_output p))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma unmasked p : hit (read_output p) (ref (mux_identifier p 31)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary.
Definition bank_value p s :=
 let i:=to_nat (Store.acc (src p) s) in
 if i==0 then zeros 64 else low 64 (Store.acc (RFTrace.bank i) s).
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma guard_value p i : Store.acc (src p) s=from_nat 5 i -> i<32 ->
 Store.acc (zero_guard p) s=[::i==0].
Proof.
 move=> Code Bound. have [_ E0]:=read snap _ _ (guard p) Logic.eq_refl.
 unfold bin,ref,blank,num in E0.
 rewrite (zero_comparison_value te s _ _ (src_t snap p) Code Bound) in E0.
 exact E0.
Qed.
Lemma actual p : Store.acc (gated_output p) s=bank_value p s.
Proof.
 have Size:=index_width snap p.
 have Enc:=from_nat_to_nat (Store.acc (src p) s). rewrite Size in Enc.
 have Bound:=to_nat_bounded (Store.acc (src p) s). rewrite Size in Bound.
 unfold bank_value. set i:=to_nat _ in Enc,Bound |- *.
 have Guard:=guard_value p i (esym Enc) Bound.
 have Out:shape te (read_output p) by destruct p;[exact (W.t81297 snap)|exact (W.t81348 snap)].
 have Root:shape te (mux_identifier p 31) by destruct p;[exact (W.t81299 snap)|exact (W.t81350 snap)].
 have G:=S.nodes snap (gated_output p) _ (find_member _ (zero p)).
 have [_ Value]:=operand_zero_gate_node _ _ _ _ _ _ _ _ _ G Out Guard.
 have [_ U]:=CSRPrefix.alias snap _ _ (unmasked p) Root.
 rewrite Value. case Z:(i==0);first reflexivity.
 have Pos:0<i by rewrite lt0n Z.
 have Data:=lookup snap p i Pos Bound (esym Enc) 31 Bound Logic.eq_refl.
 rewrite U Data /operand_mask64 T.fit_uint_low. exact (Logic.eq_trans (CSRPrefix.trim _) (CSRPrefix.trim _)).
Qed.
End Actual.
Print Assumptions actual.
End RFForwardRead.
