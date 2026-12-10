From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MisaImmediateEpochInvariant MisaLagNextRelation MisaOriginalEnable MisaOriginalEnableBindings MstatusEnabledCheckerOwner MisaOldStateFeedback MisaRegisterObservation CSRResetBubbles ActualReferenceReset ActualReferenceResetBindings ParameterizedRFTransitionCone GPRPhaseOriginalBindings MscratchWriteOwnerZero.
Module MisaEpochOriginalAssertion.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=MisaOriginalEnableBindings.MisaOriginalEnableBindings.
Module T:=GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.
Module R:=MisaLagNextRelation.MisaLagNextRelation.
Module E:=MisaImmediateEpochInvariant.MisaImmediateEpochInvariant.
Lemma guard_canonical:T.canonical_field 8705%num=true.
Proof. vm_compute;reflexivity. Qed.
Lemma predicate_canonical:T.canonical_field 8704%num=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids.
Ltac member:=apply B.pending;unfold B.statements;cbn[List.In];tauto.
Lemma enable_bits choices phase state:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable state ->
 C.fit(Fuint 1)(Store.acc 8603%num(C.current_values state))=[::true] /\
 C.fit(Fuint 1)(Store.acc 8705%num(C.current_values state))=[::true].
Proof.
 move=>[_ Value].
 have GT:=T.canonical_type 8705%num guard_canonical.
 have CT:=X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type.
 change(F.formal_value choices phase[::](F.PropertyEnable 44)lo_assert_44_enable(C.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 remember X0TypeEnvironment.X0TypeEnvironment.canonical_types as table eqn:Table.
 rewrite(F.invalid_free_value lo_assert_44_enable choices phase[::](F.PropertyEnable 44)(C.current_values state)table Logic.eq_refl)in Value.
 unfold lo_assert_44_enable in Value. rewrite !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CT GT in Value.
 change(Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8603%num(C.current_values state)))(Store.acc 8705%num(C.current_values state)))[::true])=Some[::true])in Value.
 remember(Store.acc 8603%num(C.current_values state))as commit.
 remember(Store.acc 8705%num(C.current_values state))as guard.
 cbn[LoFirrtl.ebinop_op]in Value.
 destruct commit as[|bit tail];destruct guard as[|guardbit guardtail];try discriminate Value.
 all:try(destruct bit);try(destruct guardbit);try discriminate Value.
 all:split;rewrite x0_fit_one;reflexivity.
Qed.
Theorem enabled_controls {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(V.view_state view) ->
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\is_zero(Store.acc 41544%num(A.lane_store view))=true.
Proof.
 move=>Enabled. have[Commit Guard]:=enable_bits choices phase(V.view_state view)Enabled.
 have Valid:is_zero(Store.acc 9772%num(A.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 9772%num(A.lane_store view)));last reflexivity.
   have ZCommit:is_zero(Store.acc 8603%num(A.lane_store view))=true by rewrite -(MstatusEnabledCheckerOwner.MstatusEnabledCheckerOwner.checker_valid_wire view).
   have ZFit:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit (Fuint 1) _ ZCommit.
   rewrite Commit in ZFit. discriminate ZFit. }
 have[CastType CastValue]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)9016%num _ (V.view_nodes view 9016%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastType,CastValue.
 change(Store.acc 9016%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 8604%num(A.lane_store view)))in CastValue.
 have[_ Value]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)8705%num _ (V.view_nodes view 8705%num _ ltac:(member))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CastType !P.value_ref in Value.
 have Width:size(Store.acc 9016%num(A.lane_store view)) = 1 by rewrite CastValue P.fit_uint_low size_low.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp C.value]in Value. rewrite Width /= subnn zext0 in Value.
 change(Store.acc 8705%num(A.lane_store view)=[::Store.acc 9016%num(A.lane_store view)==[::false]])in Value.
 rewrite Value in Guard.
 have Zero:Store.acc 9016%num(A.lane_store view)=[::false].
 { apply/eqP. by injection Guard. }
 have Wire:=A.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)(ActualReferenceReset.ActualReferenceReset.type_8902 view).
 split;first exact Valid.
 by rewrite -(CSRResetBubbles.CSRResetBubbles.resets_equal view)Wire -CastValue Zero.
Qed.
Theorem relation_predicate choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (before:V.edge_view choices p0 older i0 s0)(middle:V.edge_view choices p1 s0 i1 s1)(current:V.edge_view choices p2 s1 i2 s2):
 R.relation middle current ->
 LoFormalVerification.LoFormalVerification.expr_true choices p2[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(V.view_state current) ->
 Store.acc 8704%num(A.lane_store current)=[::true].
Proof.
 move=>Relation Enabled. have[Valid CurrentClear]:=enabled_controls current Enabled.
 have[BeforeClear MiddleClear]:=CSRResetBubbles.CSRResetBubbles.valid_requires_two_clear_resets choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 before middle current Valid.
 unfold R.relation,R.expected in Relation.
 rewrite(R.reference_next_output current)CurrentClear MiddleClear in Relation.
 have Delay:=MisaOldStateFeedback.MisaOldStateFeedback.adjacent_delay choices p1 p2 s0 i1 s1 i2 s2 middle current.
 have Width:size(Store.acc 41912%num(A.lane_store current)) = 64 by rewrite Delay P.fit_uint_low size_low.
 apply(MisaRegisterObservation.MisaRegisterObservation.aligned_delay_predicate current Width).
 rewrite Delay. symmetry. exact Relation.
Qed.
Theorem epoch_original_predicate choices k older i0 s0 i1 s1 tokens origin dut reference before middle:
 E.epoch choices k older i0 s0 i1 s1 tokens origin dut reference before middle ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)[::](F.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(V.view_state middle) ->
 LoFormalVerification.LoFormalVerification.expr_true choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)[::](F.PropertyPredicate 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_predicate(V.view_state middle).
Proof.
 move=>Epoch Enabled.
 have Relation:=E.epoch_semantics choices k older i0 s0 i1 s1 tokens origin dut reference before middle Epoch.
 have Pred:Store.acc 8704%num(A.lane_store middle)=[::true].
 { destruct Epoch as
   [initial_inputs initial k i0 s0 i1 s1 before middle Initialize EvalBefore EvalMiddle
   |k older i0 s0 i1 s1 i2 s2 tokens origin dut reference before middle current Epoch EvalCurrent Covered].
   - have[Valid _]:=enabled_controls middle Enabled.
     have[_ Bubble]:=CSRResetBubbles.CSRResetBubbles.first_two_bubbles choices initial_inputs initial k i0 s0(LoFormalExpr.LoFormalExpr.Cycle k.+1)i1 s1 before middle Initialize.
     rewrite Bubble in Valid. discriminate Valid.
   - exact(relation_predicate choices _ _ _ _ _ _ _ _ _ _ before middle current Relation Enabled). }
 unfold LoFormalVerification.LoFormalVerification.expr_true. fold X0TypeEnvironment.X0TypeEnvironment.canonical_types. split.
 - exact(T.canonical_type 8704%num predicate_canonical).
 - change(Some(Store.acc 8704%num(A.lane_store middle))=Some[::true]). by rewrite Pred.
Qed.
Print Assumptions enabled_controls.
Print Assumptions epoch_original_predicate.
End MisaEpochOriginalAssertion.
