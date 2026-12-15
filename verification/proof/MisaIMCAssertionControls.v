From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MisaOriginalEnable MisaOriginalEnableBindings MstatusEnabledCheckerOwner MisaOldStateFeedback MisaRegisterObservation CSRResetBubbles ActualReferenceReset ActualReferenceResetBindings ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module MisaIMCAssertionControls.
Definition canonical_field id:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types id lo_module_0_stmts None==Some(Fuint 1).
Lemma guard_canonical:canonical_field 8705%num=true.
Proof. vm_compute;reflexivity. Qed.
Lemma predicate_canonical:canonical_field 8704%num=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma canonical_type id:canonical_field id=true ->TE.vtyp id X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof.
 move/eqP=>Abstract. unfold X0TypeEnvironment.X0TypeEnvironment.canonical_types.
 have Positive:=X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty. destruct(size lo_module_0_stmts)as[|n]eqn:Count;first discriminate.
 rewrite X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound id lo_module_0_stmts None(LoVerification.LoVerification.complete_types n lo_module_0_stmts(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts))I.
 rewrite Abstract in Fact. exact Fact.
Qed.
Ltac member:=apply MisaOriginalEnableBindings.MisaOriginalEnableBindings.pending;unfold MisaOriginalEnableBindings.MisaOriginalEnableBindings.statements;cbn[List.In];tauto.
Lemma enable_bits choices phase state:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable state ->
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8603%num(LoCircuit.LoCircuit.current_values state))=[::true] /\
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8705%num(LoCircuit.LoCircuit.current_values state))=[::true].
Proof.
 move=>[_ Value].
 have GT:=canonical_type 8705%num guard_canonical.
 have CT:=X0TypeEnvironment.X0TypeEnvironment.x0_canonical_commit_type.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)lo_assert_44_enable(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 remember X0TypeEnvironment.X0TypeEnvironment.canonical_types as table eqn:Table.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value lo_assert_44_enable choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)(LoCircuit.LoCircuit.current_values state)table Logic.eq_refl)in Value.
 unfold lo_assert_44_enable in Value. rewrite !value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CT GT in Value.
 change(Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8603%num(LoCircuit.LoCircuit.current_values state)))(Store.acc 8705%num(LoCircuit.LoCircuit.current_values state)))[::true])=Some[::true])in Value.
 remember(Store.acc 8603%num(LoCircuit.LoCircuit.current_values state))as commit.
 remember(Store.acc 8705%num(LoCircuit.LoCircuit.current_values state))as guard.
 cbn[LoFirrtl.ebinop_op]in Value.
 destruct commit as[|bit tail];destruct guard as[|guardbit guardtail];try discriminate Value.
 all:try(destruct bit);try(destruct guardbit);try discriminate Value.
 all:split;rewrite x0_fit_one;reflexivity.
Qed.
Theorem enabled_controls {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable 44)lo_module_0_ports lo_module_0_stmts lo_assert_44_enable(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled. have[Commit Guard]:=enable_bits choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)Enabled.
 have Valid:is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have ZCommit:is_zero(Store.acc 8603%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -(MstatusEnabledCheckerOwner.MstatusEnabledCheckerOwner.checker_valid_wire view).
   have ZFit:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit (Fuint 1) _ ZCommit.
   rewrite Commit in ZFit. discriminate ZFit. }
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)9016%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9016%num _ ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastType,CastValue.
 change(Store.acc 9016%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)8705%num _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8705%num _ ltac:(member))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CastType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have Width:size(Store.acc 9016%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1 by rewrite CastValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp LoCircuit.LoCircuit.value]in Value. rewrite Width /= subnn zext0 in Value.
 change(Store.acc 8705%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 9016%num(ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false]])in Value.
 rewrite Value in Guard.
 have Zero:Store.acc 9016%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { apply/eqP. by injection Guard. }
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)(ActualReferenceReset.ActualReferenceReset.type_8902 view).
 split;first exact Valid.
 by rewrite -(CSRResetBubbles.CSRResetBubbles.resets_equal view)Wire -CastValue Zero.
Qed.
End MisaIMCAssertionControls.
