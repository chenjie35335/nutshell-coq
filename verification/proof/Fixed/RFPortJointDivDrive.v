From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CheckerRows CheckerSnapshot CheckerWiring ForwardNodes
 RFPortJointDivTypes RFPortJointDivCounter RFPortJointDivTerminal.
Module RFJointDivDrive.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ForwardNodes.
Definition muxes:=[::lo_module_0_stmt_19018;lo_module_0_stmt_19022;lo_module_0_stmt_19023;lo_module_0_stmt_19027].
Lemma mux_ok:all (check_node dictionary) muxes.
Proof. vm_compute;reflexivity. Qed.
Lemma reset_route: chain S.table S.base regs 1 79608%num 1297%num [::19156;23531;94048].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Actual.
Context {choices phase previous inputs states}(view:edge_view choices phase previous inputs states).
Local Notation s:=(lane_store view).
Local Notation te:=(view_types view).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Lemma value_unary op e store types:
 LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op e)store types=
 LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e types)(LoCircuit.LoCircuit.value e store types).
Proof.
 unfold LoCircuit.LoCircuit.value. cbn[LoFirrtl.eval_fexpr].
 destruct(LoExpressionFacts.expression_without_memory_preserves_register_store e Store.empty store types)as[word E].
 rewrite E. reflexivity.
Qed.
Lemma next_from_raw reset:
 Store.acc 79608%num(lane_store view)=[::reset] ->
 Store.acc 79712%num(LoCircuit.LoCircuit.next_registers(view_state view))=
 if reset then zeros 6 else low 6(Store.acc 79711%num(lane_store view)).
Proof.
 move=>Reset.
 have RawType:=RFJointDivTypes.typed snap 79711%num (Fuint 7) ltac:(unfold RFJointDivTypes.targets;cbn[List.In];tauto).
 rewrite(RFJointDivCounter.next_value view).
 unfold RFJointDivCounter.body.
 rewrite value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn[LoFirrtl.type_of_fexpr].
 rewrite RawType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Reset.
 destruct reset;first reflexivity.
 rewrite is_zero_singleton negbK /= zext0. cbn[LoFirrtl.eunop_op].
 change(LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 79711%num(lane_store view)))=low 6(Store.acc 79711%num(lane_store view))).
 rewrite -(@low_as_extract 6 _ Logic.eq_refl) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 6)). reflexivity.
Qed.
Lemma mux_value sink guard lhs rhs left_width right_width flag:
 TE.vtyp lhs(view_types view)=Fuint left_width ->
 TE.vtyp rhs(view_types view)=Fuint right_width ->
 Store.acc guard(lane_store view)=[::flag] ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))muxes ->
 TE.vtyp sink(view_types view)=Fuint(maxn left_width right_width) /\
 Store.acc sink(lane_store view)=LoCircuit.LoCircuit.fit(Fuint(maxn left_width right_width))
 (if flag then zext(Nat.max left_width right_width-left_width)(Store.acc lhs(lane_store view))
 else zext(Nat.max left_width right_width-right_width)(Store.acc rhs(lane_store view))).
Proof.
 move=>LT RT Guard Member.
 have[Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (S.nodes snap _ _ (find_member _ (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mux_ok Member))) Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite LT RT in Typ,Value. rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 destruct flag;exact(conj Typ Value).
Qed.
Lemma low6_widen word:
 low 6(LoCircuit.LoCircuit.fit(Fuint 7)(zext 1(LoCircuit.LoCircuit.fit(Fuint 6)word)))=low 6 word.
Proof.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Bound:6<=7 by reflexivity.
 rewrite(low_low _ Bound).
 have Width:size(low 6 word)=6 by apply size_low.
 rewrite -{1}Width low_zext. reflexivity.
Qed.
Theorem update (log shift compute:bool):
 Store.acc 79608%num s=[::false] ->
 Store.acc 79738%num s=[::false] ->
 Store.acc 79742%num s=[::log] ->
 Store.acc 79747%num s=[::shift] ->
 Store.acc 79753%num s=[::compute] ->
 Store.acc 79712%num (C.next_registers (view_state view))=
 low 6 (if log then Store.acc 79745%num s else
 if shift then Store.acc 79712%num s else
 if compute then Store.acc 79754%num s else Store.acc 79712%num s).
Proof.
 move=> R0 New G1 G2 G3.
 have Held:=wire snap _ _ RFJointDivTerminal.t79712.
 have Inc:=RFJointDivTypes.typed snap 79754%num (Fuint 6) ltac:(unfold RFJointDivTypes.targets;cbn[List.In];tauto).
 have Skip:=RFJointDivTypes.typed snap 79745%num (Fuint 7) ltac:(unfold RFJointDivTypes.targets;cbn[List.In];tauto).
 have[T1 V1]:=mux_value 79746%num 79753%num 79754%num 79712%num 6 6 compute Inc Held G3 ltac:(left;reflexivity).
 have[T2 V2]:=mux_value 79744%num 79747%num 79712%num 79746%num 6 6 shift Held T1 G2 ltac:(right;left;reflexivity).
 have[T3 V3]:=mux_value 79739%num 79742%num 79745%num 79744%num 7 6 log Skip T2 G1 ltac:(do 2 right;left;reflexivity).
 have[T4 V4]:=mux_value 79711%num 79738%num 79712%num 79739%num 6 7 false Held T3 New ltac:(do 3 right;left;reflexivity).
 rewrite (next_from_raw false R0) V4 V3 V2 V1.
 cbn [maxn Nat.max subn subn_rec Nat.sub].
 rewrite !zext0 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have B67:6<=7 by reflexivity. destruct log;first by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ B67).
 rewrite low6_widen. destruct shift;first reflexivity.
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 6)).
Qed.
End Actual.
Print Assumptions update.
End RFJointDivDrive.
