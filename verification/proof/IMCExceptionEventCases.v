From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoRootInstances LoExpressionFacts FastLoSegments NutCoreSegmentCertificates.
From NutProof Require IMEventCanonicalORType DUTEventValidBindings ParameterizedRFTransitionCone MscratchWriteOwnerZero ActualReferenceReset ActualReferenceResetBindings.
From NutProof Require IMCExceptionEventComparison.
Module IMCExceptionEventCases.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionEventComparison.IMCExceptionEventComparison.
Inductive row:=Instruction6|PC7|Cause8|Valid10.
Definition number k:=match k with Instruction6=>6|PC7=>7|Cause8=>8|Valid10=>10 end.
Definition guard k:VarOrder.T:=match k with Instruction6=>8628%num|PC7=>8631%num|Cause8=>8633%num|Valid10=>8637%num end.
Definition cast_reset k:VarOrder.T:=match k with Instruction6=>8905%num|PC7=>8908%num|Cause8=>8911%num|Valid10=>8917%num end.
Definition enable k:=match k with Instruction6=>lo_assert_6_enable|PC7=>lo_assert_7_enable|Cause8=>lo_assert_8_enable|Valid10=>lo_assert_10_enable end.
Lemma enable_shape k:enable k=@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 8629%num))(@Eref VarOrder.T(guard k)))(@Econst VarOrder.T(Fuint 1)[::true]).
Proof. destruct k;reflexivity. Qed.
Definition canonical_field id:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types id lo_module_0_stmts None==Some(Fuint 1).
Lemma canonical_guard k:canonical_field(guard k)=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Definition positions := [::55654;55656;55657;55664;55665;55668;55669;55672;55673].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55654;lo_module_0_stmt_55656;lo_module_0_stmt_55657;lo_module_0_stmt_55664;lo_module_0_stmt_55665;lo_module_0_stmt_55668;lo_module_0_stmt_55669;lo_module_0_stmt_55672;lo_module_0_stmt_55673].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter Member).
Qed.

Lemma canonical_type id:canonical_field id=true ->TE.vtyp id X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof.
 move/eqP=>Abstract. unfold X0TypeEnvironment.X0TypeEnvironment.canonical_types.
 have Positive:=X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty. destruct(size lo_module_0_stmts)as[|n]eqn:Count;first discriminate.
 rewrite X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound id lo_module_0_stmts None(LoVerification.LoVerification.complete_types n lo_module_0_stmts(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts))I.
 rewrite Abstract in Fact. exact Fact.
Qed.
Local Opaque lo_module_0_stmts lo_module_0_ports LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp LoVerification.LoVerification.complete_types.
Lemma enable_value_zero k te store:
 TE.vtyp 8629%num te=Fuint 1 ->TE.vtyp(guard k)te=Fuint 1 ->
 (Store.acc 8629%num store=[::false] \/Store.acc(guard k)store=[::false]) ->
 is_zero(LoCircuit.LoCircuit.value(enable k)store te)=true.
Proof.
 move=>ORType GuardType Zero.
 rewrite enable_shape !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite ORType GuardType.
 cbn[LoFirrtl.ebinop_op Nat.max Nat.sub]. rewrite ?maxnn ?subnn ?zext0.
 apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_left.
 destruct Zero as[OR|Guard].
 - apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_left. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. by rewrite OR.
 - apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. by rewrite Guard.
Qed.
Theorem disabled choices phase state k:
 (Store.acc 8629%num(LoCircuit.LoCircuit.current_values state)=[::false] \/Store.acc(guard k)(LoCircuit.LoCircuit.current_values state)=[::false]) ->
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)state ->False.
Proof.
 move=>Zero[_ Value].
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(enable k)(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types=Some[::true])in Value.
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value(enable k)choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))(LoCircuit.LoCircuit.current_values state)X0TypeEnvironment.X0TypeEnvironment.canonical_types ltac:(destruct k;reflexivity))in Value.
 have Z:=enable_value_zero k X0TypeEnvironment.X0TypeEnvironment.canonical_types(LoCircuit.LoCircuit.current_values state)IMEventCanonicalORType.IMEventCanonicalORType.canonical_or
 (canonical_type _(canonical_guard k))Zero.
 have Word:=Some_inj Value. rewrite Word in Z. discriminate Z.
Qed.
Theorem enabled_reference_reset_clear{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k:
 LoFormalVerification.LoFormalVerification.expr_true choices phase[::](LoFormalExpr.LoFormalExpr.PropertyEnable(number k))lo_module_0_ports lo_module_0_stmts(enable k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view) ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Enabled.
 have TSource:=ActualReferenceReset.ActualReferenceReset.type_8604 view.
 have TReset:=ActualReferenceReset.ActualReferenceReset.type_8902 view.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)TReset.
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(cast_reset k)(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))ltac:(apply pending;destruct k;cbn[cast_reset statements List.In];tauto).
 have[CastType CastValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite TSource in CastType,CastValue.
 change(TE.vtyp(cast_reset k)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in CastType.
 change(Store.acc(cast_reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Same:Store.acc(cast_reset k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view)by rewrite CastValue Alias.
 have Width:size(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 destruct(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))as[|bit[|other rest]]eqn:Word;cbn[size]in Width;try discriminate.
 destruct bit;last reflexivity.
 have Compare:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(guard k)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(cast_reset k))(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(apply pending;destruct k;cbn[guard cast_reset statements List.In];tauto).
 have[_ CompareValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Compare Logic.eq_refl.
 rewrite value_binary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in CompareValue. cbn[LoFirrtl.type_of_fexpr]in CompareValue. rewrite CastType Same ?Word in CompareValue.
 have GuardZero:Store.acc(guard k)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]by exact CompareValue.
 exfalso. exact(disabled choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)k(or_intror GuardZero)Enabled).
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (obs:edge_view choices phase previous inputs states).
Local Notation s := (lane_store obs).

Lemma no_or :
 Store.acc 8462%num s=[::false] -> Store.acc 8918%num s=[::false] ->
 Store.acc 8629%num s=[::false].
Proof.
 move=>D R.
 have TD:=DUTEventValidBindings.DUTEventValidBindings.field_type obs 8462%num (Fuint 1)
    ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto).
 have TR:=DUTEventValidBindings.DUTEventValidBindings.field_type obs 8918%num (Fuint 1)
    ltac:(cbn[DUTEventValidBindings.DUTEventValidBindings.fields List.In];tauto).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 8629%num _
   (view_nodes obs 8629%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T 8462%num) (@Eref VarOrder.T 8918%num))
   ltac:(apply pending;cbn[statements List.In];tauto)) Logic.eq_refl.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr] in Value. rewrite TD TR D R in Value. exact Value.
Qed.

Definition mapped k := match k with
 | Instruction6=>Instruction | PC7=>ProgramCounter | Cause8=>Cause | Valid10=>Valid end.

(* When both event flags are clear, stale payloads may differ. A
   one-sided event cannot use this branch. During reset the four
   existing checker enables independently suppress their comparisons. *)
Theorem cases k :
 (is_zero (Store.acc 8902%num s)=true ->
   (Store.acc 8462%num s=[::false] /\ Store.acc 8918%num s=[::false]) \/
   (Store.acc 8454%num s=Store.acc 8906%num s /\
    Store.acc 8456%num s=Store.acc 8909%num s /\
    Store.acc 8458%num s=Store.acc 8912%num s /\
    Store.acc 8462%num s=Store.acc 8918%num s)) ->
 original (mapped k) choices phase states.
Proof.
 move=>Branches. apply (original_from_enabled obs (mapped k)). move=>Gate.
 have Enabled:LoFormalVerification.LoFormalVerification.expr_true choices phase [::]
    (LoFormalExpr.LoFormalExpr.PropertyEnable (number k)) lo_module_0_ports lo_module_0_stmts
    (enable k) (view_state obs) by destruct k;exact Gate.
 have Clear:=enabled_reference_reset_clear obs k Enabled.
 have [[D R]|[Word [PC [Code Validity]]]]:=Branches Clear.
 - exfalso. exact(disabled choices phase (view_state obs) k (or_introl (no_or D R)) Enabled).
 - destruct k;[exact Word|exact PC|exact Code|exact Validity].
Qed.
End Actual.
Print Assumptions no_or.
Print Assumptions cases.
End IMCExceptionEventCases.
