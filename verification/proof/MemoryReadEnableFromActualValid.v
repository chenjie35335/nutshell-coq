From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require MemoryWidthEnableBindings MemoryWidthEnableObservedReset ActualReferenceReset EffectiveWriteIntent ParameterizedRFTransitionCone.
Module MemoryReadEnableFromActualValid.
Module B:=MemoryWidthEnableBindings.MemoryWidthEnableBindings.
Module Reset:=MemoryWidthEnableObservedReset.MemoryWidthEnableObservedReset.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem enabled {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 8781%num(A.lane_store view)=[::true] ->is_zero(Store.acc 1297%num(A.lane_store view))=true ->
 OX_P.expr_true choices phase[::](OX_F.PropertyEnable 81)lo_module_0_ports lo_module_0_stmts lo_assert_81_enable(V.view_state view).
Proof.
 move=>Read Clear.
 have CastMember:List.In(@Snode VarOrder.T 9134%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num)))(C.pending lo_module_0_stmts).
 { apply Reset.member_pending. cbn[Reset.statements List.In];tauto. }
 have[TC _]:=V.view_nodes view 9134%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))CastMember.
 cbn[LoFirrtl.type_of_fexpr]in TC. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in TC.
 change(TE.vtyp 9134%num(V.view_types view)=Fuint 1)in TC.
 have[bit BitWord]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit view 9134%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))CastMember TC.
 have Alias:=Reset.cast_reset_equal view 1 9134%num Logic.eq_refl Logic.eq_refl.
 have Zero:is_zero(Store.acc 9134%num(A.lane_store view))=true by rewrite Alias.
 have ResetWord:Store.acc 9134%num(A.lane_store view)=[::false].
 { rewrite BitWord in Zero. destruct bit;first discriminate Zero. exact BitWord. }
 have Width:size(Store.acc 9134%num(A.lane_store view))= 1 by rewrite BitWord.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (V.view_nodes view _ _ (B.statement_by_index 1 Logic.eq_refl))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TC !P.value_ref in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp C.value]in Value.
 rewrite Width /= subnn zext0 in Value.
 change(Store.acc 8780%num(A.lane_store view)=[::Store.acc 9134%num(A.lane_store view)==[::false]])in Value.
 have ResetGate:Store.acc 8780%num(A.lane_store view)=[::true]by rewrite Value ResetWord.
 have VT:=B.canonical_wire 8781%num ltac:(cbn[B.wires List.In];tauto).
 have RT:=B.canonical_node 8780%num ltac:(cbn[B.nodes List.In];tauto).
 unfold OX_P.expr_true. fold OX_T.canonical_types. split.
 - unfold lo_assert_81_enable. cbn[LoFirrtl.type_of_fexpr]. rewrite VT RT. reflexivity.
 - rewrite(OX_F.invalid_free_value lo_assert_81_enable choices phase[::](OX_F.PropertyEnable 81)(A.lane_store view)OX_T.canonical_types Logic.eq_refl).
   unfold lo_assert_81_enable. rewrite !value_binary.
   cbv beta iota zeta delta[LoFirrtl.type_of_fexpr]. rewrite VT RT.
   change(Some(LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)
    (LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)
     (LoFirrtl.ebinop_op Band(Fuint 1)(Fuint 1)[::true](Store.acc 8781%num(A.lane_store view)))
      (Store.acc 8780%num(A.lane_store view)))[::true])=Some[::true]).
   by rewrite Read ResetGate.
Qed.
Print Assumptions enabled.
End MemoryReadEnableFromActualValid.
