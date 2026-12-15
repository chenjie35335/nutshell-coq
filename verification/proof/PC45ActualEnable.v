From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require PC45EnableBindings ActualReferenceReset ActualReferenceResetBindings EffectiveWriteIntent ParameterizedRFTransitionCone NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ActualFlatEdgeView ActualRegisterLane.
Module PC45ActualEnable.




Definition fields:seq(VarOrder.T*fgtyp):=[::(9772%num,Fuint 1);(8900%num,Fuint 1);(8603%num,Fuint 1)].
Definition checked_types:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with Some table=>all(fun field=>TE.find field.1 table==Some field.2)fields|None=>false end.
Lemma types_certificate:checked_types=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=types_certificate. unfold checked_types in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac member:=apply PC45EnableBindings.PC45EnableBindings.pending;cbn[PC45EnableBindings.PC45EnableBindings.statements List.In];tauto.
Ltac typ:=apply field_type;cbn[fields List.In];tauto.
Theorem valid_word:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 8603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Valid.
 have E0:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 9772%num 8900%num 1 ltac:(member)ltac:(typ).
 have E1:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8900%num 8603%num 1 ltac:(member)ltac:(typ).
 have E2:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8603%num 8388%num 1 ltac:(member)ltac:(typ).
 have Same:Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite E0 E1 E2 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 have Width:size(Store.acc 8603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite E2 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b Bit]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 rewrite Same Bit in Valid. destruct b;[exact Bit|discriminate Valid].
Qed.
Lemma cast_reset:
 TE.vtyp 9019%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc 9019%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9019%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))ltac:(member).
 have[CastType CastValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastType,CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastType,CastValue.
 change(Store.acc 9019%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Wire:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8902%num 8604%num 1
 ltac:(apply ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_pending;cbn[ActualReferenceResetBindings.ActualReferenceResetBindings.control_equation_statements List.In];tauto)
 (ActualReferenceReset.ActualReferenceReset.type_8902 view).
 split;first exact CastType.
 by rewrite CastValue -Wire(ActualReferenceReset.ActualReferenceReset.reference_reset_equal view).
Qed.
Theorem reset_test:
 Store.acc 8707%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have[CastType CastEqual]:=cast_reset.
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8707%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 9019%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite CastType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 have CastNode:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9019%num(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num))ltac:(member).
 have[_ CastValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ CastNode Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in CastValue. rewrite(ActualReferenceReset.ActualReferenceReset.type_8604 view)in CastValue.
 change(Store.acc 9019%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8604%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in CastValue.
 have Width:size(Store.acc 9019%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite CastValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp firrtl.LoCircuit.LoCircuit.value]in Value. rewrite Width /= subnn zext0 in Value.
 change(Store.acc 8707%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 9019%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false]])in Value.
 have[b Bit]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 rewrite Value -CastEqual Bit. by destruct b.
Qed.
Theorem actual_enable:
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 1297%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 8603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\Store.acc 8707%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof. move=>Valid Reset. split;first exact(valid_word Valid). by rewrite reset_test Reset. Qed.
End Actual.
Print Assumptions actual_enable.
End PC45ActualEnable.
