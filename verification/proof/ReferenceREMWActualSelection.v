From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceREMWCoreArithmetic ReferenceREMWOperands ReferenceREMWActualTypes Word32SignExtensionDirectCone.
Module ReferenceREMWActualSelection.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Definition core left right guard:=if low 32 right==zeros 32 then low 32 left
 else if is_zero guard then NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.calculate left right else zeros 32.
Definition calculate left right guard:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(core left right guard).
Theorem actual_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 22541%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E8:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 8 lo_module_0_stmt_43804 Logic.eq_refl Logic.eq_refl.
 have E16:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 16 lo_module_0_stmt_43812 Logic.eq_refl Logic.eq_refl.
 have E17:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 17 lo_module_0_stmt_43813 Logic.eq_refl Logic.eq_refl.
 have E18:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 18 lo_module_0_stmt_43814 Logic.eq_refl Logic.eq_refl.
 have E19:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 19 lo_module_0_stmt_43815 Logic.eq_refl Logic.eq_refl.
 have E20:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 20 lo_module_0_stmt_43816 Logic.eq_refl Logic.eq_refl.
 have E21:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 21 lo_module_0_stmt_43817 Logic.eq_refl Logic.eq_refl.
 have E22:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 22 lo_module_0_stmt_43818 Logic.eq_refl Logic.eq_refl.
 have[Left Right]:=ReferenceREMWOperands.ReferenceREMWOperands.actual_inputs view.
 have AType:=NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.type32 view 22548%num ltac:(cbn[NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.targets32 List.In];tauto).
 have BType:=NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.type32 view 22555%num ltac:(cbn[NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.targets32 List.In];tauto).
 have CoreType:=NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.type32 view 22550%num ltac:(cbn[NutProof.ReferenceREMWActualTypes.ReferenceREMWActualTypes.targets32 List.In];tauto).
 have[T8 V8]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E8 Logic.eq_refl.
 have[T16 V16]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E16 Logic.eq_refl.
 have[T17 V17]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E17 Logic.eq_refl.
 rewrite value_binary in V8. cbn[LoFirrtl.type_of_fexpr]in V8. rewrite BType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V8.
 change(Store.acc 22549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 22555%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(zeros 32)))in V8.
 cbn[LoFirrtl.binop_bcmp]in V8. rewrite Right !size_low !size_zeros ?maxnn ?subnn ?zext0 in V8.
 change(Store.acc 22549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 32])in V8.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit]by move=>[];reflexivity.
 rewrite FitBit in V8.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V16. cbn[LoFirrtl.type_of_fexpr]in T16,V16. rewrite CoreType in T16,V16.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V16.
 change(Store.acc 22547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 22551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else Store.acc 22550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V16.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V17. cbn[LoFirrtl.type_of_fexpr]in T17,V17. rewrite AType T16 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in T17,V17.
 change(Store.acc 22543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(if ~~is_zero(Store.acc 22549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 22547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V17.
 have CoreWidth:size(Store.acc 22543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=32 by rewrite V17 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ExtendedType ExtendedValue]:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.value choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)22543%num 22546%num 22545%num 22544%num 22542%num T17 CoreWidth E18 E19 E20 E21.
 have[_ Final]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E22 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Final. rewrite ExtendedType in Final.
 change(Store.acc 22541%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22542%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Final.
 rewrite Final ExtendedValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.low64 V17 V8 V16 Left(NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.actual_value view)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /calculate /core.
 case:(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 32);cbn[is_zero];
 case:(is_zero(Store.acc 22551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));rewrite ?low_zeros /NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.calculate ?(low_low _ (leqnn 32));reflexivity.
Qed.
Print Assumptions actual_value.
End ReferenceREMWActualSelection.
