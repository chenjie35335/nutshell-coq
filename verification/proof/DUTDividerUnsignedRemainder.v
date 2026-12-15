From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTDividerOutputFacts.
Module DUTDividerUnsignedRemainder.






Ltac member:=apply NutProof.DUTDividerOutputBindings.DUTDividerOutputBindings.pending;cbn[NutProof.DUTDividerOutputBindings.DUTDividerOutputBindings.statements List.In];tauto.
Ltac wide:=apply NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64;cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_remainder {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44505%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 extract 127 64(Store.acc 44437%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Sign.
 have QNeg:=NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64 view 44519%num ltac:(cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto).
 have QLow:=NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64 view 44518%num ltac:(cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto).
 have RNeg:=NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64 view 44516%num ltac:(cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto).
 have RLow:=NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64 view 44515%num ltac:(cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ QValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44513%num(@Emux VarOrder.T(@Eref VarOrder.T 44503%num)(@Eref VarOrder.T 44519%num)(@Eref VarOrder.T 44518%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in QValue. rewrite QNeg QLow in QValue.
 have QWidth:size(Store.acc 44513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite QValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ RValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44514%num(@Emux VarOrder.T(@Eref VarOrder.T 44505%num)(@Eref VarOrder.T 44516%num)(@Eref VarOrder.T 44515%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in RValue. cbn[LoFirrtl.type_of_fexpr]in RValue.
 rewrite RNeg RLow !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Sign in RValue.
 change(Store.acc 44514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in RValue.
 rewrite zext0 in RValue.
 have RWidth:size(Store.acc 44514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite RValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have QT:=NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64 view 44513%num ltac:(cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto).
 have RT:=NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.node_type64 view 44514%num ltac:(cbn[NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44510%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44514%num)(@Eref VarOrder.T 44513%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite QT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc 44510%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 44513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Cat.
 have Port:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44437%num 44510%num 128 ltac:(member)(NutProof.DUTDividerOutputFacts.DUTDividerOutputFacts.port_type view).
 have CatWidth:size(Store.acc 44513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 128 by rewrite size_cat QWidth RWidth.
 have Keep:low 128(Store.acc 44513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 44513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)++Store.acc 44514%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite -{1}CatWidth low_size. }
 change(high 64(low 128(Store.acc 44437%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite Port Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 128))Keep(@high_size_cat 64 _ _ RWidth)RValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size(Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64 by rewrite(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.remainder_slice view)size_extract.
 by rewrite -{1}Width low_size.
Qed.
Print Assumptions raw_remainder.
End DUTDividerUnsignedRemainder.
