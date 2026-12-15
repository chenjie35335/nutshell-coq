From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchRequestHandshakeControl MscratchWriteOwnerZero ReferenceImmediateMuxSemantics ParameterizedRFTransitionCone.
Module FetchDirectModeComplement.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids TE.vtyp.
Theorem actual_complement{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 5847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Direct.
 have[T5867 _]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,114)5867%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5868%num)(@Econst VarOrder.T(Fuint 4)[::false;false;false;true]))(erefl _)(erefl true).
 have[T5866 _]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,115)5866%num(@Eprim_binop VarOrder.T(Bcomp Blt)(@Eref VarOrder.T 168%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 5867%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5867.
 change(TE.vtyp 5866%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5866.
 have[T5845 Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5845%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(459,116)5845%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5867%num)(@Eref VarOrder.T 5866%num))(erefl _)(erefl true)) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5845,Value.
 rewrite T5867 T5866 in T5845. rewrite T5867 T5866 in Value.
 have Width:size(Store.acc 5845%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Value NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5851%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,8)5851%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5845%num)(@Econst VarOrder.T(Fuint 1)[::false]))(erefl _)(erefl true)) Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare.
 cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite T5845 in Compare.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Compare.
 rewrite Width /= ?maxnn ?subnn ?zext0 in Compare.
 change(Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::Store.acc 5845%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false]])in Compare.
 rewrite Direct in Compare.
 have Eq:(Store.acc 5845%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==[::false])=true by injection Compare.
 have Zero5845:Store.acc 5845%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by move/eqP:Eq.
 have T5842:TE.vtyp 5842%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by apply NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.frontier_type;cbn[NutProof.FetchRequestHandshakeControl.FetchRequestHandshakeControl.frontier_fields List.In];tauto.
 have[_ Mask]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5847%num _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(460,19)5847%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5842%num)(@Eref VarOrder.T 5845%num))(erefl _)(erefl true)) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Mask. rewrite T5842 T5845 in Mask.
 have MaskWidth:size(Store.acc 5847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Mask NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Clear:is_zero(Store.acc 5847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Mask. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit. rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
   cbn[LoFirrtl.type_of_fexpr]. rewrite T5842 T5845.
   cbn[LoFirrtl.ebinop_op]. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_and_right. apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext. by rewrite Zero5845. }
 by rewrite(is_zero_zeros Clear)MaskWidth.
Qed.
Print Assumptions actual_complement.
End FetchDirectModeComplement.
