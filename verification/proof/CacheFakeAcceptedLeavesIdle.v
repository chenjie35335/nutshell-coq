From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMFetchAcceptedIdleSeed CacheFakeProtocolFields ReferenceImmediateMuxSemantics DUTFrontendPipelineBits MscratchWriteOwnerZero.
Module CacheFakeAcceptedLeavesIdle.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module B:=CacheFakeProtocolBindings.CacheFakeProtocolBindings.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module Fields:=CacheFakeProtocolFields.CacheFakeProtocolFields.
Module E:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Lemma single_set word:size word= 1 ->is_zero word=false ->word=[::true].
Proof. move=>Width Hot. have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit word Width. rewrite Word in Hot. destruct b;[exact Word|discriminate Hot]. Qed.
Lemma single_clear word:size word= 1 ->is_zero word=true ->word=[::false].
Proof. move=>Width Zero. have[b Word]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.width_one_bit word Width. rewrite Word in Zero. destruct b;[discriminate Zero|exact Word]. Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem local_capture_leaves_idle:
 Store.acc 5591%num(A.lane_store view)=zeros 3 ->
 is_zero(Store.acc 5630%num(A.lane_store view))=false ->
 is_zero(extract 0 0(Store.acc 140%num(A.lane_store view)))=true ->
 is_zero(Store.acc 157%num(A.lane_store view))=true ->
 Store.acc 5591%num(C.next_registers(V.view_state view))=from_nat 3 1 \/
 Store.acc 5591%num(C.next_registers(V.view_state view))=from_nat 3 3.
Proof.
 move=>State Capture Flush Reset.
 have StateType:=Fields.field_type view 5591%num(Fuint 3)ltac:(cbn[Fields.typed_fields List.In];tauto).
 have[RawT5668 E5668]:=P.node_legacy choices phase[::]_ _ 5668%num _ (M.equation view(461,113)5668%num((@Emux VarOrder.T (@Eref VarOrder.T (5670%num)) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Econst VarOrder.T (Fuint 3) [:: true; false; false])))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5668:TE.vtyp 5668%num(V.view_types view)=Fuint 3.
 { rewrite RawT5668. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5668. cbn[LoFirrtl.type_of_fexpr]in E5668. rewrite ?StateType ?T5668 ?zext0 in E5668.
 have[RawT5643 E5643]:=P.node_legacy choices phase[::]_ _ 5643%num _ (M.equation view(461,114)5643%num((@Emux VarOrder.T (@Eref VarOrder.T (5669%num)) (@Eref VarOrder.T (5668%num)) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5643:TE.vtyp 5643%num(V.view_types view)=Fuint 3.
 { rewrite RawT5643. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5643. cbn[LoFirrtl.type_of_fexpr]in E5643. rewrite ?StateType ?T5668 ?T5643 ?zext0 in E5643.
 have[RawT5647 E5647]:=P.node_legacy choices phase[::]_ _ 5647%num _ (M.equation view(461,117)5647%num((@Emux VarOrder.T (@Eref VarOrder.T (5667%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5647:TE.vtyp 5647%num(V.view_types view)=Fuint 3.
 { rewrite RawT5647. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5647. cbn[LoFirrtl.type_of_fexpr]in E5647. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?zext0 in E5647.
 have[RawT5650 E5650]:=P.node_legacy choices phase[::]_ _ 5650%num _ (M.equation view(461,120)5650%num((@Emux VarOrder.T (@Eref VarOrder.T (5666%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5650:TE.vtyp 5650%num(V.view_types view)=Fuint 3.
 { rewrite RawT5650. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5650. cbn[LoFirrtl.type_of_fexpr]in E5650. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?zext0 in E5650.
 have[RawT5653 E5653]:=P.node_legacy choices phase[::]_ _ 5653%num _ (M.equation view(461,123)5653%num((@Emux VarOrder.T (@Eref VarOrder.T (5665%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5653:TE.vtyp 5653%num(V.view_types view)=Fuint 3.
 { rewrite RawT5653. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5653. cbn[LoFirrtl.type_of_fexpr]in E5653. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?zext0 in E5653.
 have[RawT5656 E5656]:=P.node_legacy choices phase[::]_ _ 5656%num _ (M.equation view(461,127)5656%num((@Emux VarOrder.T (@Eref VarOrder.T (5663%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5656:TE.vtyp 5656%num(V.view_types view)=Fuint 3.
 { rewrite RawT5656. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5656. cbn[LoFirrtl.type_of_fexpr]in E5656. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?zext0 in E5656.
 have[RawT5658 E5658]:=P.node_legacy choices phase[::]_ _ 5658%num _ (M.equation view(462,4)5658%num((@Emux VarOrder.T (@Eref VarOrder.T (5660%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5658:TE.vtyp 5658%num(V.view_types view)=Fuint 3.
 { rewrite RawT5658. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5658. cbn[LoFirrtl.type_of_fexpr]in E5658. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?zext0 in E5658.
 have[RawT5655 E5655]:=P.node_legacy choices phase[::]_ _ 5655%num _ (M.equation view(462,5)5655%num((@Emux VarOrder.T (@Eref VarOrder.T (5659%num)) (@Eref VarOrder.T (5658%num)) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5655:TE.vtyp 5655%num(V.view_types view)=Fuint 3.
 { rewrite RawT5655. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5655. cbn[LoFirrtl.type_of_fexpr]in E5655. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?zext0 in E5655.
 have[RawT5652 E5652]:=P.node_legacy choices phase[::]_ _ 5652%num _ (M.equation view(462,6)5652%num((@Emux VarOrder.T (@Eref VarOrder.T (5657%num)) (@Eref VarOrder.T (5656%num)) (@Eref VarOrder.T (5655%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5652:TE.vtyp 5652%num(V.view_types view)=Fuint 3.
 { rewrite RawT5652. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5652. cbn[LoFirrtl.type_of_fexpr]in E5652. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?zext0 in E5652.
 have[RawT5649 E5649]:=P.node_legacy choices phase[::]_ _ 5649%num _ (M.equation view(462,7)5649%num((@Emux VarOrder.T (@Eref VarOrder.T (5654%num)) (@Eref VarOrder.T (5653%num)) (@Eref VarOrder.T (5652%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5649:TE.vtyp 5649%num(V.view_types view)=Fuint 3.
 { rewrite RawT5649. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5649. cbn[LoFirrtl.type_of_fexpr]in E5649. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?zext0 in E5649.
 have[RawT5646 E5646]:=P.node_legacy choices phase[::]_ _ 5646%num _ (M.equation view(462,8)5646%num((@Emux VarOrder.T (@Eref VarOrder.T (5651%num)) (@Eref VarOrder.T (5650%num)) (@Eref VarOrder.T (5649%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5646:TE.vtyp 5646%num(V.view_types view)=Fuint 3.
 { rewrite RawT5646. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5646. cbn[LoFirrtl.type_of_fexpr]in E5646. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?zext0 in E5646.
 have[RawT5642 E5642]:=P.node_legacy choices phase[::]_ _ 5642%num _ (M.equation view(462,9)5642%num((@Emux VarOrder.T (@Eref VarOrder.T (5648%num)) (@Eref VarOrder.T (5647%num)) (@Eref VarOrder.T (5646%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5642:TE.vtyp 5642%num(V.view_types view)=Fuint 3.
 { rewrite RawT5642. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5642. cbn[LoFirrtl.type_of_fexpr]in E5642. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?zext0 in E5642.
 have[RawT5590 E5590]:=P.node_legacy choices phase[::]_ _ 5590%num _ (M.equation view(462,11)5590%num((@Emux VarOrder.T (@Eref VarOrder.T (5644%num)) (@Eref VarOrder.T (5643%num)) (@Eref VarOrder.T (5642%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have T5590:TE.vtyp 5590%num(V.view_types view)=Fuint 3.
 { rewrite RawT5590. cbn[LoFirrtl.type_of_fexpr]. by rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642. }
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5590. cbn[LoFirrtl.type_of_fexpr]in E5590. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5590.
 have[RawT5597 E5597]:=P.node_legacy choices phase[::]_ _ 5597%num _ (M.equation view(462,27)5597%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5591%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; false])))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5597. cbn[LoFirrtl.type_of_fexpr]in E5597. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5597.
 have[RawT5644 E5644]:=P.node_legacy choices phase[::]_ _ 5644%num _ (M.equation view(461,108)5644%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5644. cbn[LoFirrtl.type_of_fexpr]in E5644. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5644.
 have[RawT5648 E5648]:=P.node_legacy choices phase[::]_ _ 5648%num _ (M.equation view(461,115)5648%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; false]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5648. cbn[LoFirrtl.type_of_fexpr]in E5648. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5648.
 have[RawT5651 E5651]:=P.node_legacy choices phase[::]_ _ 5651%num _ (M.equation view(461,118)5651%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; false]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5651. cbn[LoFirrtl.type_of_fexpr]in E5651. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5651.
 have[RawT5654 E5654]:=P.node_legacy choices phase[::]_ _ 5654%num _ (M.equation view(461,121)5654%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; false]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5654. cbn[LoFirrtl.type_of_fexpr]in E5654. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5654.
 have[RawT5657 E5657]:=P.node_legacy choices phase[::]_ _ 5657%num _ (M.equation view(461,124)5657%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5657. cbn[LoFirrtl.type_of_fexpr]in E5657. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5657.
 have[RawT5659 E5659]:=P.node_legacy choices phase[::]_ _ 5659%num _ (M.equation view(462,0)5659%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (5591%num))))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5659. cbn[LoFirrtl.type_of_fexpr]in E5659. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5659.
 have[RawT5636 E5636]:=P.node_legacy choices phase[::]_ _ 5636%num _ (M.equation view(462,28)5636%num((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5591%num)) (@Econst VarOrder.T (Fuint 3) [:: true; false; true])))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite ?value_binary ?P.value_mux !P.value_ref ?P.value_literal in E5636. cbn[LoFirrtl.type_of_fexpr]in E5636. rewrite ?StateType ?T5668 ?T5643 ?T5647 ?T5650 ?T5653 ?T5656 ?T5658 ?T5655 ?T5652 ?T5649 ?T5646 ?T5642 ?T5590 ?zext0 in E5636.
 have T187:=Fields.field_type view 187%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto).
 have T156:=Fields.field_type view 156%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto).
 have[T5630 E5630]:=P.node_legacy choices phase[::]_ _ 5630%num _ (M.equation view(462,45)5630%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 187%num)(@Eref VarOrder.T 156%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have[T5672 E5672]:=P.node_legacy choices phase[::]_ _ 5672%num _ (M.equation view(461,109)5672%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 187%num)(@Eref VarOrder.T 156%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 have Same:Store.acc 5672%num(A.lane_store view)=Store.acc 5630%num(A.lane_store view)by rewrite E5672 E5630.
 rewrite value_binary !P.value_ref in E5672. cbn[LoFirrtl.type_of_fexpr]in E5672. rewrite T187 T156 in E5672.
 have C5672:Store.acc 5672%num(A.lane_store view)=[::true].
 { apply single_set;[by rewrite E5672 P.fit_uint_low size_low|by rewrite Same]. }
 have[T5673[w5673[Eval5673 E5673]]]:=M.equation view(461,110)5673%num(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 140%num))Logic.eq_refl Logic.eq_refl.
 change(TE.vtyp 5673%num(V.view_types view)=Fuint 1)in T5673.
 change(Some(extract 0 0(Store.acc 140%num(A.lane_store view)))=Some w5673)in Eval5673.
 have Equal5673:=Some_inj Eval5673. subst w5673.
 change(Store.acc 5673%num(A.lane_store view)=C.fit(Fuint 1)(extract 0 0(Store.acc 140%num(A.lane_store view))))in E5673.
 have C5673:Store.acc 5673%num(A.lane_store view)=[::false].
 { apply single_clear;[by rewrite E5673 P.fit_uint_low size_low|rewrite E5673;exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Flush)]. }
 have[T5671 E5671]:=P.node_legacy choices phase[::]_ _ 5671%num _ (M.equation view(461,111)5671%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5673%num)(@Econst VarOrder.T(Fuint 1)[::false]))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !P.value_ref P.value_literal in E5671. cbn[LoFirrtl.type_of_fexpr]in E5671. rewrite T5673 C5673 in E5671.
 change(Store.acc 5671%num(A.lane_store view)=[::true])in E5671.
 change(TE.vtyp 5671%num(V.view_types view)=Fuint 1)in T5671.
 cbn[LoFirrtl.type_of_fexpr]in T5672. rewrite T187 T156 in T5672.
 have[_ E5669]:=P.node_legacy choices phase[::]_ _ 5669%num _ (M.equation view(461,112)5669%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5672%num)(@Eref VarOrder.T 5671%num))Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite value_binary !P.value_ref in E5669. cbn[LoFirrtl.type_of_fexpr]in E5669. rewrite T5672 T5671 C5672 E5671 in E5669.
 change(Store.acc 5669%num(A.lane_store view)=[::true])in E5669.
 rewrite State in E5644. change(Store.acc 5644%num(A.lane_store view)=[::true])in E5644.
 have[word[Value Next]]:=A.lane_driver_value view 5591%num 3 158%num B.state_decl_prefix B.state_decl_suffix B.state_drive_prefix B.state_drive_suffix B.state_driver_body B.state_decl_split B.state_drive_split B.state_reg_member B.state_decl_before B.state_decl_after B.state_drive_after.
 rewrite(F.invalid_free_value B.state_driver_body choices phase[::](F.ConnectionBody 5591%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold B.state_driver_body in Value. rewrite P.value_mux P.value_literal !P.value_ref in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T5590 Reset in Value. cbn[negb Nat.max Nat.sub]in Value. rewrite subnn zext0 in Value.
 change(Some(Store.acc 5590%num(A.lane_store view))=Some word)in Value.
 have Word:=Some_inj Value. rewrite Next -Word.
 rewrite E5590 E5644 /= E5643 E5669 /= E5668.
 by case:(is_zero(Store.acc 5670%num(A.lane_store view)));[left|right].
Qed.
End Actual.
Theorem actual_capture_leaves_idle choices initial whole current records:
 S.execution choices initial whole current records ->
 is_zero(Store.acc 5630%num(A.lane_store(E.actual choices current)))=false ->
 is_zero(extract 0 0(Store.acc 140%num(A.lane_store(E.actual choices current))))=true ->
 is_zero(Store.acc 157%num(A.lane_store(E.actual choices current)))=true ->
 Store.acc 5591%num(C.next_registers(V.view_state(E.actual choices current)))=from_nat 3 1 \/
 Store.acc 5591%num(C.next_registers(V.view_state(E.actual choices current)))=from_nat 3 3.
Proof.
 move=>Run Capture Flush Reset.
 exact(local_capture_leaves_idle(E.actual choices current)(IMFetchAcceptedIdleSeed.IMFetchAcceptedIdleSeed.capture_idle choices initial whole current records Run Capture)Capture Flush Reset).
Qed.
Print Assumptions actual_capture_leaves_idle.
End CacheFakeAcceptedLeavesIdle.
