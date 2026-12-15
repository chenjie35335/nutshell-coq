From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRSretActiveBindings CSRSretActiveSignal MscratchWriteOwnerSignal MscratchWriteOwnerZero EXValidFields DUTIssueControlBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module CSRPortInactiveControl.






Ltac member:=apply NutProof.CSRSretActiveBindings.CSRSretActiveBindings.pending;cbn[NutProof.CSRSretActiveBindings.CSRSretActiveBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma input_zero_disables_port:
 is_zero(Store.acc 41813%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Zero.
 have Stage:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 41788%num 41813%num 41812%num ltac:(member)Zero.
 have Alias:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 41542%num 41788%num ltac:(member)Stage.
 exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view 41543%num 41542%num ltac:(member)Alias).
Qed.
Theorem invalid_ex:
 is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Invalid.
 have[T _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41814%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7967%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member).
 change(TE.vtyp 41814%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T.
 have TV:=EXValidFields.EXValidFields.control_type view 8009%num 1 ltac:(cbn[EXValidBindings.EXValidBindings.control_frontier List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41813%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41813%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41814%num)(@Eref VarOrder.T 8009%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite T TV in Value.
 apply input_zero_disables_port. rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Invalid).
Qed.
Theorem non_csr_fu:
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)<>from_nat 3 3 ->is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Different.
 have FT:=CSRSretActiveSignal.CSRSretActiveSignal.field_type view 7967%num(Fuint 3)ltac:(cbn[NutProof.CSRSretActiveBindings.CSRSretActiveBindings.fields List.In];tauto).
 have FUValue:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7967%num 7596%num 3
 ltac:(apply DUTIssueControlBindings.DUTIssueControlBindings.control_equation_pending;cbn[DUTIssueControlBindings.DUTIssueControlBindings.control_equation_statements List.In];tauto)FT.
 have Width:size(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite FUValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 41814%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41814%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7967%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite FT in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 rewrite Width in Value. cbn[Nat.max Nat.sub]in Value. rewrite ?subnn ?zext0 in Value.
 change(Store.acc 41814%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 3 3])in Value.
 have NoMatch:(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 3 3)=false.
 { apply/negbTE/negP. move/eqP=>Equal. exact(Different Equal). }
 have Zero:is_zero(Store.acc 41814%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Value NoMatch.
 apply input_zero_disables_port.
 exact(NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 41813%num 41814%num 8009%num ltac:(member)Zero).
Qed.
End Actual.
Print Assumptions invalid_ex.
Print Assumptions non_csr_fu.
End CSRPortInactiveControl.
