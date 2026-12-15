From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferencePCSequentialBindings ReferencePCSequentialCandidate.
Module ReferencePCCompressedInstructionLength.




Ltac member:=apply NutProof.ReferencePCSequentialBindings.ReferencePCSequentialBindings.statement_pending;cbn[NutProof.ReferencePCSequentialBindings.ReferencePCSequentialBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
(* The actual non-32-bit encoding tag selects the two-byte increment.
   This length theorem does not assert that the encoding is a legal instruction. *)
Theorem compressed_encoding_length:
 low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 Store.acc 15243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 2.
Proof.
 move=>Encoding.
 have[TExt Ext]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15245%num(@Eprim_unop VarOrder.T(Uextr 1 0)(@Eref VarOrder.T 14936%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TExt.
 change(Store.acc 15245%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Ext.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 2 _ Logic.eq_refl) in Ext.
 have E:(Store.acc 15245%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==ones 2)=false.
 { rewrite Ext (low_low _ (leqnn 2)). exact(negbTE Encoding). }
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 15244%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 15245%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 rewrite TExt NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare.
 have Width:size(Store.acc 15245%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Ext size_low.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Compare.
 rewrite Width in Compare.
 rewrite /zext /= !cats0 in Compare.
 rewrite E in Compare.
 change(Store.acc 15244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Compare.
 rewrite(ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_increment view)Compare.
 reflexivity.
Qed.
Theorem compressed_encoding_candidate:
 low 2(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 Store.acc 15240%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 2)).
Proof.
 move=>Encoding.
 have Increment:=compressed_encoding_length Encoding.
 have Value:=ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_sequential_candidate view.
 rewrite -(ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_increment view)Increment in Value.
 exact Value.
Qed.
End Actual.
Print Assumptions compressed_encoding_length.
Print Assumptions compressed_encoding_candidate.
End ReferencePCCompressedInstructionLength.
