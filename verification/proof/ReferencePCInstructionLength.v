From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferencePCSequentialBindings ReferencePCSequentialCandidate.
Module ReferencePCInstructionLength.
Module B:=ReferencePCSequentialBindings.ReferencePCSequentialBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Ltac member:=apply B.statement_pending;cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
(* This premise is the actual architectural 32-bit encoding tag. It selects
   instruction length, not a chosen internal PC branch or a PC equality. *)
Theorem ordinary_encoding_length:
 low 2(Store.acc 14936%num(A.lane_store view))=ones 2 ->
 Store.acc 15243%num(A.lane_store view)=from_nat 3 4.
Proof.
 move=>Encoding.
 have[TExt Ext]:=P.node_legacy choices phase[::]_ _ _ _
 (V.view_nodes view 15245%num(@Eprim_unop VarOrder.T(Uextr 1 0)(@Eref VarOrder.T 14936%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in TExt.
 change(Store.acc 15245%num(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0(Store.acc 14936%num(A.lane_store view))))in Ext.
 rewrite P.fit_uint_low -(@low_as_extract 2 _ Logic.eq_refl) Encoding in Ext.
 have E:Store.acc 15245%num(A.lane_store view)=ones 2 by rewrite Ext;reflexivity.
 have[_ Compare]:=P.node_legacy choices phase[::]_ _ _ _
 (V.view_nodes view 15244%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 15245%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare.
 rewrite TExt P.value_ref P.value_literal E in Compare.
 change(Store.acc 15244%num(A.lane_store view)=[::true])in Compare.
 rewrite(ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_increment view)Compare.
 reflexivity.
Qed.
Theorem ordinary_encoding_candidate:
 low 2(Store.acc 14936%num(A.lane_store view))=ones 2 ->
 Store.acc 15240%num(A.lane_store view)=low 64(LoFirrtl.addB_ext
 (Store.acc 14718%num(A.lane_store view))(from_nat 3 4)).
Proof.
 move=>Encoding.
 have Increment:=ordinary_encoding_length Encoding.
 have Value:=ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_sequential_candidate view.
 rewrite -(ReferencePCSequentialCandidate.ReferencePCSequentialCandidate.actual_increment view)Increment in Value.
 exact Value.
Qed.
End Actual.
Print Assumptions ordinary_encoding_length.
Print Assumptions ordinary_encoding_candidate.
End ReferencePCInstructionLength.
