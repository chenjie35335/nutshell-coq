From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceJALRGuardExclusion ReferenceJALRInstructionFields ReferenceBitwiseImmediatePaths ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics.
From NutProof Require ReferenceBranchGuardExclusion ReferenceBranchInstructionFields ReferenceBranchSelection.

From NutProof Require ReferenceBranchImmediateSelectionTypes.
From NutProof Require ReferenceJumpSetPCControl ReferenceBranchExplicitPC ReferenceBranchActualComparison ReferenceBranchSourceIndices ReferenceBranchTargetArithmetic ReferencePCInstructionLength IMNoExceptionExecutionDomain IMNoExceptionPCControl IMNoExceptionActualPoint LoadSynchronizedReceiptExecution.

From NutProof Require ReferenceBranchExceptionBindings ReferenceBranchSetPCValues.

Module ReferenceBranchNoExceptionPC.














Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac field:=apply NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.field_type;cbn[NutProof.ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.fields List.In];tauto.
Lemma value_22228:Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22230%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22231%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,107)22228%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22230:TE.vtyp 22230%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22230 in Value.
 have T22231:TE.vtyp 22231%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22231 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22230:Store.acc 22230%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22236%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22237%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,102)22230%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22236:TE.vtyp 22236%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22236 in Value.
 have T22237:TE.vtyp 22237%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22237 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22236:Store.acc 22236%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 17133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22243%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,97)22236%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22242:TE.vtyp 22242%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22242 in Value.
 have T22243:TE.vtyp 22243%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22243 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 17133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22242:Store.acc 22242%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 18066%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22247%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22248%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,93)22242%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22248:TE.vtyp 22248%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22248 in Value.
 have T22247:TE.vtyp 22247%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22247 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 18066%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22247:Store.acc 22247%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 18992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22253%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22254%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,88)22247%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22253:TE.vtyp 22253%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22253 in Value.
 have T22254:TE.vtyp 22254%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22254 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 18992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22253:Store.acc 22253%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 19917%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22259%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22260%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,83)22253%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22259:TE.vtyp 22259%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22259 in Value.
 have T22260:TE.vtyp 22260%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22260 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 19917%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22259:Store.acc 22259%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 20870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22264%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22265%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,79)22259%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22264:TE.vtyp 22264%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22264 in Value.
 have T22265:TE.vtyp 22265%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22265 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 20870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22264:Store.acc 22264%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 21070%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22266%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 22267%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,77)22264%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22266:TE.vtyp 22266%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22266 in Value.
 have T22267:TE.vtyp 22267%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22267 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 21070%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22266:Store.acc 22266%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 23905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 23908%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 23909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(332,5)22266%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T23908:TE.vtyp 23908%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T23908 in Value.
 have T23909:TE.vtyp 23909%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T23909 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 23905%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_23908:Store.acc 23908%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 24204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 24268%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 24269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(328,119)23908%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T24268:TE.vtyp 24268%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T24268 in Value.
 have T24269:TE.vtyp 24269%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T24269 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 24204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_24268:Store.acc 24268%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 24549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 24551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 24552%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(325,120)24268%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T24552:TE.vtyp 24552%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T24552 in Value.
 have T24551:TE.vtyp 24551%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T24551 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 24549%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_24551:Store.acc 24551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 24778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 24842%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 24843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(323,45)24551%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T24842:TE.vtyp 24842%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T24842 in Value.
 have T24843:TE.vtyp 24843%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T24843 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 24778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_24842:Store.acc 24842%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 26844%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 26847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 26848%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(307,58)24842%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T26848:TE.vtyp 26848%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26848 in Value.
 have T26847:TE.vtyp 26847%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T26847 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 26844%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_26847:Store.acc 26847%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 27167%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 27231%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 27232%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(304,10)26847%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T27232:TE.vtyp 27232%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T27232 in Value.
 have T27231:TE.vtyp 27231%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T27231 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 27167%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_27231:Store.acc 27231%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 27562%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 27564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 27565%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(300,40)27231%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T27564:TE.vtyp 27564%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T27564 in Value.
 have T27565:TE.vtyp 27565%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T27565 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 27562%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_27564:Store.acc 27564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 27790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 27854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 27855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(297,93)27564%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T27854:TE.vtyp 27854%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T27854 in Value.
 have T27855:TE.vtyp 27855%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T27855 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 27790%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_27854:Store.acc 27854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 28098%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 28101%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 28102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(294,126)27854%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T28101:TE.vtyp 28101%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T28101 in Value.
 have T28102:TE.vtyp 28102%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T28102 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 28098%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_28101:Store.acc 28101%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 28412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 28413%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(292,31)28101%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T28412:TE.vtyp 28412%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T28412 in Value.
 have T28413:TE.vtyp 28413%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T28413 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 28347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_28412:Store.acc 28412%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 28704%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 28769%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 28770%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(288,115)28412%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T28769:TE.vtyp 28769%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T28769 in Value.
 have T28770:TE.vtyp 28770%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T28770 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 28704%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_28769:Store.acc 28769%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 30276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 30274%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 30275%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,89)28769%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T30274:TE.vtyp 30274%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30274 in Value.
 have T30275:TE.vtyp 30275%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30275 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 30276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_30274:Store.acc 30274%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 30289%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 30288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [::true])).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,81)30274%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T30288:TE.vtyp 30288%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30288 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 30289%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_30288:Store.acc 30288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 30298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 30301%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 30302%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(276,74)30288%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T30301:TE.vtyp 30301%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30301 in Value.
 have T30302:TE.vtyp 30302%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30302 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 30298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_30301:Store.acc 30301%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 30547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 30550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 30551%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(274,10)30301%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T30550:TE.vtyp 30550%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30550 in Value.
 have T30551:TE.vtyp 30551%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30551 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 30547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_30550:Store.acc 30550%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 30795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 30823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 30824%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(271,56)30550%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T30824:TE.vtyp 30824%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30824 in Value.
 have T30823:TE.vtyp 30823%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T30823 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 30795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_30823:Store.acc 30823%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 31021%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 31086%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 31087%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(268,123)30823%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T31086:TE.vtyp 31086%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T31086 in Value.
 have T31087:TE.vtyp 31087%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T31087 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 31021%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_31086:Store.acc 31086%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 31377%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 31470%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 31471%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(265,65)31086%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T31470:TE.vtyp 31470%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T31470 in Value.
 have T31471:TE.vtyp 31471%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T31471 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 31377%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_31470:Store.acc 31470%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 31682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 31747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 31748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(262,88)31470%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T31747:TE.vtyp 31747%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T31747 in Value.
 have T31748:TE.vtyp 31748%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T31748 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 31682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_31747:Store.acc 31747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32041%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32106%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32107%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(259,42)31747%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32106:TE.vtyp 32106%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32106 in Value.
 have T32107:TE.vtyp 32107%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32107 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32041%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32106:Store.acc 32106%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32465%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(255,124)32106%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32464:TE.vtyp 32464%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32464 in Value.
 have T32465:TE.vtyp 32465%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32465 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32400%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32464:Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,94)32464%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32741:TE.vtyp 32741%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32741 in Value.
 have T32742:TE.vtyp 32742%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32742 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32741:Store.acc 32741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32766%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32767%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,74)32741%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32766:TE.vtyp 32766%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32766 in Value.
 have T32767:TE.vtyp 32767%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32767 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32766:Store.acc 32766%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,54)32766%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32792:TE.vtyp 32792%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32792 in Value.
 have T32791:TE.vtyp 32791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32791 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32791:Store.acc 32791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32816%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32817%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,34)32791%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32816:TE.vtyp 32816%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32816 in Value.
 have T32817:TE.vtyp 32817%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32817 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32816:Store.acc 32816%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32842%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,14)32816%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32841:TE.vtyp 32841%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32841 in Value.
 have T32842:TE.vtyp 32842%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32842 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32841:Store.acc 32841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32866%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,122)32841%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32866:TE.vtyp 32866%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32866 in Value.
 have T32867:TE.vtyp 32867%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32867 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32867:Store.acc 32867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32866%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,116)32867%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32866:TE.vtyp 32866%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32866 in Value.
 have T32879:TE.vtyp 32879%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32879 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32879:Store.acc 32879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::true] else Store.acc 32866%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(251,112)32879%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32866:TE.vtyp 32866%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32866 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32842:Store.acc 32842%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,8)32842%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32841:TE.vtyp 32841%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32841 in Value.
 have T32854:TE.vtyp 32854%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32854 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32854:Store.acc 32854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32859%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::true] else Store.acc 32841%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,4)32854%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32841:TE.vtyp 32841%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32841 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32859%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32817:Store.acc 32817%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32816%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32829%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,28)32817%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32816:TE.vtyp 32816%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32816 in Value.
 have T32829:TE.vtyp 32829%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32829 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32829:Store.acc 32829%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::true] else Store.acc 32816%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,24)32829%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32816:TE.vtyp 32816%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32816 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32767:Store.acc 32767%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32766%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,68)32767%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32779:TE.vtyp 32779%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32779 in Value.
 have T32766:TE.vtyp 32766%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32766 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32779:Store.acc 32779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::true] else Store.acc 32766%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,64)32779%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32766:TE.vtyp 32766%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32766 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32792:Store.acc 32792%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32805%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,48)32792%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32804:TE.vtyp 32804%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32804 in Value.
 have T32791:TE.vtyp 32791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32791 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32805%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32804:Store.acc 32804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32809%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::true] else Store.acc 32791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,44)32804%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32791:TE.vtyp 32791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32791 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32809%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32742:Store.acc 32742%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32755%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 32741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc 32754%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,88)32742%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32754:TE.vtyp 32754%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32754 in Value.
 have T32741:TE.vtyp 32741%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32741 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32755%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_32754:Store.acc 32754%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 32759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::true] else Store.acc 32741%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(252,84)32754%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T32741:TE.vtyp 32741%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T32741 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 32759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_14810:Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 22226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,110)14810%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22226:TE.vtyp 22226%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22226 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 exact Value.
Qed.
Lemma value_22226:Store.acc 22226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then [::false] else Store.acc 22227%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,109)22226%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22227:TE.vtyp 22227%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22227 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma value_22227:Store.acc 22227%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)((if is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) else [::true])).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(344,108)22227%num _ Logic.eq_refl Logic.eq_refl)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 have T22228:TE.vtyp 22228%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 rewrite T22228 in Value.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Lemma selected_prefix n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Active.
 have Z15276:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 15276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 10 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22228 Z15276.
 have Z16207:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 16207%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 11 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22230 Z16207.
 have Z17133:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 17133%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 12 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22236 Z17133.
 have Z18066:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 18066%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 13 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22242 Z18066.
 have Z18992:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 18992%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 14 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22247 Z18992.
 have Z19917:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 19917%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 15 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22253 Z19917.
 have Z20870:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 20870%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 18 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22259 Z20870.
 have Z21070:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 21070%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 19 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22264 Z21070.
 have Z23905:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 23905%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 36 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_22266 Z23905.
 have Z24204:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 24204%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 37 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_23908 Z24204.
 have Z24549:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 24549%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 38 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_24268 Z24549.
 have Z24778:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 24778%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 39 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_24551 Z24778.
 have Z26844:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 26844%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 58 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_24842 Z26844.
 have Z27167:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 27167%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 59 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_26847 Z27167.
 have Z27562:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 27562%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 60 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_27231 Z27562.
 have Z27790:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 27790%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 61 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_27564 Z27790.
 have Z28098:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 28098%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28098;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 62 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_27854 Z28098.
 have Z28347:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 28347%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28347;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 63 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_28101 Z28347.
 have Z28704:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 28704%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_28704;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 64 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_28412 Z28704.
 have Z30276:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 30276%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30276;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 81 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_28769 Z30276.
 have Z30289:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 30289%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30289;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 82 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_30274 Z30289.
 have Z30298:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 30298%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30298;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 83 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_30288 Z30298.
 have Z30547:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 30547%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30547;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 84 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_30301 Z30547.
 have Z30795:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 30795%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_30795;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 85 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_30550 Z30795.
 have Z31021:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 31021%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31021;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 86 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_30823 Z31021.
 have Z31377:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 31377%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31377;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 87 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_31086 Z31377.
 have Z31682:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 31682%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_31682;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 88 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_31470 Z31682.
 have Z32041:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 32041%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32041;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 89 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_31747 Z32041.
 have Z32400:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes n view Bound Active 32400%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32400;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 90 right;left;reflexivity])ltac:(destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity).
 rewrite value_32106 Z32400.
 by rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Lemma bad_lower_0:is_zero(Store.acc 32868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32884%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Taken Failure.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32464 Z32743.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32741 Z32768.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32766 Z32793.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32791 Z32818.
 have Z32843:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active 32843%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32843;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 95 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32816 Z32843.
 rewrite value_32841 Active value_32867 Taken value_32879 Failure. reflexivity.
Qed.
Lemma bad_lower_1:is_zero(Store.acc 32843%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32855%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32859%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Taken Failure.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32464 Z32743.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32741 Z32768.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32766 Z32793.
 have Z32818:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active 32818%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32818;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 94 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32791 Z32818.
 rewrite value_32816 Active value_32842 Taken value_32854 Failure. reflexivity.
Qed.
Lemma bad_lower_2:is_zero(Store.acc 32818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32830%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Taken Failure.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32464 Z32743.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32741 Z32768.
 have Z32793:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active 32793%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32793;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 93 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32766 Z32793.
 rewrite value_32791 Active value_32817 Taken value_32829 Failure. reflexivity.
Qed.
Lemma bad_lower_3:is_zero(Store.acc 32768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32780%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32784%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Taken Failure.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 3 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32464 Z32743.
 rewrite value_32741 Active value_32767 Taken value_32779 Failure. reflexivity.
Qed.
Lemma bad_lower_4:is_zero(Store.acc 32793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32805%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32809%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Taken Failure.
 have Z32743:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32743%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32743;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 91 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32464 Z32743.
 have Z32768:=NutProof.ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active 32768%num ltac:(unfold ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets;apply List.in_or_app;left;apply List.in_map_iff;exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32768;split;[reflexivity|unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 92 right;left;reflexivity])Logic.eq_refl.
 rewrite value_32741 Z32768.
 rewrite value_32766 Active value_32792 Taken value_32804 Failure. reflexivity.
Qed.
Lemma bad_lower_5:is_zero(Store.acc 32743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32755%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 32759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Active Taken Failure.
 rewrite value_32464 Active value_32742 Taken value_32754 Failure. reflexivity.
Qed.
Theorem bad_clause n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBranchExplicitPC.ReferenceBranchExplicitPC.success_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 22228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Bound Active Taken Failure. rewrite(selected_prefix n Bound Active).
 have Lower:Store.acc 32464%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound.
 - exact(bad_lower_0 Active Taken Failure).
 - exact(bad_lower_1 Active Taken Failure).
 - exact(bad_lower_2 Active Taken Failure).
 - exact(bad_lower_3 Active Taken Failure).
 - exact(bad_lower_4 Active Taken Failure).
 - exact(bad_lower_5 Active Taken Failure).
 } by rewrite Lower.
Qed.
Theorem bad_raises n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBranchExplicitPC.ReferenceBranchExplicitPC.success_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 14810%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Bound Active Taken Failure. have[Valid _]:=NutProof.ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view n Bound Active.
 have Clause:=bad_clause n Bound Active Taken Failure.
 rewrite value_14810 value_22226 Valid value_22227 Clause.
 case:(is_zero(Store.acc 22229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
Theorem taken_success n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBranchExplicitPC.ReferenceBranchExplicitPC.success_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Bound Active NoException Reset Taken.
 case Failure:(is_zero(Store.acc(NutProof.ReferenceBranchExplicitPC.ReferenceBranchExplicitPC.success_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 have Raised:=bad_raises n Bound Active Taken Failure.
 have Clear:=NutProof.IMNoExceptionPCControl.IMNoExceptionPCControl.reference_raise_clear view NoException Reset.
 rewrite Raised in Clear. discriminate Clear.
Qed.
Theorem setpc_is_taken n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->NutProof.ReferenceBranchSetPCValues.ReferenceBranchSetPCValues.setpc n(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=~~is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Active NoException Reset. rewrite /NutProof.ReferenceBranchSetPCValues.ReferenceBranchSetPCValues.setpc /NutProof.ReferenceBranchSetPCValues.ReferenceBranchSetPCValues.taken /NutProof.ReferenceBranchSetPCValues.ReferenceBranchSetPCValues.successful.
 case Taken:(is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 by rewrite(taken_success n Bound Active NoException Reset Taken).
Qed.
Theorem next_no_exception n:n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4))else low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Bound Active NoException. rewrite(NutProof.ReferenceBranchSetPCValues.ReferenceBranchSetPCValues.next_no_exception view n Bound Active NoException).
 case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite(setpc_is_taken n Bound Active NoException Reset).
 case:(is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity.
Qed.
End Actual.


Theorem actual_next_no_exception choices initial whole current records n:NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.domain choices initial whole ->NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->n<6 ->
 let view:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current in is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if is_zero(Store.acc(NutProof.ReferenceBranchActualComparison.ReferenceBranchActualComparison.taken_node n)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4))else low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 23896%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Scope Execution Bound /= Active.
 exact(next_no_exception(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)n Bound Active(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial whole current records Scope Execution)).
Qed.
Print Assumptions actual_next_no_exception.
End ReferenceBranchNoExceptionPC.
