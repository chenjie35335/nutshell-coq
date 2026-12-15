From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceDIVWActualSelection ReferenceDIVWOverflowConstants ReferenceDIVWActualTypes ReferenceDIVWOperands SignedWordQuotientAgreement UIntForwardingFacts.
Module ReferenceDIVWActualGuard.







Definition exceptional_pair left right:=(low 32 left==NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word)&&(low 32 right==ones 32).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma compare32 sink left right l r:
 TE.vtyp left(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32 ->TE.vtyp right(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32 ->
 size l=32 ->size r=32 ->Store.acc left(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=l ->Store.acc right(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=r ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::l==r].
Proof.
 move=>LT RT LW RW Left Right Node.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left Right in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq l r))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite LW RW ?maxnn ?subnn ?zext0 in Value.
 change(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::l==r])in Value.
 destruct(l==r);exact Value.
Qed.
Theorem actual_guard:
 Store.acc 22734%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::exceptional_pair(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 have EL:=NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 13 lo_module_0_stmt_43629 Logic.eq_refl Logic.eq_refl.
 have EC:=NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 14 lo_module_0_stmt_43630 Logic.eq_refl Logic.eq_refl.
 have ER:=NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 15 lo_module_0_stmt_43631 Logic.eq_refl Logic.eq_refl.
 have EG:=NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.equation view 16 lo_module_0_stmt_43632 Logic.eq_refl Logic.eq_refl.
 have[Left Right]:=ReferenceDIVWOperands.ReferenceDIVWOperands.actual_inputs view.
 have LA:=NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.type32 view 22742%num ltac:(cbn[NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have RB:=NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.type32 view 22740%num ltac:(cbn[NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have LC:=NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.type32 view 22741%num ltac:(cbn[NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.targets32 List.In];tauto).
 have[CT CV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EC Logic.eq_refl.
 change(TE.vtyp 22739%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32)in CT.
 change(Store.acc 22739%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=ones 32)in CV.
 have LeftCompare:=compare32 22738%num 22742%num 22741%num _ _ LA LC(size_low 32 _)(NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.minimum_width)Left
 (ReferenceDIVWOverflowConstants.ReferenceDIVWOverflowConstants.comparison_constant view)EL.
 have RightCompare:=compare32 22737%num 22740%num 22739%num _ _ RB CT(size_low 32 _)(size_ones 32)Right CV ER.
 have LT:=NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.type1 view 22738%num ltac:(cbn[NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.targets1 List.In];tauto).
 have RT:=NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.type1 view 22737%num ltac:(cbn[NutProof.ReferenceDIVWActualTypes.ReferenceDIVWActualTypes.targets1 List.In];tauto).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ EG Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref LeftCompare RightCompare in Value.
 cbn[LoFirrtl.ebinop_op]in Value.
 change(Store.acc 22734%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)
 (andB[::low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word]
 [::low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==ones 32]))in Value.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB in Value.
 exact Value.
Qed.
Theorem actual_value:
 Store.acc 22723%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceDIVWActualSelection.ReferenceDIVWActualSelection.actual_value view)
 /ReferenceDIVWActualSelection.ReferenceDIVWActualSelection.calculate /ReferenceDIVWActualSelection.ReferenceDIVWActualSelection.core
 actual_guard /SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate /SignedWordQuotientAgreement.SignedWordQuotientAgreement.core.
 case Zero:(low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 32);first reflexivity.
 case Guard:(exceptional_pair(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 move:Guard. rewrite /exceptional_pair. move/andP=>[/eqP Left /eqP Right].
 rewrite /NutProof.ReferenceDIVWCoreArithmetic.ReferenceDIVWCoreArithmetic.calculate Left Right.
 have Special:low 32(sdivB NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word(ones 32))=NutProof.SignedWordOverflowConstant.SignedWordOverflowConstant.min_word by vm_compute;reflexivity.
 by rewrite Special.
Qed.
End Actual.
Print Assumptions actual_guard.
Print Assumptions actual_value.
End ReferenceDIVWActualGuard.
