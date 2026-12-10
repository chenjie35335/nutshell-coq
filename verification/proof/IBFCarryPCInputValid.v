From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IBFCarryPCOwnerHistory DUTIBFControlFields DUTFrontendPipelineBits ReferenceImmediateMuxSemantics ReferenceAddPathTypeMembers ReferenceRFActiveEffectBindings UIntForwardingFacts ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFCarryPCInputValid.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module O:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma special_types:TE.vtyp 51400%num(V.view_types view)=Fuint 1 /\TE.vtyp 51396%num(V.view_types view)=Fuint 1.
Proof.
 have T51491:=proj1(M.equation view(76,45) 51491%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51406%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]))(erefl _)(erefl true)).
 change(TE.vtyp 51491%num(V.view_types view)=Fuint 1)in T51491.
 have T51490:=proj1(M.equation view(76,46) 51490%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51324%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(erefl _)(erefl true)).
 change(TE.vtyp 51490%num(V.view_types view)=Fuint 1)in T51490.
 have T51488:=proj1(M.equation view(76,47) 51488%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51491%num)) (@Eref VarOrder.T (51490%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T51488. rewrite T51491 T51490 in T51488.
 have T51487:=proj1(M.equation view(76,49) 51487%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51489%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(erefl _)(erefl true)).
 change(TE.vtyp 51487%num(V.view_types view)=Fuint 1)in T51487.
 have T51400:=proj1(M.equation view(76,50) 51400%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51488%num)) (@Eref VarOrder.T (51487%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T51400. rewrite T51488 T51487 in T51400.
 have T51486:=proj1(M.equation view(76,51) 51486%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51406%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]))(erefl _)(erefl true)).
 change(TE.vtyp 51486%num(V.view_types view)=Fuint 1)in T51486.
 have T51485:=proj1(M.equation view(76,52) 51485%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51324%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))(erefl _)(erefl true)).
 change(TE.vtyp 51485%num(V.view_types view)=Fuint 1)in T51485.
 have T51484:=proj1(M.equation view(76,53) 51484%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51486%num)) (@Eref VarOrder.T (51485%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T51484. rewrite T51486 T51485 in T51484.
 have T51483:=proj1(M.equation view(76,54) 51483%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (46500%num)))(erefl _)(erefl true)).
 change(TE.vtyp 51483%num(V.view_types view)=Fuint 1)in T51483.
 have T51396:=proj1(M.equation view(76,55) 51396%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51484%num)) (@Eref VarOrder.T (51483%num)))(erefl _)(erefl true)).
 cbn[LoFirrtl.type_of_fexpr]in T51396. rewrite T51484 T51483 in T51396.
 exact(conj T51400 T51396). Qed.
Lemma input_false_gate sink lhs position:
 ReferenceAddPathTypeMembers.reference_type_position_statement position=@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T lhs)(@Eref VarOrder.T 46570%num))->
 ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position position=true ->
 TE.vtyp lhs(V.view_types view)=Fuint 1 ->Store.acc 46570%num(A.lane_store view)=[::false] ->
 Store.acc sink(A.lane_store view)=[::false].
Proof.
 move=>Row Valid Left Input.
 have Right:=DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have[_ Value]:=P.node_legacy choices phase[::] _ _ sink _ (M.equation view position sink _ Row Valid)(erefl true).
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Left Right Input in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !zext0 in Value.
 change(Store.acc sink(A.lane_store view)=C.fit(Fuint 1)(andB(Store.acc lhs(A.lane_store view))[::false]))in Value.
 by rewrite Value UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB /= ?andbF.
Qed.
Theorem overwrite_requires_input:
 O.overwrite(A.lane_store view)=true ->is_zero(Store.acc 46570%num(A.lane_store view))=false.
Proof.
 move=>Enabled.
 have[input Input]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 46570%num 46569%num
 ltac:(apply (DUTIBFControlFields.DUTIBFControlFields.connection_pending 15596);cbn[DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)
 ltac:(apply DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 destruct input;first by rewrite Input.
 have[T0 T1]:=special_types.
 have G51424:=input_false_gate 51424%num 51400%num(76,120)(erefl _)(erefl true)T0 Input.
 have G51419:=input_false_gate 51419%num 51396%num(77,10)(erefl _)(erefl true)T1 Input.
 have G51397:=input_false_gate 51397%num 51400%num(77,35)(erefl _)(erefl true)T0 Input.
 have G51391:=input_false_gate 51391%num 51396%num(77,41)(erefl _)(erefl true)T1 Input.
 unfold O.overwrite in Enabled. rewrite G51424 G51419 G51397 G51391 /= ?andbF ?orbF in Enabled.
 case:(is_zero(Store.acc 51345%num(A.lane_store view)))in Enabled;rewrite ?andbF in Enabled;discriminate Enabled.
Qed.
End Actual.
Print Assumptions overwrite_requires_input.
End IBFCarryPCInputValid.
