From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require CSRSretSelectionGates CSRSretSelectionBindings CSRReturnAddressBindings CSROperand2Address MscratchWriteOwnerSignal MscratchWriteOwnerZero ParameterizedRFTransitionCone.
Module CSRReturnAddressControl.
Module B:=CSRReturnAddressBindings.CSRReturnAddressBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module Z:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.
Local Opaque lo_module_0_stmts C.pending C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma node_band_right sink lhs rhs:
 TE.vtyp lhs(V.view_types view)=Fuint 1 ->TE.vtyp rhs(V.view_types view)=Fuint 1 ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)))(C.pending lo_module_0_stmts) ->
 is_zero(Store.acc rhs(A.lane_store view))=true ->is_zero(Store.acc sink(A.lane_store view))=true.
Proof.
 move=>LeftType RightType Member Zero. have[_ Value]:=P.node_legacy _ _ _ _ _ _ _(V.view_nodes view sink _ Member)Logic.eq_refl.
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LeftType RightType in Value. rewrite Value. apply W.zero_fit. exact(W.zero_band_uint_right 1 1 _ _ Zero).
Qed.
Theorem guard_types:
 TE.vtyp 41543%num(V.view_types view)=Fuint 1 /\TE.vtyp 43117%num(V.view_types view)=Fuint 1 /\TE.vtyp 43119%num(V.view_types view)=Fuint 1 /\TE.vtyp 43120%num(V.view_types view)=Fuint 1.
Proof.
 have T41543:=CSRSretSelectionGates.CSRSretSelectionGates.field_type view 41543%num(Fuint 1)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
 have T41539:=CSRSretSelectionGates.CSRSretSelectionGates.field_type view 41539%num(Fuint 7)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
 have T41494:=CSRSretSelectionGates.CSRSretSelectionGates.field_type view 41494%num(Fuint 1)ltac:(cbn[CSRSretSelectionBindings.CSRSretSelectionBindings.fields List.In];tauto).
 have[T43683 _]:=P.node_legacy _ _ _ _ _ 43683%num _(V.view_nodes view 43683%num (@Eprim_unop VarOrder.T (Uextr 11 0) (@Eref VarOrder.T (41540%num)))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 43683%num(V.view_types view)=Fuint 12)in T43683.
 have[T43682 _]:=P.node_legacy _ _ _ _ _ 43682%num _(V.view_nodes view 43682%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43682. rewrite ?T43683 in T43682.
 change(TE.vtyp 43682%num(V.view_types view)=Fuint 1)in T43682.
 have[T43681 _]:=P.node_legacy _ _ _ _ _ 43681%num _(V.view_nodes view 43681%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43681. rewrite ?T41539 in T43681.
 change(TE.vtyp 43681%num(V.view_types view)=Fuint 1)in T43681.
 have[T43679 _]:=P.node_legacy _ _ _ _ _ 43679%num _(V.view_nodes view 43679%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41494%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43679. rewrite ?T41494 in T43679.
 change(TE.vtyp 43679%num(V.view_types view)=Fuint 1)in T43679.
 have[T43680 _]:=P.node_legacy _ _ _ _ _ 43680%num _(V.view_nodes view 43680%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43682%num)) (@Eref VarOrder.T (43681%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43680. rewrite ?T43682 ?T43681 in T43680.
 change(TE.vtyp 43680%num(V.view_types view)=Fuint 1)in T43680.
 have[T43117 _]:=P.node_legacy _ _ _ _ _ 43117%num _(V.view_nodes view 43117%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43680%num)) (@Eref VarOrder.T (43679%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43117. rewrite ?T43680 ?T43679 in T43117.
 change(TE.vtyp 43117%num(V.view_types view)=Fuint 1)in T43117.
 have[T43687 _]:=P.node_legacy _ _ _ _ _ 43687%num _(V.view_nodes view 43687%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 9) [:: false; true; false; false; false; false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43687. rewrite ?T43683 in T43687.
 change(TE.vtyp 43687%num(V.view_types view)=Fuint 1)in T43687.
 have[T43686 _]:=P.node_legacy _ _ _ _ _ 43686%num _(V.view_nodes view 43686%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43686. rewrite ?T41539 in T43686.
 change(TE.vtyp 43686%num(V.view_types view)=Fuint 1)in T43686.
 have[T43684 _]:=P.node_legacy _ _ _ _ _ 43684%num _(V.view_nodes view 43684%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41494%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43684. rewrite ?T41494 in T43684.
 change(TE.vtyp 43684%num(V.view_types view)=Fuint 1)in T43684.
 have[T43685 _]:=P.node_legacy _ _ _ _ _ 43685%num _(V.view_nodes view 43685%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43687%num)) (@Eref VarOrder.T (43686%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43685. rewrite ?T43687 ?T43686 in T43685.
 change(TE.vtyp 43685%num(V.view_types view)=Fuint 1)in T43685.
 have[T43119 _]:=P.node_legacy _ _ _ _ _ 43119%num _(V.view_nodes view 43119%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43685%num)) (@Eref VarOrder.T (43684%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43119. rewrite ?T43685 ?T43684 in T43119.
 change(TE.vtyp 43119%num(V.view_types view)=Fuint 1)in T43119.
 have[T43691 _]:=P.node_legacy _ _ _ _ _ 43691%num _(V.view_nodes view 43691%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 10) [:: false; true; false; false; false; false; false; false; true; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43691. rewrite ?T43683 in T43691.
 change(TE.vtyp 43691%num(V.view_types view)=Fuint 1)in T43691.
 have[T43690 _]:=P.node_legacy _ _ _ _ _ 43690%num _(V.view_nodes view 43690%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41539%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43690. rewrite ?T41539 in T43690.
 change(TE.vtyp 43690%num(V.view_types view)=Fuint 1)in T43690.
 have[T43688 _]:=P.node_legacy _ _ _ _ _ 43688%num _(V.view_nodes view 43688%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41494%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43688. rewrite ?T41494 in T43688.
 change(TE.vtyp 43688%num(V.view_types view)=Fuint 1)in T43688.
 have[T43689 _]:=P.node_legacy _ _ _ _ _ 43689%num _(V.view_nodes view 43689%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43691%num)) (@Eref VarOrder.T (43690%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43689. rewrite ?T43691 ?T43690 in T43689.
 change(TE.vtyp 43689%num(V.view_types view)=Fuint 1)in T43689.
 have[T43120 _]:=P.node_legacy _ _ _ _ _ 43120%num _(V.view_nodes view 43120%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43689%num)) (@Eref VarOrder.T (43688%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T43120. rewrite ?T43689 ?T43688 in T43120.
 change(TE.vtyp 43120%num(V.view_types view)=Fuint 1)in T43120.
 exact(conj T41543(conj T43117(conj T43119 T43120))).
Qed.
Theorem address_not_return:
 (Store.acc 43683%num(A.lane_store view)=from_N 12 0 \/Store.acc 43683%num(A.lane_store view)=from_N 12 1) ->
 is_zero(Store.acc 42818%num(A.lane_store view))=true /\is_zero(Store.acc 42916%num(A.lane_store view))=true /\is_zero(Store.acc 43018%num(A.lane_store view))=true.
Proof.
 move=>Address. have[PortType[MType[SType UType]]]:=guard_types.
 have SourceType:=CSROperand2Address.CSROperand2Address.wire_type view 41540%num ltac:(cbn[CSROperand2AddressBindings.CSROperand2AddressBindings.wires List.In];tauto).
 have[AddressType _]:=P.node_legacy _ _ _ _ _ 43683%num _(V.view_nodes view 43683%num (@Eprim_unop VarOrder.T (Uextr 11 0) (@Eref VarOrder.T (41540%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in AddressType. rewrite ?SourceType in AddressType.
 have[_ Value43682]:=P.node_legacy _ _ _ _ _ 43682%num _(V.view_nodes view 43682%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary P.value_ref P.value_literal in Value43682. cbn[LoFirrtl.type_of_fexpr]in Value43682. rewrite AddressType in Value43682.
 have Z43682:is_zero(Store.acc 43682%num(A.lane_store view))=true.
 { destruct Address as[Zero|One];[rewrite Value43682 Zero|rewrite Value43682 One];reflexivity. }
 have[_ Value43687]:=P.node_legacy _ _ _ _ _ 43687%num _(V.view_nodes view 43687%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 9) [:: false; true; false; false; false; false; false; false; true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary P.value_ref P.value_literal in Value43687. cbn[LoFirrtl.type_of_fexpr]in Value43687. rewrite AddressType in Value43687.
 have Z43687:is_zero(Store.acc 43687%num(A.lane_store view))=true.
 { destruct Address as[Zero|One];[rewrite Value43687 Zero|rewrite Value43687 One];reflexivity. }
 have[_ Value43691]:=P.node_legacy _ _ _ _ _ 43691%num _(V.view_nodes view 43691%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (43683%num)) (@Econst VarOrder.T (Fuint 10) [:: false; true; false; false; false; false; false; false; true; true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary P.value_ref P.value_literal in Value43691. cbn[LoFirrtl.type_of_fexpr]in Value43691. rewrite AddressType in Value43691.
 have Z43691:is_zero(Store.acc 43691%num(A.lane_store view))=true.
 { destruct Address as[Zero|One];[rewrite Value43691 Zero|rewrite Value43691 One];reflexivity. }
 have Z43680:=Z.node_band_zero_left view 43680%num 43682%num 43681%num ltac:(member)Z43682.
 have Z43117:=Z.node_band_zero_left view 43117%num 43680%num 43679%num ltac:(member)Z43680.
 have Z42818:=node_band_right 42818%num 41543%num 43117%num PortType MType ltac:(member)Z43117.
 have Z43685:=Z.node_band_zero_left view 43685%num 43687%num 43686%num ltac:(member)Z43687.
 have Z43119:=Z.node_band_zero_left view 43119%num 43685%num 43684%num ltac:(member)Z43685.
 have Z42916:=node_band_right 42916%num 41543%num 43119%num PortType SType ltac:(member)Z43119.
 have Z43689:=Z.node_band_zero_left view 43689%num 43691%num 43690%num ltac:(member)Z43691.
 have Z43120:=Z.node_band_zero_left view 43120%num 43689%num 43688%num ltac:(member)Z43689.
 have Z43018:=node_band_right 43018%num 41543%num 43120%num PortType UType ltac:(member)Z43120.
 exact(conj Z42818(conj Z42916 Z43018)).
Qed.
End Actual.
End CSRReturnAddressControl.
Print Assumptions CSRReturnAddressControl.address_not_return.
