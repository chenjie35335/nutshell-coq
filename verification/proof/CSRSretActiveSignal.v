From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane CSRSretActiveBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerSignal MscratchPhaseControl.
Module CSRSretActiveSignal.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ :
 List.In (id,typ) CSRSretActiveBindings.CSRSretActiveBindings.fields -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=CSRSretActiveBindings.CSRSretActiveBindings.canonical_fields. unfold CSRSretActiveBindings.CSRSretActiveBindings.checked_fields in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member. move/eqP:Found=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id typ Found).
Qed.
Theorem actual_active {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7967%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_N 3 3 ->
 is_zero (Store.acc (8256%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero (Store.acc (8320%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 Store.acc (41543%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=>FU Out Flush.
 pose te:=ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have T7967:=field_type view (7967%num) (Fuint 3) ltac:(unfold CSRSretActiveBindings.CSRSretActiveBindings.fields;do 0 right;left;reflexivity).
 have T8009:=field_type view (8009%num) (Fuint 1) ltac:(unfold CSRSretActiveBindings.CSRSretActiveBindings.fields;do 1 right;left;reflexivity).
 have T7951:=field_type view (7951%num) (Fuint 1) ltac:(unfold CSRSretActiveBindings.CSRSretActiveBindings.fields;do 2 right;left;reflexivity).
 have T41543:=field_type view (41543%num) (Fuint 1) ltac:(unfold CSRSretActiveBindings.CSRSretActiveBindings.fields;do 3 right;left;reflexivity).
 have Active:is_zero (Store.acc (8009%num) store)=false.
 { case Zero:(is_zero (Store.acc (8009%num) store));last reflexivity.
   have Z41702:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (41702%num) (8009%num) (41750%num) ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 6 right;left;reflexivity) Zero.
   have Z8318:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.connection_ref_zero view (8318%num) (41702%num) ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 7 right;left;reflexivity) Z41702.
   have Z8256:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view (8256%num) (8318%num) (7952%num) ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 8 right;left;reflexivity) Z8318.
   by rewrite Z8256 in Out. }
 have E8009:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (8009%num) (7680%num) 1 ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 9 right;left;reflexivity) T8009.
 have Width:size (Store.acc (8009%num) store)= 1 by rewrite E8009 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Word:Store.acc (8009%num) store=[::true].
 { destruct (Store.acc (8009%num) store) as [|b [|c rest]];cbn [size] in Width;try discriminate.
   destruct b;first reflexivity. discriminate Active. }
 have [FlushSame FlushWidth]:=MscratchPhaseControl.MscratchPhaseControl.csr_flush_equal_and_width view.
 have ZeroFlush:is_zero (Store.acc (7951%num) store)=true by rewrite FlushSame.
 have FlushWord:Store.acc (7951%num) store=[::false] by rewrite (is_zero_zeros ZeroFlush) FlushWidth.
 have Node41814:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41814%num) _ ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 0 right;left;reflexivity).
 have [T41814 E41814]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41814%num) _ Node41814 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41814. cbn [LoFirrtl.type_of_fexpr] in T41814,E41814.
 rewrite T7967 in T41814,E41814.
 change (TE.vtyp (41814%num) te=Fuint 1) in T41814.
 have Node41813:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41813%num) _ ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 1 right;left;reflexivity).
 have [T41813 E41813]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41813%num) _ Node41813 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41813. cbn [LoFirrtl.type_of_fexpr] in T41813,E41813.
 rewrite T41814 T8009 in T41813,E41813.
 change (TE.vtyp (41813%num) te=Fuint 1) in T41813.
 have Node41812:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41812%num) _ ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 2 right;left;reflexivity).
 have [T41812 E41812]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41812%num) _ Node41812 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41812. cbn [LoFirrtl.type_of_fexpr] in T41812,E41812.
 rewrite T7951 in T41812,E41812.
 change (TE.vtyp (41812%num) te=Fuint 1) in T41812.
 have Node41788:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41788%num) _ ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 3 right;left;reflexivity).
 have [T41788 E41788]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41788%num) _ Node41788 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E41788. cbn [LoFirrtl.type_of_fexpr] in T41788,E41788.
 rewrite T41813 T41812 in T41788,E41788.
 change (TE.vtyp (41788%num) te=Fuint 1) in T41788.
 have Node41542:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (41542%num) _ ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 4 right;left;reflexivity).
 have [T41542 E41542]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (41542%num) _ Node41542 Logic.eq_refl.
 change (Store.acc (41542%num) store=LoCircuit.LoCircuit.fit (TE.vtyp (41788%num) te) (Store.acc (41788%num) store)) in E41542. rewrite T41788 in E41542.
 have E41543:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41543%num) (41542%num) 1 ltac:(apply CSRSretActiveBindings.CSRSretActiveBindings.pending;unfold CSRSretActiveBindings.CSRSretActiveBindings.statements;do 5 right;left;reflexivity) T41543.
 by rewrite E41543 E41542 E41788 E41813 E41812 E41814 FU Word FlushWord.
Qed.
Print Assumptions actual_active.
End CSRSretActiveSignal.
