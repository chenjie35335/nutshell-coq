From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings.
Module DUTLoadFormatGuards.
Inductive kind:=SignedByte|SignedHalf|SignedWord|UnsignedByte|UnsignedHalf|UnsignedWord.
Definition code k:=match k with SignedByte=>0|SignedHalf=>1|SignedWord=>2|UnsignedByte=>4|UnsignedHalf=>5|UnsignedWord=>6 end.
Definition literal_width k:=match k with SignedByte|SignedHalf=>1|SignedWord=>2|_=>3 end.
Definition guard k:VarOrder.T:=match k with SignedByte=>45344%num|SignedHalf=>45342%num|SignedWord=>45340%num|UnsignedByte=>45338%num|UnsignedHalf=>45336%num|UnsignedWord=>45334%num end.
Definition hit row selected:=if code row==code selected then[::true]else[::false].





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_guard {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)row selected:
 Store.acc 44954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(code selected) ->
 Store.acc(guard row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=hit row selected.
Proof.
 move=>Function.
 have SourceType:TE.vtyp 44954%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.wire_type;unfold NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.wires;cbn[List.In];tauto. }
 have Member:List.In(@Snode VarOrder.T(guard row)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width row))(from_nat(literal_width row)(code row)))(@Eref VarOrder.T 44954%num)))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements.
 { destruct row;unfold guard,literal_width,code;unfold NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]). }
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Function in Value.
 destruct row,selected;exact Value.
Qed.
End DUTLoadFormatGuards.
