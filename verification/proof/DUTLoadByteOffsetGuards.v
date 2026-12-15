From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings.
Module DUTLoadByteOffsetGuards.
Inductive offset:=Byte0|Byte1|Byte2|Byte3|Byte4|Byte5|Byte6|Byte7.
Definition code b:=match b with Byte0=>0|Byte1=>1|Byte2=>2|Byte3=>3|Byte4=>4|Byte5=>5|Byte6=>6|Byte7=>7 end.
Definition literal_width b:=match b with Byte0|Byte1=>1|Byte2|Byte3=>2|_=>3 end.
Definition guard b:VarOrder.T:=match b with Byte0=>45406%num|Byte1=>45404%num|Byte2=>45402%num|Byte3=>45400%num|Byte4=>45398%num|Byte5=>45396%num|Byte6=>45394%num|Byte7=>45392%num end.
Definition hit row selected:=if code row==code selected then[::true]else[::false].
Definition shifted b word:=zext(8*code b)(extract 63(8*code b)word).





Lemma exhaustive word:exists selected,low 3 word=from_nat 3(code selected).
Proof.
 have Width:=size_low 3 word.
 case Word:(low 3 word)=>[|a[|b[|c tail]]]in Width;try discriminate Width.
 destruct tail as[|d rest];last discriminate Width.
 rewrite ?Word.
 destruct a,b,c;
 first[exists Byte0;reflexivity|exists Byte1;reflexivity|exists Byte2;reflexivity|exists Byte3;reflexivity|exists Byte4;reflexivity|exists Byte5;reflexivity|exists Byte6;reflexivity|exists Byte7;reflexivity].
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Theorem actual_offset:
 TE.vtyp 45407%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\Store.acc 45407%num store=low 3(Store.acc 45244%num store).
Proof.
 have Member:List.In(@Snode VarOrder.T 45407%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 45244%num)))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements by member.
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 split;first exact WireType.
 change(Store.acc 45407%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(extract 2 0(Store.acc 45244%num store)))in Value.
 have Extract word:extract 2 0 word=low 3 word.
 { symmetry. exact(@low_as_extract 3 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Value;[exact Value|reflexivity].
Qed.
Theorem actual_guard row selected:
 low 3(Store.acc 45244%num store)=from_nat 3(code selected) ->
 Store.acc(guard row)store=hit row selected.
Proof.
 move=>Offset.
 have[SourceType Source]:=actual_offset.
 have Member:List.In(@Snode VarOrder.T(guard row)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(literal_width row))(from_nat(literal_width row)(code row)))(@Eref VarOrder.T 45407%num)))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements.
 { destruct row;unfold guard,literal_width,code;member. }
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Source Offset in Value.
 destruct row,selected;exact Value.
Qed.
Theorem actual_guard_cases:exists selected,
 low 3(Store.acc 45244%num store)=from_nat 3(code selected) /\
 forall row,Store.acc(guard row)store=hit row selected.
Proof.
 have[selected Offset]:=exhaustive(Store.acc 45244%num store).
 exists selected. split;first exact Offset. move=>row. exact(actual_guard row selected Offset).
Qed.
End Actual.
Print Assumptions actual_guard_cases.
End DUTLoadByteOffsetGuards.
