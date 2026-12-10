From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLSUMisalignmentStable IBF101ProtocolBindings DUTMemoryArbiterHandshake UIntComparisonZero.
Module IBF101ProtocolSemantics.
Module B:=IBF101ProtocolBindings.IBF101ProtocolBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition eqU:=UIntComparisonZero.UIntComparisonZero.equal_unsigned.
Lemma eqU_bit_false bit:eqU [::bit] [::false] = ~~bit.
Proof. by case:bit. Qed.
Definition idle_or_extra store:=eqU(Store.acc 51294%num store)[::false;false] ||eqU(Store.acc 51294%num store)[::true;false].
Definition offset_six store:=eqU(Store.acc 51406%num store)[::false;true;true].
Definition ordinary32 store:=eqU(Store.acc 51324%num store)[::false].
Definition bit2 store:=lsb(extract 2 2(Store.acc 46500%num store)).
Definition bit3 store:=lsb(extract 3 3(Store.acc 46500%num store)).
Definition dangerous_input store:=idle_or_extra store &&(offset_six store &&ordinary32 store && ~~bit2 store)&&lsb(Store.acc 46570%num store).
(* Exclude only the actual offset6/32bit/nonsequential metadata corner;
   reset is an exact original assertion-enable mask. No flush signal occurs. *)
Definition protocol store:=lsb(Store.acc 46571%num store)|| ~~dangerous_input store ||bit3 store.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.member_pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply B.field_type;cbn[B.fields List.In];tauto.
Section Equations.
Context(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(phase:LoFormalExpr.LoFormalExpr.formal_phase)(types:TE.env)(store:Store.t).
Hypothesis Types:forall id typ,List.In(id,typ)B.fields ->TE.vtyp id types=typ.
Hypothesis Nodes:forall sink body,List.In(@Snode VarOrder.T sink body)B.statements ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]types store sink body.
Theorem actual_control_values:
 Store.acc 51469%num store=[::dangerous_input store && ~~bit3 store] /\
 Store.acc 51279%num store=[:: ~~(dangerous_input store && ~~bit3 store)] /\
 Store.acc 51280%num store=[:: ~~lsb(Store.acc 46571%num store)].
Proof.
 have N51491:=Nodes 51491%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51406%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51491]:=P.node_legacy choices phase[::]_ _ 51491%num _ N51491(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51491. cbn[LoFirrtl.type_of_fexpr]in E51491.
 rewrite(Types 51406%num(Fuint 3)ltac:(cbn[B.fields List.In];tauto))in E51491.
 change(Store.acc 51491%num store=[::eqU(Store.acc 51406%num store)[:: false; true; true]])in E51491.
 have N51490:=Nodes 51490%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51324%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51490]:=P.node_legacy choices phase[::]_ _ 51490%num _ N51490(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51490. cbn[LoFirrtl.type_of_fexpr]in E51490.
 rewrite(Types 51324%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51490.
 change(Store.acc 51490%num store=[::eqU(Store.acc 51324%num store)[:: false]])in E51490.
 have N51488:=Nodes 51488%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51491%num)) (@Eref VarOrder.T (51490%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51488]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 51488%num 51491%num 51490%num ltac:(apply Types;cbn[B.fields List.In];tauto)ltac:(apply Types;cbn[B.fields List.In];tauto)N51488.
 rewrite E51491 E51490 in E51488.
 change(Store.acc 51488%num store=[::(eqU(Store.acc 51406%num store)[:: false; true; true] && eqU(Store.acc 51324%num store)[:: false])])in E51488.
 have N51489:=Nodes 51489%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (46500%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51489]:=P.node_legacy choices phase[::]_ _ 51489%num _ N51489(erefl true).
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary P.value_ref in E51489.
 change(Store.acc 51489%num store=C.fit(Fuint 1)(extract 2 2(Store.acc 46500%num store)))in E51489.
 rewrite DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one in E51489.
 change(Store.acc 51489%num store=[::lsb(extract 2 2(Store.acc 46500%num store))])in E51489.
 have N51487:=Nodes 51487%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51489%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51487]:=P.node_legacy choices phase[::]_ _ 51487%num _ N51487(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51487. cbn[LoFirrtl.type_of_fexpr]in E51487.
 rewrite(Types 51489%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51487.
 rewrite E51489 in E51487.
 change(Store.acc 51487%num store=[::eqU [::lsb(extract 2 2(Store.acc 46500%num store))] [::false]])in E51487.
 have BitEquality:eqU [::lsb(extract 2 2(Store.acc 46500%num store))] [::false] = ~~lsb(extract 2 2(Store.acc 46500%num store)).
 { by case:(lsb(extract 2 2(Store.acc 46500%num store))). }
 rewrite BitEquality in E51487.
 have N51400:=Nodes 51400%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51488%num)) (@Eref VarOrder.T (51487%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51400]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 51400%num 51488%num 51487%num ltac:(apply Types;cbn[B.fields List.In];tauto)ltac:(apply Types;cbn[B.fields List.In];tauto)N51400.
 rewrite E51488 E51487 in E51400.
 change(Store.acc 51400%num store=[::((eqU(Store.acc 51406%num store)[:: false; true; true] && eqU(Store.acc 51324%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 46500%num store))))])in E51400.
 have N51460:=Nodes 51460%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (46500%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51460]:=P.node_legacy choices phase[::]_ _ 51460%num _ N51460(erefl true).
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary P.value_ref in E51460.
 change(Store.acc 51460%num store=C.fit(Fuint 1)(extract 3 3(Store.acc 46500%num store)))in E51460.
 rewrite DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one in E51460.
 change(Store.acc 51460%num store=[::lsb(extract 3 3(Store.acc 46500%num store))])in E51460.
 have N51482:=Nodes 51482%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51482]:=P.node_legacy choices phase[::]_ _ 51482%num _ N51482(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51482. cbn[LoFirrtl.type_of_fexpr]in E51482.
 rewrite(Types 51294%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))in E51482.
 change(Store.acc 51482%num store=[::eqU(Store.acc 51294%num store)[:: false; false]])in E51482.
 have N51481:=Nodes 51481%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51294%num)) (@Econst VarOrder.T (Fuint 2) [:: true; false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51481]:=P.node_legacy choices phase[::]_ _ 51481%num _ N51481(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51481. cbn[LoFirrtl.type_of_fexpr]in E51481.
 rewrite(Types 51294%num(Fuint 2)ltac:(cbn[B.fields List.In];tauto))in E51481.
 change(Store.acc 51481%num store=[::eqU(Store.acc 51294%num store)[:: true; false]])in E51481.
 have N51480:=Nodes 51480%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (51482%num)) (@Eref VarOrder.T (51481%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51480]:=P.node_legacy choices phase[::]_ _ 51480%num _ N51480(erefl true).
 rewrite value_binary !P.value_ref in E51480. cbn[LoFirrtl.type_of_fexpr]in E51480.
 rewrite(Types 51482%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))(Types 51481%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51480.
 rewrite E51482 E51481 in E51480.
 change(Store.acc 51480%num store=[::(eqU(Store.acc 51294%num store)[:: false; false] || eqU(Store.acc 51294%num store)[:: true; false])])in E51480.
 have N51479:=Nodes 51479%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51480%num)) (@Eref VarOrder.T (51400%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51479]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 51479%num 51480%num 51400%num ltac:(apply Types;cbn[B.fields List.In];tauto)ltac:(apply Types;cbn[B.fields List.In];tauto)N51479.
 rewrite E51480 E51400 in E51479.
 change(Store.acc 51479%num store=[::((eqU(Store.acc 51294%num store)[:: false; false] || eqU(Store.acc 51294%num store)[:: true; false]) && ((eqU(Store.acc 51406%num store)[:: false; true; true] && eqU(Store.acc 51324%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 46500%num store)))))])in E51479.
 have N51478:=Nodes 51478%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51479%num)) (@Eref VarOrder.T (46570%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51478]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 51478%num 51479%num 46570%num ltac:(apply Types;cbn[B.fields List.In];tauto)ltac:(apply Types;cbn[B.fields List.In];tauto)N51478.
 rewrite E51479 in E51478.
 change(Store.acc 51478%num store=[::(((eqU(Store.acc 51294%num store)[:: false; false] || eqU(Store.acc 51294%num store)[:: true; false]) && ((eqU(Store.acc 51406%num store)[:: false; true; true] && eqU(Store.acc 51324%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 46500%num store))))) && lsb(Store.acc 46570%num store))])in E51478.
 have N51477:=Nodes 51477%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51460%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51477]:=P.node_legacy choices phase[::]_ _ 51477%num _ N51477(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51477. cbn[LoFirrtl.type_of_fexpr]in E51477.
 rewrite(Types 51460%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51477.
 rewrite E51460 in E51477.
 change(Store.acc 51477%num store=[::eqU [::lsb(extract 3 3(Store.acc 46500%num store))] [::false]])in E51477.
 rewrite eqU_bit_false in E51477.
 have N51469:=Nodes 51469%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (51478%num)) (@Eref VarOrder.T (51477%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51469]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 51469%num 51478%num 51477%num ltac:(apply Types;cbn[B.fields List.In];tauto)ltac:(apply Types;cbn[B.fields List.In];tauto)N51469.
 rewrite E51478 E51477 in E51469.
 change(Store.acc 51469%num store=[::((((eqU(Store.acc 51294%num store)[:: false; false] || eqU(Store.acc 51294%num store)[:: true; false]) && ((eqU(Store.acc 51406%num store)[:: false; true; true] && eqU(Store.acc 51324%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 46500%num store))))) && lsb(Store.acc 46570%num store)) && (~~lsb(extract 3 3(Store.acc 46500%num store))))])in E51469.
 have N51279:=Nodes 51279%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51469%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51279]:=P.node_legacy choices phase[::]_ _ 51279%num _ N51279(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51279. cbn[LoFirrtl.type_of_fexpr]in E51279.
 rewrite(Types 51469%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51279.
 rewrite E51469 in E51279.
 change(Store.acc 51279%num store=[::eqU [::((((eqU(Store.acc 51294%num store)[:: false; false] || eqU(Store.acc 51294%num store)[:: true; false]) && ((eqU(Store.acc 51406%num store)[:: false; true; true] && eqU(Store.acc 51324%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 46500%num store))))) && lsb(Store.acc 46570%num store)) && (~~lsb(extract 3 3(Store.acc 46500%num store))))] [::false]])in E51279.
 rewrite eqU_bit_false in E51279.
 have N51468:=Nodes 51468%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T (46571%num))) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51468]:=P.node_legacy choices phase[::]_ _ 51468%num _ N51468(erefl true).
 change(Store.acc 51468%num store=C.fit(Fuint(sizeof_fgtyp(TE.vtyp 46571%num types)))(Store.acc 46571%num store))in E51468.
 rewrite(Types 46571%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51468.
 change(Store.acc 51468%num store=C.fit(Fuint 1)(Store.acc 46571%num store))in E51468.
 rewrite DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.fit_one in E51468.
 change(Store.acc 51468%num store=[::lsb(Store.acc 46571%num store)])in E51468.
 have N51280:=Nodes 51280%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (51468%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[B.statements List.In];tauto).
 have[_ E51280]:=P.node_legacy choices phase[::]_ _ 51280%num _ N51280(erefl true).
 rewrite value_binary P.value_ref P.value_literal in E51280. cbn[LoFirrtl.type_of_fexpr]in E51280.
 rewrite(Types 51468%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in E51280.
 rewrite E51468 in E51280.
 change(Store.acc 51280%num store=[::eqU [::lsb(Store.acc 46571%num store)] [::false]])in E51280.
 rewrite eqU_bit_false in E51280.
 split;first exact E51469. split;[exact E51279|exact E51280].
Qed.
Theorem actual_protocol_iff:
 protocol store=true <->(lsb(Store.acc 51280%num store)=true ->lsb(Store.acc 51279%num store)=true).
Proof.
 have[_[Predicate Enable]]:=actual_control_values.
 rewrite Predicate Enable. unfold protocol.
 case:(lsb(Store.acc 46571%num store));case:(dangerous_input store);case:(bit3 store);simpl;tauto.
Qed.
End Equations.
Theorem edge_protocol_iff {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 protocol(A.lane_store view)=true <->
 (lsb(Store.acc 51280%num(A.lane_store view))=true ->lsb(Store.acc 51279%num(A.lane_store view))=true).
Proof.
 apply(actual_protocol_iff choices phase(V.view_types view)(A.lane_store view)).
 - exact(B.field_type view).
 - move=>sink body Member. exact(V.view_nodes view sink body(B.member_pending _ Member)).
Qed.
End IBF101ProtocolSemantics.
Print Assumptions IBF101ProtocolSemantics.actual_control_values.
Print Assumptions IBF101ProtocolSemantics.actual_protocol_iff.
