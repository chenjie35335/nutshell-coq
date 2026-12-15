From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLSUMisalignmentBindings DUTLSUMisalignmentTypes DUTLSUMisalignmentStable OpcodeWordProjection MemoryReceiptActualRequestAlignment DUTMemoryReportWidthMap DUTLSURequestSize EffectiveWriteIntent DUTLSUIdleInputsBindings DUTMemoryRequestAddress.
Module DUTDoubleRequestAlignment.






Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.member_pending;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.statements List.In];tauto.
Ltac wiretype:=apply DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type;cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto.
Section Unaligned.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(write atomic:bool).
Hypothesis WriteWord:Store.acc 45519%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write].
Hypothesis SizeWord:Store.acc 45319%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true].
Hypothesis ValidWord:Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Hypothesis AtomicWord:Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::atomic].
Hypothesis Unaligned:(low 3(Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 3)=false.
Lemma value_45295:Store.acc 45295%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write].
Proof.
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { wiretype. }
 have T45519:TE.vtyp 45519%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45295%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45519%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T44959 ?T45519 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord  in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45301:Store.acc 45301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~write].
Proof.
 have T45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45301%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45295%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45295 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45295 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45300:Store.acc 45300%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~write].
Proof.
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { wiretype. }
 have T45301:TE.vtyp 45301%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45300%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45301%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T44959 ?T45301 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45301 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45294:Store.acc 45294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::atomic].
Proof.
 have T44941:TE.vtyp 44941%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { wiretype. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45294%num (@Eref VarOrder.T (44941%num)) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T44941 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45299:Store.acc 45299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~atomic].
Proof.
 have T45294:TE.vtyp 45294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45299%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45294%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45294 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45294 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45297:Store.acc 45297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~write && ~~atomic].
Proof.
 have T45300:TE.vtyp 45300%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45299:TE.vtyp 45299%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45297%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45300%num)) (@Eref VarOrder.T (45299%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45300 ?T45299 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45300 ?value_45299 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45318:Store.acc 45318%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45318%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (45319%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45319 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord  in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45311:Store.acc 45311%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45318:TE.vtyp 45318%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45311%num (@Emux VarOrder.T (@Eref VarOrder.T (45318%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45318 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45318 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45317:Store.acc 45317%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45317%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45319%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45319 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord  in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45310:Store.acc 45310%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45317:TE.vtyp 45317%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45316:TE.vtyp 45316%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45310%num (@Emux VarOrder.T (@Eref VarOrder.T (45317%num)) (@Eref VarOrder.T (45316%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45317 ?T45316 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45317 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45309:Store.acc 45309%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45311:TE.vtyp 45311%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45310:TE.vtyp 45310%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45309%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45311%num)) (@Eref VarOrder.T (45310%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45311 ?T45310 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45311 ?value_45310 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45315:Store.acc 45315%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45315%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (45319%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45319 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord  in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45308:Store.acc 45308%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45315:TE.vtyp 45315%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45314:TE.vtyp 45314%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45308%num (@Emux VarOrder.T (@Eref VarOrder.T (45315%num)) (@Eref VarOrder.T (45314%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45315 ?T45314 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45315 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45307:Store.acc 45307%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45309:TE.vtyp 45309%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45308:TE.vtyp 45308%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45307%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45309%num)) (@Eref VarOrder.T (45308%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45309 ?T45308 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45309 ?value_45308 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45313:Store.acc 45313%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 have T45319:TE.vtyp 45319%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_2;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_2 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45313%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (45319%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45319 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord  in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45320:Store.acc 45320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 3(Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have T44957:TE.vtyp 44957%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64. { wiretype. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45320%num (@Eprim_unop VarOrder.T (Uextr 2 0) (@Eref VarOrder.T (44957%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T44957 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord  in Value.
 cbn[LoFirrtl.eunop_op]in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low OpcodeWordProjection.OpcodeWordProjection.extract_low_full low_low in Value;last exact Logic.eq_refl. exact Value.
Qed.
Lemma value_45312:Store.acc 45312%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45320:TE.vtyp 45320%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_3;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_3 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45312%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45320%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45320 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45320 in Value.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp]in Value.
 rewrite ?size_low ?subnn ?zext0 in Value.
 change(Store.acc 45312%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::low 3(Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 3])in Value.
 rewrite Unaligned in Value. exact Value.
Qed.
Lemma value_45306:Store.acc 45306%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45313:TE.vtyp 45313%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45312:TE.vtyp 45312%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45306%num (@Emux VarOrder.T (@Eref VarOrder.T (45313%num)) (@Eref VarOrder.T (45312%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45313 ?T45312 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45313 ?value_45312 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45298:Store.acc 45298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45307:TE.vtyp 45307%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45306:TE.vtyp 45306%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45298%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45307%num)) (@Eref VarOrder.T (45306%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45307 ?T45306 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45307 ?value_45306 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45292:Store.acc 45292%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 have T45298:TE.vtyp 45298%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45292%num (@Eref VarOrder.T (45298%num)) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite T45298 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45298 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45296:Store.acc 45296%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 have T45292:TE.vtyp 45292%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45296%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45292 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45292 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45248:Store.acc 45248%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~write && ~~atomic].
Proof.
 have T45297:TE.vtyp 45297%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45296:TE.vtyp 45296%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45248%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45297%num)) (@Eref VarOrder.T (45296%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45297 ?T45296 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45297 ?value_45296 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45293:Store.acc 45293%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write || atomic].
Proof.
 have T45295:TE.vtyp 45295%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45294:TE.vtyp 45294%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45293%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45295%num)) (@Eref VarOrder.T (45294%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45295 ?T45294 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45295 ?value_45294 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45291:Store.acc 45291%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write || atomic].
Proof.
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { wiretype. }
 have T45293:TE.vtyp 45293%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45291%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45293%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T44959 ?T45293 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45293 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45290:Store.acc 45290%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 have T45292:TE.vtyp 45292%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45290%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45292%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45292 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45292 in Value.
 destruct write,atomic;exact Value.
Qed.
Lemma value_45247:Store.acc 45247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::write || atomic].
Proof.
 have T45291:TE.vtyp 45291%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have T45290:TE.vtyp 45290%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1. { apply DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.node_type_1;cbn[DUTLSUMisalignmentTypes.DUTLSUMisalignmentTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45247%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45291%num)) (@Eref VarOrder.T (45290%num))) ltac:(member).
 have[_Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Node Logic.eq_refl.
 rewrite ?DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ?value_binary ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite ?T45291 ?T45290 in Value.
 rewrite ?WriteWord ?SizeWord ?ValidWord ?AtomicWord ?value_45291 ?value_45290 in Value.
 destruct write,atomic;exact Value.
Qed.
Theorem unaligned_double_flags_not_both_clear:
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->False.
Proof.
 move=>LoadClear StoreClear.
 have LoadAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44972%num 45248%num 1 ltac:(member)ltac:(wiretype).
 have StoreAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44971%num 45247%num 1 ltac:(member)ltac:(wiretype).
 rewrite LoadAlias value_45248 in LoadClear. rewrite StoreAlias value_45247 in StoreClear.
 destruct write,atomic;discriminate.
Qed.
End Unaligned.
Theorem actual_double_request_low3_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(capture_write:bool):
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width capture_write(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64 ->
 low 3(Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 3.
Proof.
 move=>Request Width.
 have[LoadClear StoreClear]:=DUTLSURequestProperties.DUTLSURequestProperties.request_implies_aligned view Request.
 have Valid:=MemoryReceiptActualRequestAlignment.MemoryReceiptActualRequestAlignment.actual_request_has_inner_valid view Request.
 have ValidAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44959%num 44958%num 1
 ltac:(apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto)ltac:(wiretype).
 have ValidSize:size(Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite ValidAlias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[valid ValidBits]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ ValidSize.
 have ValidWord:Store.acc 44959%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct valid;first exact ValidBits. rewrite ValidBits in Valid. discriminate Valid. }
 have AtomicAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44941%num 44940%num 1
 ltac:(apply DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.member_pending;cbn[DUTLSUIdleInputsBindings.DUTLSUIdleInputsBindings.statements List.In];tauto)ltac:(wiretype).
 have AtomicSize:size(Store.acc 44941%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite AtomicAlias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[atomic AtomicWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ AtomicSize.
 have WriteNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45519%num(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T 44954%num))ltac:(member).
 have[_WriteType WriteValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ WriteNode Logic.eq_refl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in WriteValue.
 cbn[LoFirrtl.type_of_fexpr]in WriteValue.
 rewrite(DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wire_type choices phase previous inputs states view 44954%num 7 ltac:(cbn[DUTLSUMisalignmentBindings.DUTLSUMisalignmentBindings.wires List.In];tauto))in WriteValue.
 cbn[LoFirrtl.eunop_op]in WriteValue.
 have WriteSize:size(Store.acc 45519%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite WriteValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[write WriteWord]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ WriteSize.
 have[a[b[Size2 Size3]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits choices phase previous inputs states view.
 have[WriteWidth ReadWidth]:=DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.actual_width_maps view a b Size3.
 have Double:Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true].
 { unfold DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width in Width.
   destruct capture_write;[rewrite WriteWidth in Width|rewrite ReadWidth in Width];destruct a,b;try discriminate Width;exact Size2. }
 have SizeNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45319%num(@Eprim_unop VarOrder.T(Uextr 1 0)(@Eref VarOrder.T 44954%num))ltac:(member).
 have SourceNode:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45253%num(@Eprim_unop VarOrder.T(Uextr 1 0)(@Eref VarOrder.T 44954%num))
 ltac:(apply DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.member_pending;cbn[DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.statements List.In];tauto).
 have[_SizeType SizeValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ SizeNode Logic.eq_refl.
 have[_SourceType SourceValue]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ SourceNode Logic.eq_refl.
 have SizeEqual:Store.acc 45319%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by congruence.
 have SizeWord:Store.acc 45319%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true] by rewrite SizeEqual Double.
 case Aligned:(low 3(Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view))==zeros 3);first by move/eqP:Aligned.
 exfalso. exact(unaligned_double_flags_not_both_clear view write atomic WriteWord SizeWord ValidWord AtomicWord Aligned LoadClear StoreClear).
Qed.
End DUTDoubleRequestAlignment.
Print Assumptions DUTDoubleRequestAlignment.actual_double_request_low3_zero.
