From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView DUTLSURequestSizeBindings DUTMemoryRequestRouting RFWriteCone MemoryQueueControlStep DUTAdd64Cone.
Module DUTLSURequestSize.

Lemma two_bits (word:bits) : size word = 2 -> exists a b, word=[::a;b].
Proof. destruct word as [|a [|b [|c rest]]]; cbn; move=> Width; try discriminate. exists a,b. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.member_pending;
 cbn [DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.statements List.In];tauto.
Ltac wire_type := apply DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.wire_type;
 cbn [DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.wires List.In];tauto.
Theorem actual_size_two_bits choices phase previous inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists a b,
 Store.acc (45253%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::a;b] /\
 Store.acc (101%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::a;b;false].
Proof.
 have FuncType:TE.vtyp (44954%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by wire_type.
 have SizeType:TE.vtyp (44979%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by wire_type.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45253%num)
 (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44954%num))) ltac:(member).
 have [NodeType Value]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in NodeType. rewrite ?FuncType in NodeType. cbn in NodeType.
 rewrite MemoryQueueControlStep.MemoryQueueControlStep.value_unary in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite FuncType RFWriteCone.RFWriteCone.value_ref in Value.
 cbn [LoFirrtl.eunop_op] in Value.
 have Width:size (Store.acc (45253%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 2.
 { rewrite Value dut_fit_uint_low size_low. reflexivity. }
 have [a [b Word]]:=two_bits _ Width.
 have [word [Eval Sink]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view (44979%num)
 (@Eprim_unop VarOrder.T (Upad 3) (@Eref VarOrder.T (45253%num))) ltac:(member).
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T (Upad 3) (@Eref VarOrder.T (45253%num))) choices phase [::]
 (LoFormalExpr.LoFormalExpr.ConnectionBody (44979%num))
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Eval.
 rewrite MemoryQueueControlStep.MemoryQueueControlStep.value_unary in Eval.
 cbn [LoFirrtl.type_of_fexpr] in Eval.
 rewrite NodeType RFWriteCone.RFWriteCone.value_ref Word in Eval.
 cbn [LoFirrtl.eunop_op] in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal SizeType in Sink.
 exists a,b. split; first exact Word.
 rewrite (DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_101_source view) Sink.
 reflexivity.
Qed.
Print Assumptions actual_size_two_bits.
End DUTLSURequestSize.
