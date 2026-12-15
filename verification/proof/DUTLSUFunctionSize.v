From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTLSUFunctionWidth DUTLSURequestSize.
Module DUTLSUFunctionSize.

Theorem idle_request_size {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (44938%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc (101%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 zext 1 (firrtl.LoCircuit.LoCircuit.fit(Fuint 2)(extract 1 0
 (firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (7966%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))))).
Proof.
 intro Idle.
 have FuncType:TE.vtyp (44954%num)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.wire_type.
   cbn [DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.wires List.In]; tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45253%num)
 (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (44954%num)))
 ltac:(apply DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.member_pending;
 cbn [DUTLSURequestSizeBindings.DUTLSURequestSizeBindings.statements List.In]; tauto).
 have [_ Value]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ Node Logic.eq_refl.
 rewrite MemoryQueueControlStep.MemoryQueueControlStep.value_unary in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite FuncType RFWriteCone.RFWriteCone.value_ref in Value.
 cbn [LoFirrtl.eunop_op] in Value.
 have [a [b [Word Size]]]:=DUTLSURequestSize.DUTLSURequestSize.actual_size_two_bits
 choices phase previous inputs states view.
 have Padding : Store.acc (101%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 zext 1 (Store.acc (45253%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word Size. reflexivity. }
 rewrite Padding Value (DUTLSUFunctionWidth.DUTLSUFunctionWidth.idle_function_is_ex_function view Idle).
 reflexivity.
Qed.
Print Assumptions idle_request_size.
End DUTLSUFunctionSize.
