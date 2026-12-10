From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchPCResponseBindings FetchDataNoFault ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics.
Module FetchPCResponse.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field := apply FetchPCResponseBindings.FetchPCResponseBindings.field_type;cbn[FetchPCResponseBindings.FetchPCResponseBindings.typed_fields List.In];tauto.
Ltac pending := apply FetchPCResponseBindings.FetchPCResponseBindings.control_equation_pending;cbn[FetchPCResponseBindings.FetchPCResponseBindings.control_equation_statements List.In];tauto.
Theorem actual_pc {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46394%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 extract 38 0(extract 81 0(LoCircuit.LoCircuit.fit(Fuint 87)(Store.acc 5565%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have Clear:is_zero(Store.acc 5843%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite(FetchDataNoFault.FetchDataNoFault.actual_fault_false view).
 have Mux:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.inactive_mux view (460,28)5798%num 5843%num 5759%num 180%num 87 87(erefl _)(erefl true)ltac:(field)ltac:(field)(erefl 87)(erefl 87)Clear.
 have W179:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 179%num 5565%num 87 ltac:(pending)ltac:(field).
 have W180:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 180%num 179%num 87 ltac:(pending)ltac:(field).
 have W1333:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1333%num 5798%num 87 ltac:(pending)ltac:(field).
 have W1334:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1334%num 1333%num 87 ltac:(pending)ltac:(field).
 have [word[Eval Value]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 46589%num(@Eprim_unop VarOrder.T(Uextr 81 0)(@Eref VarOrder.T 1334%num))ltac:(pending).
 change(Some(extract 81 0(Store.acc 1334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=Some word)in Eval.
 inversion Eval;subst word.
 have T46589:TE.vtyp 46589%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 82 by field.
 rewrite T46589 in Value.
 have Width82:size(extract 81 0(Store.acc 1334%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=82 by exact(size_extract _ _ _).
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 82 _ Width82)in Value.
 have [T51588 Extract]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 51588%num 46589%num 38 0(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51588%num _ ltac:(pending)).
 have W46393:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46393%num 51588%num 39 ltac:(pending)ltac:(field).
 have W46394:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46394%num 46393%num 39 ltac:(pending)ltac:(field).
 rewrite W46394 W46393 Extract Value W1334 W1333 Mux W180 W179 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_extract _ _ _).
Qed.
Print Assumptions actual_pc.
End FetchPCResponse.
