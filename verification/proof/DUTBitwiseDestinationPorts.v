From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTBitwiseDestinationPortsBindings DUTBitwiseDestinationValues.
Module DUTBitwiseDestinationPorts.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.control_equation_pending; cbn[DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.control_equation_statements List.In];tauto.
Theorem actual_ports {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 49904%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have T48459:TE.vtyp 48459%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.initial_48459.
 - exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.frame_48459. }
 have T46665:TE.vtyp 46665%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.initial_46665.
 - exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.frame_46665. }
 have T3343:TE.vtyp 3343%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.initial_3343.
 - exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.frame_3343. }
 have T48458:TE.vtyp 48458%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.initial_48458.
 - exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.frame_48458. }
 have T46664:TE.vtyp 46664%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.initial_46664.
 - exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.frame_46664. }
 have T3342:TE.vtyp 3342%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
 { apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.initial_3342.
 - exact DUTBitwiseDestinationPortsBindings.DUTBitwiseDestinationPortsBindings.frame_3342. }
 have E48459:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48459%num 49905%num 1 ltac:(member) T48459.
 have E46665:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46665%num 48459%num 1 ltac:(member) T46665.
 have E3343:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3343%num 46665%num 1 ltac:(member) T3343.
 have E48458:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 48458%num 49904%num 5 ltac:(member) T48458.
 have E46664:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46664%num 48458%num 5 ltac:(member) T46664.
 have E3342:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 3342%num 46664%num 5 ltac:(member) T3342.
 rewrite E3343 E46665 E48459 E3342 E46664 E48458 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split;reflexivity.
Qed.
Theorem capture_write_enable {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) f :
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.pattern(DUTBitwiseFunctionBindings.DUTBitwiseFunctionBindings.selected f)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))].
Proof.
 intros Ordinary Pattern.
 rewrite(proj1(actual_ports view))(DUTBitwiseDestinationValues.DUTBitwiseDestinationValues.actual_write_enable view f Ordinary Pattern).
 by destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions actual_ports.
Print Assumptions capture_write_enable.
End DUTBitwiseDestinationPorts.
