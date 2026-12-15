From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceArchitecturalPCBindings ReferenceComparisonArithmetic RFWriteCone.
Module ReferenceArchitecturalPCStep.







Definition reset_pc:bits:=zeros 31++[::true]++zeros 32.
Lemma reset_pc_width:size reset_pc=64.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids Store.acc.
Ltac pending:=apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statement_pending;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto.
Ltac field:=apply NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.field_type;cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto.
Theorem actual_pc {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(Store.acc 9699%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have TW:TE.vtyp 9700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by field.
 have Wire:=NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.reference view 9700%num 9699%num 64 ltac:(cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto)ltac:(cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14718%num(@Eref VarOrder.T 9700%num)ltac:(pending).
 have[_ Value]:=NutProof.ReferenceComparisonArithmetic.ReferenceComparisonArithmetic.uint_alias choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)14718%num 9700%num Node TW.
 by rewrite Value Wire NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low.
Qed.
(* This is the actual next-register equation. The selected next-PC node14581
   still needs ISA/control-flow semantics before proving PC correspondence. *)
Theorem actual_next {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 then low 64(Store.acc 14581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))else reset_pc.
Proof.
 have NExtract:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 10206%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 14581%num))ltac:(pending).
 have[TExtract Extract]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)10206%num _ NExtract(erefl true).
 change(TE.vtyp 10206%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in TExtract.
 change(Store.acc 10206%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 14581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Extract.
 have Wire:=NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.reference view 9850%num 10206%num 64 ltac:(cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.statements List.In];tauto)ltac:(cbn[NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.typed_fields List.In];tauto).
 have Hold:Store.acc 9850%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(Store.acc 14581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Wire Extract !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 64 _ (erefl true)) !low_low;reflexivity. }
 have NReset:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 9851%num(@Econst VarOrder.T(Fuint 64)reset_pc)ltac:(pending).
 have[TReset ResetValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)9851%num _ NReset(erefl true).
 change(TE.vtyp 9851%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in TReset.
 change(Store.acc 9851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=reset_pc)in ResetValue.
 have THold:TE.vtyp 9850%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by field.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 9699%num 64 8903%num NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_prefix NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_suffix NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.drive_prefix NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.drive_suffix NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.driver_body NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_split NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.drive_split NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.is_reg NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_before NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_after NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 9699%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(erefl true))in Value.
 have Word:=Some_inj Value. rewrite -Word in Next.
 unfold NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.driver_body in Next. rewrite RFWriteCone.RFWriteCone.value_mux in Next.
 cbn[LoFirrtl.type_of_fexpr]in Next. rewrite TReset THold !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Next.
 cbn[Nat.max Nat.sub]in Next. rewrite !zext0 in Next.
 case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite Reset in Next. change(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9850%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
   by rewrite Hold NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in Next.
 - rewrite Reset in Next. change(Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next.
   rewrite ResetValue (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 reset_pc reset_pc_width)in Next. exact Next.
Qed.
Theorem actual_pc_two_views choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))
 then low 64(Store.acc 14581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))else reset_pc.
Proof.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after 9699%num 64 8903%num NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_prefix NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_suffix(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_split NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.decl_after NutProof.ReferenceArchitecturalPCBindings.ReferenceArchitecturalPCBindings.pending_frame.
 rewrite(actual_pc after)Carry(actual_next before).
 case:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before))).
 - exact(low_low _ (leqnn 64)).
 - by rewrite -reset_pc_width low_size.
Qed.
Print Assumptions actual_pc.
Print Assumptions actual_next.
Print Assumptions actual_pc_two_views.
End ReferenceArchitecturalPCStep.
