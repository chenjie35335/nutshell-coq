From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortDivider.
(* Carry the original divider capture proof over the new gate identifiers.
   Port and register types are obtained from the current edge. *)
Module MDUDividerRegister44505.
Definition dp:=take 18659 lo_module_0_stmts.
Definition ds:=drop 18660 lo_module_0_stmts.
Definition cp:=take 19038 lo_module_0_stmts.
Definition cs:=drop 19039 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 79708%num (Fuint 1) 79597%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18659=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18659<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 19038=@Sfcnct VarOrder.T 79708%num(@Eref VarOrder.T 79707%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:19038<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 79708%num(@Eref VarOrder.T 79707%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:79708%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79708%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79708%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 79708%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 79708%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79708%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 79707%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 79708%num (Fuint 1) 79597%num dp ds cp cs 79707%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 79708%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 79707%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 79708%num (Fuint 1) 79597%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUDividerRegister44505.
Module MDUDividerRegister44503.
Definition dp:=take 18664 lo_module_0_stmts.
Definition ds:=drop 18665 lo_module_0_stmts.
Definition cp:=take 19039 lo_module_0_stmts.
Definition cs:=drop 19040 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 79706%num (Fuint 1) 79597%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18664=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18664<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 19039=@Sfcnct VarOrder.T 79706%num(@Eref VarOrder.T 79705%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:19039<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 79706%num(@Eref VarOrder.T 79705%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:79706%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79706%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79706%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 79706%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 79706%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79706%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 79705%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 79706%num (Fuint 1) 79597%num dp ds cp cs 79705%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 79706%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 79705%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 79706%num (Fuint 1) 79597%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUDividerRegister44503.
Module MDUDividerRegister44501.
Definition dp:=take 18666 lo_module_0_stmts.
Definition ds:=drop 18667 lo_module_0_stmts.
Definition cp:=take 19040 lo_module_0_stmts.
Definition cs:=drop 19041 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 79704%num (Fuint 64) 79597%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18666=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18666<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 19040=@Sfcnct VarOrder.T 79704%num(@Eref VarOrder.T 79703%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:19040<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 79704%num(@Eref VarOrder.T 79703%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:79704%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79704%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79704%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 79704%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 79704%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79704%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 79703%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 79704%num (Fuint 64) 79597%num dp ds cp cs 79703%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 79704%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 79703%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 79704%num (Fuint 64) 79597%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUDividerRegister44501.
Module MDUDividerRegister44499.
Definition dp:=take 18669 lo_module_0_stmts.
Definition ds:=drop 18670 lo_module_0_stmts.
Definition cp:=take 19041 lo_module_0_stmts.
Definition cs:=drop 19042 lo_module_0_stmts.
Definition reg:=MDURegisterTransport.inactive_register 79702%num (Fuint 65) 79597%num.
Lemma declaration_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 18669=@Sreg VarOrder.T reg.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_bound:18669<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration:lo_module_0_stmts=dp++@Sreg VarOrder.T reg::ds.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ declaration_bound)declaration_nth. reflexivity. Qed.
Lemma connection_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 19041=@Sfcnct VarOrder.T 79702%num(@Eref VarOrder.T 79701%num).
Proof. vm_compute. reflexivity. Qed.
Lemma connection_bound:19041<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma connection:lo_module_0_stmts=cp++@Sfcnct VarOrder.T 79702%num(@Eref VarOrder.T 79701%num)::cs.
Proof. rewrite(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ connection_bound)connection_nth. reflexivity. Qed.
Lemma member:79702%num \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma before:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79702%num)dp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma after:all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 79702%num)ds=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail:all(TLBRegisterProjection.register_outside 79702%num)cs=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 79702%num)nut_pending=true.
Proof. exact (mul_frame _ member). Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.pending dp ds cp cs.
Theorem actual_next {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79702%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79701%num(ActualRegisterLane.lane_store view)).
Proof. exact(MDURegisterTransport.reference_next view 79702%num (Fuint 65) 79597%num dp ds cp cs 79701%num declaration connection member before after tail). Qed.
Theorem actual_current choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 79702%num(ActualRegisterLane.lane_store v1)=
 LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 79701%num(ActualRegisterLane.lane_store v0)).
Proof.
 rewrite(MDURegisterTransport.current_carry v1 79702%num (Fuint 65) 79597%num dp ds (ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.view_root v0)declaration after pending_frame).
 exact(actual_next v0).
Qed.
End MDUDividerRegister44499.
Module MDUDividerCaptureBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18645;lo_module_0_stmt_18649;lo_module_0_stmt_18650;lo_module_0_stmt_18651;lo_module_0_stmt_18652;lo_module_0_stmt_18653;lo_module_0_stmt_18654;lo_module_0_stmt_18655;lo_module_0_stmt_18656;lo_module_0_stmt_18657;lo_module_0_stmt_18658;lo_module_0_stmt_18660;lo_module_0_stmt_18661;lo_module_0_stmt_18662;lo_module_0_stmt_18663;lo_module_0_stmt_18665;lo_module_0_stmt_18667;lo_module_0_stmt_18668;lo_module_0_stmt_18670].
Definition positions:seq nat:=[::18645;18649;18650;18651;18652;18653;18654;18655;18656;18657;18658;18660;18661;18662;18663;18665;18667;18668;18670].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
End MDUDividerCaptureBindings.
Module MDUDividerPortBindings.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19044;lo_module_0_stmt_19045;lo_module_0_stmt_19046;lo_module_0_stmt_19047;lo_module_0_stmt_19048;lo_module_0_stmt_19084;lo_module_0_stmt_19085;lo_module_0_stmt_19086;lo_module_0_stmt_19087;lo_module_0_stmt_19088;lo_module_0_stmt_19089;lo_module_0_stmt_19090;lo_module_0_stmt_19091;lo_module_0_stmt_19092;lo_module_0_stmt_19093;lo_module_0_stmt_19094;lo_module_0_stmt_19095;lo_module_0_stmt_19096;lo_module_0_stmt_19097;lo_module_0_stmt_19098;lo_module_0_stmt_19099;lo_module_0_stmt_19100;lo_module_0_stmt_19101].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19044;lo_module_0_stmt_19045;lo_module_0_stmt_19046;lo_module_0_stmt_19047;lo_module_0_stmt_19048;lo_module_0_stmt_19084;lo_module_0_stmt_19085;lo_module_0_stmt_19086;lo_module_0_stmt_19087;lo_module_0_stmt_19088;lo_module_0_stmt_19089;lo_module_0_stmt_19090;lo_module_0_stmt_19091;lo_module_0_stmt_19092;lo_module_0_stmt_19093;lo_module_0_stmt_19094;lo_module_0_stmt_19095;lo_module_0_stmt_19096;lo_module_0_stmt_19097;lo_module_0_stmt_19098;lo_module_0_stmt_19099;lo_module_0_stmt_19100;lo_module_0_stmt_19101;lo_module_0_stmt_19152;lo_module_0_stmt_19153;lo_module_0_stmt_19154].
Definition positions:seq nat:=[::19044;19045;19046;19047;19048;19084;19085;19086;19087;19088;19089;19090;19091;19092;19093;19094;19095;19096;19097;19098;19099;19100;19101;19152;19153;19154].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
End MDUDividerPortBindings.
Module MDUDividerCaptureFields.

Definition fields:seq(VarOrder.T*fgtyp):=[::(79593%num,Fuint 64);(79591%num,Fuint 64);(79589%num,Fuint 1);(79708%num,Fuint 1);(79706%num,Fuint 1);(79704%num,Fuint 64);(79702%num,Fuint 65)].
Definition targets:seq(VarOrder.T*fgtyp):=[::(80082%num,Fuint 1);(80078%num,Fuint 1);(80077%num,Fuint 64);(80075%num,Fuint 65);(79707%num,Fuint 1);(79705%num,Fuint 1);(79703%num,Fuint 64);(79701%num,Fuint 65)].
Lemma initial_types : all DUTALUBitwise64WireTypes.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type_base {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) fields ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [DUTALUBitwise64WireTypes.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma nodes_certificate:all(fun st=>match st with Snode _ _=>true|_=>false end)MDUDividerCaptureBindings.statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma target_certificate:all(fun field=>TypeFlowCertificates.check_type_targets[::field.1]field.2
 (TypeFlowCertificates.propagate_node_types MDUDividerCaptureBindings.statements(TypeFlowCertificates.frontier_type_table fields)))targets=true.
Proof. vm_compute. reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma field_type id typ:List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.view_types view)=typ.
Proof.
 exact (field_type_base view _ _). Qed.
Lemma equation sink body:List.In(@Snode VarOrder.T sink body)MDUDividerCaptureBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)sink body.
Proof. move=>Member. exact(ActualFlatEdgeView.view_nodes view _ _(MDUDividerCaptureBindings.pending _ Member)). Qed.
Lemma target_type id typ:List.In(id,typ)targets ->TE.vtyp id(ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member.
 have Frontiers:TypeFlowCertificates.frontier_type_facts(ActualFlatEdgeView.view_types view)fields.
 { apply List.Forall_forall. move=>[identifier declared]In. exact(field_type _ _ In). }
 have Equations:List.Forall(TypeFlowCertificates.type_node_equation(ActualFlatEdgeView.view_types view))MDUDividerCaptureBindings.statements.
 { apply List.Forall_forall. move=>st In.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ nodes_certificate In.
   destruct st;try discriminate Tag. exact(proj1(equation _ _ In)). }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ target_certificate Member.
 exact(TypeFlowCertificates.checked_type_targets_sound fields MDUDividerCaptureBindings.statements[::id]typ(ActualFlatEdgeView.view_types view)Frontiers Equations Check id(or_introl Logic.eq_refl)).
Qed.
Lemma capture_mux sink reg source width:
 List.In(reg,Fuint width)fields ->List.In(source,Fuint width)targets ->
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T 79726%num)(@Eref VarOrder.T source)(@Eref VarOrder.T reg)))MDUDividerCaptureBindings.statements ->
 Store.acc sink(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint width)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store view))then Store.acc reg(ActualRegisterLane.lane_store view)else Store.acc source(ActualRegisterLane.lane_store view)).
Proof.
 move=>Reg Source Member.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _(equation sink _ Member)Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(field_type _ _ Reg)(target_type _ _ Source)maxnn Nat.max_id subnn !zext0 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 case(is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store view)))in Value|-*;exact Value.
Qed.
Theorem next_fields:
 Store.acc 79708%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store view))then Store.acc 79708%num(ActualRegisterLane.lane_store view)else Store.acc 80082%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 79706%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store view))then Store.acc 79706%num(ActualRegisterLane.lane_store view)else Store.acc 80078%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 79704%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 64)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store view))then Store.acc 79704%num(ActualRegisterLane.lane_store view)else Store.acc 80077%num(ActualRegisterLane.lane_store view)) /\
 Store.acc 79702%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state view))=LoCircuit.LoCircuit.fit(Fuint 65)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store view))then Store.acc 79702%num(ActualRegisterLane.lane_store view)else Store.acc 80075%num(ActualRegisterLane.lane_store view)).
Proof.
 have ASign:=capture_mux 79707%num 79708%num 80082%num 1 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto).
 have QSign:=capture_mux 79705%num 79706%num 80078%num 1 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto).
 have Divisor:=capture_mux 79703%num 79704%num 80077%num 64 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto).
 have Dividend:=capture_mux 79701%num 79702%num 80075%num 65 ltac:(cbn[fields List.In];tauto)ltac:(cbn[targets List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto).
 rewrite(MDUDividerRegister44505.actual_next view)ASign
 (MDUDividerRegister44503.actual_next view)QSign
 (MDUDividerRegister44501.actual_next view)Divisor
 (MDUDividerRegister44499.actual_next view)Dividend !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 repeat split;reflexivity.
Qed.
End Actual.
Theorem current_fields choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 79708%num(ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store before))then Store.acc 79708%num(ActualRegisterLane.lane_store before)else Store.acc 80082%num(ActualRegisterLane.lane_store before)) /\
 Store.acc 79706%num(ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 1)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store before))then Store.acc 79706%num(ActualRegisterLane.lane_store before)else Store.acc 80078%num(ActualRegisterLane.lane_store before)) /\
 Store.acc 79704%num(ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store before))then Store.acc 79704%num(ActualRegisterLane.lane_store before)else Store.acc 80077%num(ActualRegisterLane.lane_store before)) /\
 Store.acc 79702%num(ActualRegisterLane.lane_store after)=LoCircuit.LoCircuit.fit(Fuint 65)
 (if is_zero(Store.acc 79726%num(ActualRegisterLane.lane_store before))then Store.acc 79702%num(ActualRegisterLane.lane_store before)else Store.acc 80075%num(ActualRegisterLane.lane_store before)).
Proof.
 have Carry44505:Store.acc 79708%num(ActualRegisterLane.lane_store after)=Store.acc 79708%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44505.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44505.actual_next before). }
 have Carry44503:Store.acc 79706%num(ActualRegisterLane.lane_store after)=Store.acc 79706%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44503.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44503.actual_next before). }
 have Carry44501:Store.acc 79704%num(ActualRegisterLane.lane_store after)=Store.acc 79704%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44501.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44501.actual_next before). }
 have Carry44499:Store.acc 79702%num(ActualRegisterLane.lane_store after)=Store.acc 79702%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.view_state before)).
 { by rewrite(MDUDividerRegister44499.actual_current choices _ _ _ _ _ _ _ before after)-(MDUDividerRegister44499.actual_next before). }
 rewrite Carry44505 Carry44503 Carry44501 Carry44499. exact(next_fields before).
Qed.
End MDUDividerCaptureFields.
Module MDUDividerAbsoluteValue.

Lemma extended_negate word:
 size word= 64 ->low 64(LoFirrtl.subB_ext(zeros 1)word)=negB word.
Proof.
 move=>Width. rewrite /LoFirrtl.subB_ext size_zeros Width.
 change(low 64(subB(zext 64(zeros 1))(zext 1 word))=negB word).
 have LBound:64<=size(zext 64(zeros 1))by rewrite size_zext size_zeros.
 have RBound:64<=size(zext 1 word)by rewrite size_zext Width.
 rewrite(low_subB LBound RBound)zext_zero low_zeros.
 have Keep:low 64(zext 1 word)=word by rewrite -Width low_zext.
 by rewrite Keep -{1}Width sub0B.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma divisor_port_type:TE.vtyp 79591%num(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. apply MDUDividerCaptureFields.field_type. cbn[MDUDividerCaptureFields.fields List.In];tauto. Qed.
Theorem divisor_port_width:size(Store.acc 79591%num(ActualRegisterLane.lane_store view))= 64.
Proof.
 rewrite(ActualRegisterLane.lane_reference_connection view 79591%num 79590%num 64 ltac:(apply MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.statements List.In];tauto)divisor_port_type)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem negated_value:
 TE.vtyp 80084%num(ActualFlatEdgeView.view_types view)=Fuint 65 /\
 Store.acc 80084%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (LoFirrtl.subB_ext(zeros 1)(Store.acc 79591%num(ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80084%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 79591%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite divisor_port_type in Typ,Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 80083%num(ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 80083%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 80084%num(ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80083%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 80084%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 negated_value)in Typ,Value.
 change(Store.acc 80083%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 80084%num(ActualRegisterLane.lane_store view))-1)(Store.acc 80084%num(ActualRegisterLane.lane_store view))))in Value.
 have Width:size(Store.acc 80084%num(ActualRegisterLane.lane_store view))= 65 by rewrite(proj2 negated_value)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem absolute_value:
 Store.acc 80077%num(ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 80081%num(ActualRegisterLane.lane_store view))then Store.acc 79591%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79591%num(ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80077%num(@Emux VarOrder.T(@Eref VarOrder.T 80081%num)(@Eref VarOrder.T 80083%num)(@Eref VarOrder.T 79591%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)divisor_port_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 80077%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if ~~is_zero(Store.acc 80081%num(ActualRegisterLane.lane_store view))then zext 0(Store.acc 80083%num(ActualRegisterLane.lane_store view))else zext 0(Store.acc 79591%num(ActualRegisterLane.lane_store view))))in Value.
 rewrite !zext0 in Value. rewrite Value.
 case(is_zero(Store.acc 80081%num(ActualRegisterLane.lane_store view))).
 - exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ divisor_port_width).
 - rewrite(proj2 tail_value)(proj2 negated_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). exact(extended_negate _ divisor_port_width).
Qed.
Theorem absolute_width:size(Store.acc 80077%num(ActualRegisterLane.lane_store view))= 64.
Proof. rewrite absolute_value. case(is_zero(Store.acc 80081%num(ActualRegisterLane.lane_store view)));first exact divisor_port_width. by rewrite size_negB divisor_port_width. Qed.
Theorem absolute_zero:
 Store.acc 80077%num(ActualRegisterLane.lane_store view)=zeros 64 <->Store.acc 79591%num(ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 rewrite absolute_value. case(is_zero(Store.acc 80081%num(ActualRegisterLane.lane_store view)));first tauto.
 split.
 - move=>Zero. have Same:=f_equal negB Zero.
   by rewrite negB_involutive(elimT eqP(negB_zeros 64))in Same.
 - move=>Zero. by rewrite Zero(elimT eqP(negB_zeros 64)).
Qed.
End Actual.
End MDUDividerAbsoluteValue.
Module MDUDividerDividendAbsoluteValue.

Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma dividend_port_type:TE.vtyp 79593%num(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof. apply MDUDividerCaptureFields.field_type. cbn[MDUDividerCaptureFields.fields List.In];tauto. Qed.
Theorem dividend_port_width:size(Store.acc 79593%num(ActualRegisterLane.lane_store view))= 64.
Proof.
 rewrite(ActualRegisterLane.lane_reference_connection view 79593%num 79592%num 64 ltac:(apply MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.statements List.In];tauto)dividend_port_type)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem negated_value:
 TE.vtyp 80087%num(ActualFlatEdgeView.view_types view)=Fuint 65 /\
 Store.acc 80087%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 65)
 (LoFirrtl.subB_ext(zeros 1)(Store.acc 79593%num(ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80087%num(@Eprim_binop VarOrder.T Bsub(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T 79593%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Typ,Value.
 rewrite dividend_port_type in Typ,Value. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 exact(conj Typ Value).
Qed.
Theorem tail_value:
 TE.vtyp 80086%num(ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc 80086%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 80087%num(ActualRegisterLane.lane_store view))).
Proof.
 have[Typ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80086%num(@Eprim_unop VarOrder.T(Utail 1)(@Eref VarOrder.T 80087%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ,Value. rewrite(proj1 negated_value)in Typ,Value.
 change(Store.acc 80086%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low(size(Store.acc 80087%num(ActualRegisterLane.lane_store view))-1)(Store.acc 80087%num(ActualRegisterLane.lane_store view))))in Value.
 have Width:size(Store.acc 80087%num(ActualRegisterLane.lane_store view))= 65 by rewrite(proj2 negated_value)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite Width in Value. exact(conj Typ Value).
Qed.
Theorem absolute_value:
 Store.acc 80076%num(ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc 80082%num(ActualRegisterLane.lane_store view))then Store.acc 79593%num(ActualRegisterLane.lane_store view)
 else negB(Store.acc 79593%num(ActualRegisterLane.lane_store view)).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80076%num(@Emux VarOrder.T(@Eref VarOrder.T 80082%num)(@Eref VarOrder.T 80086%num)(@Eref VarOrder.T 79593%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(proj1 tail_value)dividend_port_type !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change(Store.acc 80076%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (if ~~is_zero(Store.acc 80082%num(ActualRegisterLane.lane_store view))then zext 0(Store.acc 80086%num(ActualRegisterLane.lane_store view))else zext 0(Store.acc 79593%num(ActualRegisterLane.lane_store view))))in Value.
 rewrite !zext0 in Value. rewrite Value.
 case(is_zero(Store.acc 80082%num(ActualRegisterLane.lane_store view))).
 - exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ dividend_port_width).
 - rewrite(proj2 tail_value)(proj2 negated_value)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
   !(low_low _ (leqnn 64))(low_low _ (Logic.eq_refl true:64<=65)). exact(MDUDividerAbsoluteValue.extended_negate _ dividend_port_width).
Qed.
Theorem absolute_width:size(Store.acc 80076%num(ActualRegisterLane.lane_store view))= 64.
Proof. rewrite absolute_value. case(is_zero(Store.acc 80082%num(ActualRegisterLane.lane_store view)));first exact dividend_port_width. by rewrite size_negB dividend_port_width. Qed.
Theorem absolute_zero:
 Store.acc 80076%num(ActualRegisterLane.lane_store view)=zeros 64 <->Store.acc 79593%num(ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 rewrite absolute_value. case(is_zero(Store.acc 80082%num(ActualRegisterLane.lane_store view)));first tauto.
 split.
 - move=>Zero. have Same:=f_equal negB Zero.
   by rewrite negB_involutive(elimT eqP(negB_zeros 64))in Same.
 - move=>Zero. by rewrite Zero(elimT eqP(negB_zeros 64)).
Qed.
Theorem absolute_type:TE.vtyp 80076%num(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 have[Typ _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80076%num(@Emux VarOrder.T(@Eref VarOrder.T 80082%num)(@Eref VarOrder.T 80086%num)(@Eref VarOrder.T 79593%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite(proj1 tail_value)dividend_port_type in Typ. exact Typ.
Qed.
Theorem twice_value:
 Store.acc 80075%num(ActualRegisterLane.lane_store view)=[::false]++Store.acc 80076%num(ActualRegisterLane.lane_store view).
Proof.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80075%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 80076%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite absolute_type NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. rewrite Value.
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_cat absolute_width.
Qed.
Theorem twice_width:size(Store.acc 80075%num(ActualRegisterLane.lane_store view))= 65.
Proof. by rewrite twice_value size_cat absolute_width. Qed.
Theorem twice_integer:
 to_Zpos(Store.acc 80075%num(ActualRegisterLane.lane_store view))=(2*to_Zpos(Store.acc 80076%num(ActualRegisterLane.lane_store view)))%Z.
Proof. rewrite twice_value to_Zpos_cat. change((0+to_Zpos(Store.acc 80076%num(ActualRegisterLane.lane_store view))*2)%Z=(2*to_Zpos(Store.acc 80076%num(ActualRegisterLane.lane_store view)))%Z). ring. Qed.
End Actual.

End MDUDividerDividendAbsoluteValue.
Module MDUDividerSignedCapture.

Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma source_sign port bitid signid:
 List.In(port,Fuint 64)MDUDividerCaptureFields.fields ->size(Store.acc port(ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T bitid(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T port)))MDUDividerCaptureBindings.statements ->
 List.In(@Snode VarOrder.T signid(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T bitid)(@Eref VarOrder.T 79589%num)))MDUDividerCaptureBindings.statements ->
 Store.acc 79589%num(ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc signid(ActualRegisterLane.lane_store view)=[::msb(Store.acc port(ActualRegisterLane.lane_store view))].
Proof.
 move=>Port Width Extract Member Signed.
 have PT:=MDUDividerCaptureFields.field_type view port(Fuint 64)Port.
 have ST:=MDUDividerCaptureFields.field_type view 79589%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto).
 have[BT BV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view _ _ Extract)Logic.eq_refl.
 change(TE.vtyp bitid(ActualFlatEdgeView.view_types view)=Fuint 1)in BT.
 change(Store.acc bitid(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(Store.acc port(ActualRegisterLane.lane_store view))))in BV.
 have ExtractMSB:=extract_msb(Store.acc port(ActualRegisterLane.lane_store view)). rewrite Width in ExtractMSB.
 have Bit:Store.acc bitid(ActualRegisterLane.lane_store view)=[::msb(Store.acc port(ActualRegisterLane.lane_store view))].
 { rewrite BV ExtractMSB. destruct(msb(Store.acc port(ActualRegisterLane.lane_store view)));reflexivity. }
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite BT ST !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Bit Signed in Value.
 destruct(msb(Store.acc port(ActualRegisterLane.lane_store view)));exact Value.
Qed.
End Actual.
End MDUDividerSignedCapture.
Module MDUDividerZeroSign.

Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18661;lo_module_0_stmt_18662;lo_module_0_stmt_18663].
Definition frontier bit:seq(VarOrder.T*(fgtyp*bits)):=[::(80082%num,(Fuint 1,[::bit]));(80081%num,(Fuint 1,[::false]));(79755%num,(Fuint 1,[::true]))].
Lemma certificate bit:ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 80078%num(Fuint 1)[::false](ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier bit)nodes)=true.
Proof. destruct bit;vm_compute;reflexivity. Qed.
Lemma tags:all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included:List.Forall(fun st=>List.In st MDUDividerCaptureBindings.statements)nodes.
Proof. unfold nodes. repeat(apply List.Forall_cons;[cbn[MDUDividerCaptureBindings.statements List.In];tauto|]). constructor. Qed.
End MDUDividerZeroSign.
Module MDUDividerSignedQuotientReceipt.

Definition nodes:=MDUDividerZeroSign.nodes.
Definition frontier(a b zero:bool):seq(VarOrder.T*(fgtyp*bits)):=
 [::(80082%num,(Fuint 1,[::a]));(80081%num,(Fuint 1,[::b]));(79755%num,(Fuint 1,[::zero]))].
Lemma certificate a b zero:
 ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target 80078%num(Fuint 1)[::(a!=b)&& ~~zero]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier a b zero)nodes)=true.
Proof. destruct a,b,zero;vm_compute;reflexivity. Qed.
Theorem divisor_zero_bit {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79755%num(ActualRegisterLane.lane_store view)=[::Store.acc 79591%num(ActualRegisterLane.lane_store view)==zeros 64].
Proof.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 79755%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 79591%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(MDUDividerAbsoluteValue.divisor_port_type view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc 79755%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 79591%num(ActualRegisterLane.lane_store view))(zeros 64)))in Value.
 unfold LoFirrtl.binop_bcmp in Value.
 rewrite(MDUDividerAbsoluteValue.divisor_port_width view)size_zeros maxnn subnn !zext0 in Value.
 have Width:size[::Store.acc 79591%num(ActualRegisterLane.lane_store view)==zeros 64]= 1 by reflexivity.
 by rewrite(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 1 _ Width)in Value.
Qed.
Theorem source_quotient_sign {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79589%num(ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 80078%num(ActualRegisterLane.lane_store view)=
 [::(msb(Store.acc 79593%num(ActualRegisterLane.lane_store view))!=msb(Store.acc 79591%num(ActualRegisterLane.lane_store view)))&&
 ~~(Store.acc 79591%num(ActualRegisterLane.lane_store view)==zeros 64)].
Proof.
 move=>Signed.
 have AV:=MDUDividerSignedCapture.source_sign view 79593%num 80088%num 80082%num ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto)
 (MDUDividerDividendAbsoluteValue.dividend_port_width view)
 ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)Signed.
 have BV:=MDUDividerSignedCapture.source_sign view 79591%num 80085%num 80081%num ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto)
 (MDUDividerAbsoluteValue.divisor_port_width view)
 ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)Signed.
 have AT:=MDUDividerCaptureFields.target_type view 80082%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.targets List.In];tauto).
 have[BitType _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80085%num(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T 79591%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 80085%num(ActualFlatEdgeView.view_types view)=Fuint 1)in BitType.
 have ST:=MDUDividerCaptureFields.field_type view 79589%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto).
 have[BT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80081%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 80085%num)(@Eref VarOrder.T 79589%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BT. rewrite BitType ST in BT.
 have[DT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 79755%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 79591%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 have DV:=divisor_zero_bit view.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)
 (frontier(msb(Store.acc 79593%num(ActualRegisterLane.lane_store view)))(msb(Store.acc 79591%num(ActualRegisterLane.lane_store view)))(Store.acc 79591%num(ActualRegisterLane.lane_store view)==zeros 64)).
 { constructor;first exact(conj AT AV). constructor;first exact(conj BT BV). constructor;first exact(conj DT DV). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MDUDividerZeroSign.tags Member.
   have Included:=(proj1(List.Forall_forall _ _)MDUDividerZeroSign.included)st Member.
   destruct st;try discriminate Tag. exact(MDUDividerCaptureFields.equation view _ _ Included). }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Front Equations(certificate _ _ _))).
Qed.
End MDUDividerSignedQuotientReceipt.
Print Assumptions MDUDividerSignedQuotientReceipt.source_quotient_sign.
Print Assumptions MDUDividerCaptureFields.current_fields.
