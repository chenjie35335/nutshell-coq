From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView DUTMemoryReportRequestBindings DUTMemoryReportRequestTypes DUTMemoryRequestRouting DUTLSUOwnerIdle RFWriteCone LoExpressionFacts DUTAdd64Cone MemoryQueueStateCarry.
Module DUTMemoryReportRequestOwner.

Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma and_false {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink left right :
 List.In (@Snode VarOrder.T sink (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T left) (@Eref VarOrder.T right))) DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.statements ->
 TE.vtyp left (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 -> TE.vtyp right (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc left (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Member LeftType RightType Left.
 have Equation:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.member_pending _ Member).
 have [_ Value]:=RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LeftType RightType !RFWriteCone.RFWriteCone.value_ref Left in Value.
 cbn [LoFirrtl.ebinop_op] in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change (Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB [::false] (Store.acc right (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))))) in Value.
 rewrite DUTLSUOwnerIdle.DUTLSUOwnerIdle.fit_and_false in Value. exact Value.
Qed.
Theorem invalid_request_disables_capture {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (105%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] ->
 Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Invalid. split.
 - exact (and_false view (1852%num) (105%num) (1860%num)
 ltac:(cbn [DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.statements List.In];tauto)
 ltac:(apply DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wire_type;cbn [DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires List.In];tauto)
 ltac:(apply DUTMemoryReportRequestTypes.DUTMemoryReportRequestTypes.node_type;cbn [DUTMemoryReportRequestTypes.DUTMemoryReportRequestTypes.targets List.In];tauto) Invalid).
 - exact (and_false view (1835%num) (105%num) (1846%num)
 ltac:(cbn [DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.statements List.In];tauto)
 ltac:(apply DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wire_type;cbn [DUTMemoryReportRequestBindings.DUTMemoryReportRequestBindings.wires List.In];tauto)
 ltac:(apply DUTMemoryReportRequestTypes.DUTMemoryReportRequestTypes.node_type;cbn [DUTMemoryReportRequestTypes.DUTMemoryReportRequestTypes.targets List.In];tauto) Invalid).
Qed.
Theorem capture_has_request {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 (negb (is_zero (Store.acc (1835%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))) ||
 negb (is_zero (Store.acc (1852%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))))=true ->
 is_zero (Store.acc (105%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false.
Proof.
 move=> Capture.
 have Width:size (Store.acc (105%num) (firrtl.LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = 1.
 { rewrite (DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view) dut_fit_uint_low size_low. reflexivity. }
 have [bit Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Width.
 destruct bit; first (rewrite Word; reflexivity).
 have [Write Read]:=invalid_request_disables_capture view Word.
 rewrite Write Read in Capture. discriminate.
Qed.
Print Assumptions capture_has_request.
End DUTMemoryReportRequestOwner.
