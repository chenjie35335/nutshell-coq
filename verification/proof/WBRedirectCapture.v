From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require WBRedirectBindings ActualRegisterLane ActualFlatEdgeView ALUWritebackPipelineContracts.
Module WBRedirectCapture.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma control_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) WBRedirectBindings.WBRedirectBindings.control_frontier -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 move=> Member.
 have Initial := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ WBRedirectBindings.WBRedirectBindings.control_initial_types Member.
 have Full := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ WBRedirectBindings.WBRedirectBindings.control_node_frame Member.
 cbn [fst snd] in Initial,Full. move/eqP: Initial => Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier (Fuint width) Initial Full).
Qed.
Lemma capture_redirect {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = false ->
 Store.acc (7556%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41699%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enable.
 have RegisterType : TE.vtyp (7556%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by apply control_type;cbn[WBRedirectBindings.WBRedirectBindings.control_frontier List.In];tauto.
 have SourceType : TE.vtyp (8312%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by apply control_type;cbn[WBRedirectBindings.WBRedirectBindings.control_frontier List.In];tauto.
 have Node : List.In (@Snode VarOrder.T (7555%num) (@Emux VarOrder.T (@Eref VarOrder.T (8256%num))
 (@Eref VarOrder.T (8312%num)) (@Eref VarOrder.T (7556%num)))) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBRedirectBindings.WBRedirectBindings.control_equation_pending. cbn[WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In];tauto. }
 have Next := ActualRegisterLane.ActualRegisterLane.lane_enabled_capture view (7556%num) 1 (1298%num) (7555%num) (8256%num) (8312%num)
 WBRedirectBindings.WBRedirectBindings.redirect_decl_prefix WBRedirectBindings.WBRedirectBindings.redirect_decl_suffix WBRedirectBindings.WBRedirectBindings.redirect_drive_prefix WBRedirectBindings.WBRedirectBindings.redirect_drive_suffix
 WBRedirectBindings.WBRedirectBindings.redirect_decl_split WBRedirectBindings.WBRedirectBindings.redirect_drive_split WBRedirectBindings.WBRedirectBindings.redirect_reg_member WBRedirectBindings.WBRedirectBindings.redirect_decl_before WBRedirectBindings.WBRedirectBindings.redirect_decl_after WBRedirectBindings.WBRedirectBindings.redirect_drive_after
 Node RegisterType SourceType Enable.
 have Source : Store.acc (8312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (41699%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) by apply ActualRegisterLane.ActualRegisterLane.lane_reference_connection;[apply WBRedirectBindings.WBRedirectBindings.control_equation_pending;cbn[WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In];tauto|exact SourceType].
 by rewrite Next Source ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Theorem captured_redirect choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=false ->
 Store.acc 41699%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::true] ->
 Store.acc 7915%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
Proof.
 move=>Capture Redirect.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry after 7556%num 1 1298%num WBRedirectBindings.WBRedirectBindings.redirect_decl_prefix WBRedirectBindings.WBRedirectBindings.redirect_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)WBRedirectBindings.WBRedirectBindings.redirect_decl_split WBRedirectBindings.WBRedirectBindings.redirect_decl_after WBRedirectBindings.WBRedirectBindings.redirect_pending_frame.
 have Next:=capture_redirect before Capture.
 have T7915:=control_type after 7915%num 1 ltac:(cbn[WBRedirectBindings.WBRedirectBindings.control_frontier List.In];tauto).
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after 7915%num 7556%num 1 ltac:(apply WBRedirectBindings.WBRedirectBindings.control_equation_pending;cbn[WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In];tauto)T7915.
 by rewrite Output Carry Next Redirect.
Qed.
Print Assumptions capture_redirect.
Print Assumptions captured_redirect.
End WBRedirectCapture.
