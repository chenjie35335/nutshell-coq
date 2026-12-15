From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts OriginalX0Assertion.
From NutProof Require WBRedirectCapture DUTTrapRedirect ALUPredictionAgreement EffectiveWriteIntent ReferenceImmediateMuxSemantics.
From NutProof Require IMNonBRURedirectTarget MOURedirectTarget MOUWritebackPCBindings WBUPCContract IMBRUNoRedirectControl.
Module IMCCompressedRedirectExclusion.











Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem impossible choices p0 p1 older i0 s0 i1 s1
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(wb:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store ex))=false ->
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store wb)=[::true] ->
 Store.acc 41765%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::false] ->
 Store.acc 41764%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::false] ->
 Store.acc 45566%num(ActualRegisterLane.ActualRegisterLane.lane_store ex)=[::false] ->False.
Proof.
 move=>Capture Redirect MouZero CSRZero ALUZero.
 have Raw:=IMNonBRURedirectTarget.IMNonBRURedirectTarget.actual_redirect_raw wb Redirect.
 have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry wb 7556%num 1 1298%num WBRedirectBindings.WBRedirectBindings.redirect_decl_prefix WBRedirectBindings.WBRedirectBindings.redirect_decl_suffix(ActualFlatEdgeView.ActualFlatEdgeView.view_state ex)(ActualFlatEdgeView.ActualFlatEdgeView.view_root ex)WBRedirectBindings.WBRedirectBindings.redirect_decl_split WBRedirectBindings.WBRedirectBindings.redirect_decl_after WBRedirectBindings.WBRedirectBindings.redirect_pending_frame.
 have Next:=WBRedirectCapture.WBRedirectCapture.capture_redirect ex Capture.
 have T7915:=WBRedirectCapture.WBRedirectCapture.control_type wb 7915%num 1 ltac:(cbn[WBRedirectBindings.WBRedirectBindings.control_frontier List.In];tauto).
 have Output:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection wb 7915%num 7556%num 1 ltac:(apply WBRedirectBindings.WBRedirectBindings.control_equation_pending;cbn[WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In];tauto)T7915.
 have[mou[csr[alu[Mou[CSR[ALU Priority]]]]]]:=IMBRUNoRedirectControl.IMBRUNoRedirectControl.redirect_priority_bits ex.
 rewrite MouZero in Mou. rewrite CSRZero in CSR. rewrite ALUZero in ALU.
 inversion Mou;subst mou. inversion CSR;subst csr. inversion ALU;subst alu.
 rewrite Output Carry Next Priority in Raw. discriminate Raw.
Qed.
End IMCCompressedRedirectExclusion.
