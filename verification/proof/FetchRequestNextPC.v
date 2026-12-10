From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require FetchIFUUserPacket FetchIFUUser FetchSequentialPCBindings FetchSequentialPCStep FetchPCResetStallStep EffectiveWriteIntent ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module FetchRequestNextPC.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=FetchSequentialPCBindings.FetchSequentialPCBindings.
Module S:=FetchSequentialPCStep.FetchSequentialPCStep.
Definition next_pc user:=low 39(high 43(low 82 user)).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Ltac field:=apply B.field_type;cbn[B.fields List.In];tauto.
Theorem actual_next_tag{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 next_pc(Store.acc 192%num(A.lane_store view))=low 39(Store.acc 51576%num(A.lane_store view)).
Proof.
 unfold next_pc. rewrite(FetchIFUUserPacket.FetchIFUUserPacket.actual_packet view).
 have Width:size(cat(extract 38 0(Store.acc 51576%num(A.lane_store view)))(extract 3 0(Store.acc 51618%num(A.lane_store view))))= 43.
 { by rewrite size_cat !size_extract. }
 rewrite(@high_size_cat 43 _ _ Width)(@low_size_cat 39 _ _ (size_extract 38 0(Store.acc 51576%num(A.lane_store view)))).
 exact(FetchIFUUser.FetchIFUUser.extract39 _).
Qed.
Theorem accepted_updates{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 46593%num(A.lane_store view)=[::true] ->Store.acc 46719%num(A.lane_store view)=[::true] ->
 Store.acc 51626%num(A.lane_store view)=[::true].
Proof.
 move=>Request Ready.
 have Both:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 51654%num 46593%num 46719%num true true ltac:(member)ltac:(field)ltac:(field)Request Ready.
 have[_ Control]:=P.node_legacy choices phase[::] _ _ 51626%num _
 (V.view_nodes view 51626%num(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T 46584%num)(@Eref VarOrder.T 51654%num))ltac:(member))(erefl true).
 rewrite value_binary !P.value_ref in Control. cbn[LoFirrtl.type_of_fexpr]in Control.
 have TL:TE.vtyp 46584%num(V.view_types view)=Fuint 1 by field.
 have TR:TE.vtyp 51654%num(V.view_types view)=Fuint 1 by field.
 rewrite TL TR Both in Control. cbn[LoFirrtl.ebinop_op]in Control. rewrite !zext0 in Control.
 change(Store.acc 51626%num(A.lane_store view)=C.fit(Fuint 1)(orB(Store.acc 46584%num(A.lane_store view))[::true]))in Control.
 have OrTrue word:C.fit(Fuint 1)(orB word[::true])=[::true].
 { rewrite P.fit_uint_low. destruct word as[|b tail];first reflexivity. by rewrite orB_cons low_cons low0 orbT. }
 by rewrite Control OrTrue.
Qed.
(* Prediction and redirect branches remain active: this is the exact next
   fetch cursor encoded in an accepted request, rather than a +4 assumption. *)
Theorem accepted_request_hop choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 46594%num(A.lane_store before))=true ->
 Store.acc 46593%num(A.lane_store before)=[::true] ->Store.acc 46719%num(A.lane_store before)=[::true] ->
 next_pc(Store.acc 192%num(A.lane_store before))=low 39(Store.acc 51583%num(A.lane_store after)).
Proof.
 move=>Reset Request Ready.
 have Update:=accepted_updates before Request Ready.
 have Last:=S.mux39 before 51582%num 51626%num 51576%num 51583%num ltac:(member)ltac:(field)ltac:(field).
 rewrite(actual_next_tag before)(FetchPCResetStallStep.FetchPCResetStallStep.two_views choices p0 p1 older i0 s0 i1 s1 before after)Reset Last Update !P.fit_idempotent P.fit_uint_low.
 exact(Logic.eq_sym(low_low _(leqnn 39))).
Qed.
Print Assumptions actual_next_tag.
Print Assumptions accepted_request_hop.
End FetchRequestNextPC.
