From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFOffsetTwoCanIn IBFOffsetTwoQueueReady IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFControlFields ImmediatePayloadNodeSemantics ReferenceImmediateMuxSemantics ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFOffsetTwoActualReady.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module Can:=IBFOffsetTwoCanIn.IBFOffsetTwoCanIn.
Module Ready:=IBFOffsetTwoQueueReady.IBFOffsetTwoQueueReady.
Module Fields:=DUTIBFControlFields.DUTIBFControlFields.
Module Shape:=IBFIdleOddNoValid.IBFIdleOddNoValid.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma shape_three(word:bits):size word= 3 ->exists a b c,word=[::a;b;c].
Proof.
 move=>Width. destruct word as[|a[|b[|c[|d rest]]]];cbn in Width;try discriminate.
 exists a,b,c. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_ready{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)extra:
 Store.acc 51294%num(A.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(A.lane_store view)=from_nat 3 2 ->
 Store.acc 51324%num(A.lane_store view)=[::false] ->
 nth false(Store.acc 46500%num(A.lane_store view))1=false ->
 Store.acc 46570%num(A.lane_store view)=[::true] ->
 Store.acc 46488%num(A.lane_store view)=[::false] ->
 Store.acc 46318%num(A.lane_store view)=
 [::lsb(Store.acc 46490%num(A.lane_store view))&&lsb(Store.acc 46226%num(A.lane_store view))&&
 (extract 2 0(Store.acc 46564%num(A.lane_store view))==from_nat 3 4)].
Proof.
 move=>State Offset Ordinary Second Input Mask.
 have Branch:=A.lane_reference_connection view 46500%num 46499%num 4 ltac:(eapply Fields.connection_pending;cbn[Fields.connections List.In];tauto)ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(A.lane_store view))= 4 by rewrite Branch P.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=Shape.shape_four _(BW).
 rewrite BranchWord /= in Second. subst b1.
 have OutReady:=A.lane_reference_connection view 46490%num 46489%num 1 ltac:(eapply Fields.connection_pending;cbn[Fields.connections List.In];tauto)ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(A.lane_store view))= 1 by rewrite OutReady P.fit_uint_low size_low.
 have[ready ReadyWord]:=Shape.shape_one _ RW.
 have OutValid:=A.lane_reference_connection view 46226%num 51301%num 1 ltac:(eapply Fields.connection_pending;cbn[Fields.connections List.In];tauto)ltac:(apply Fields.field_type;cbn[Fields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(A.lane_store view))= 1 by rewrite OutValid P.fit_uint_low size_low.
 have[valid ValidWord]:=Shape.shape_one _ VW.
 have[LowType Low]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51453%num 46564%num 2 0
 (M.equation view(76,94)51453%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46564%num))(erefl _)(erefl true)).
 have LW:size(Store.acc 51453%num(A.lane_store view))= 3 by rewrite Low size_extract.
 have[p0[p1[p2 LowWord]]]:=shape_three _ LW.
 have[OrdinaryType _]:=M.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(V.view_types view)=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(V.view_types view)(A.lane_store view)(Can.frontier extra b0 b2 b3 p0 p1 p2 valid ready).
 { unfold Can.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Offset).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(Fields.field_type view 46500%num(Fuint 4)ltac:(cbn[Fields.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(Fields.field_type view 46570%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(Fields.field_type view 46226%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto))ValidWord).
   constructor;first exact(conj(Fields.field_type view 46490%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto))ReadyWord).
   constructor;first exact(conj(Fields.field_type view 46488%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto))Mask).
   constructor;first exact(conj LowType LowWord). constructor. }
 have PNPC:extract 2 0(Store.acc 46564%num(A.lane_store view))=[::p0;p1;p2] by rewrite -Low LowWord.
 rewrite ReadyWord ValidWord PNPC.
 exact(Ready.actual_ready view extra b0 b2 b3 p0 p1 p2 valid ready Front).
Qed.
Print Assumptions actual_ready.
End IBFOffsetTwoActualReady.
