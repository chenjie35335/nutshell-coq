From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFCompressedPacketCanIn IBFCompressedPacketQueueReady IBFIdleOddNoValid DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFControlFields ImmediatePayloadNodeSemantics ReferenceImmediateMuxSemantics ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module IBFCompressedPacketActualReady.









Lemma shape_three(word:bits):size word= 3 ->exists a b c,word=[::a;b;c].
Proof.
 move=>Width. destruct word as[|a[|b[|c[|d rest]]]];cbn in Width;try discriminate.
 exists a,b,c. reflexivity.
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_ready{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)extra upper middle:
 Store.acc 51294%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2(if extra then 1 else 0) ->
 Store.acc 51406%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3(if middle then (if upper then 6 else 2) else (if upper then 4 else 0)) ->
 Store.acc 51324%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46570%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 46488%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46318%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(lsb(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))&&(middle||nth false(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))0)].
Proof.
 move=>State Offset Ordinary Input Mask.
 have Branch:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46500%num 46499%num 4 ltac:(eapply NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have BW:size(Store.acc 46500%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 by rewrite Branch NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[b0[b1[b2[b3 BranchWord]]]]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_four _(BW).
 have OutReady:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46490%num 46489%num 1 ltac:(eapply NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have RW:size(Store.acc 46490%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite OutReady NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[ready ReadyWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ RW.
 have OutValid:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46226%num 51301%num 1 ltac:(eapply NutProof.DUTIBFControlFields.DUTIBFControlFields.connection_pending;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.connections List.In];tauto)ltac:(apply NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type;cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto).
 have VW:size(Store.acc 46226%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite OutValid NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[valid ValidWord]:=NutProof.IBFIdleOddNoValid.IBFIdleOddNoValid.shape_one _ VW.
 have[LowType Low]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::] _ _ 51453%num 46564%num 2 0
 (NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,94)51453%num(@Eprim_unop VarOrder.T(Uextr 2 0)(@Eref VarOrder.T 46564%num))(erefl _)(erefl true)).
 have LW:size(Store.acc 51453%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 by rewrite Low size_extract.
 have[p0[p1[p2 LowWord]]]:=shape_three _ LW.
 have[OrdinaryType _]:=NutProof.ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in OrdinaryType.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.IBFCompressedPacketCanIn.IBFCompressedPacketCanIn.frontier extra upper middle b0 b1 b2 b3 p0 p1 p2 valid ready).
 { unfold NutProof.IBFCompressedPacketCanIn.IBFCompressedPacketCanIn.frontier.
   constructor;first exact(conj(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view)State).
   constructor;first exact(conj(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto))Offset).
   constructor;first exact(conj OrdinaryType Ordinary).
   constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46500%num(Fuint 4)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))BranchWord).
   constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46570%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Input).
   constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46226%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))ValidWord).
   constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46490%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))ReadyWord).
   constructor;first exact(conj(NutProof.DUTIBFControlFields.DUTIBFControlFields.field_type view 46488%num(Fuint 1)ltac:(cbn[NutProof.DUTIBFControlFields.DUTIBFControlFields.typed_fields List.In];tauto))Mask).
   constructor;first exact(conj LowType LowWord). constructor. }
 have PNPC:extract 2 0(Store.acc 46564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::p0;p1;p2] by rewrite -Low LowWord.
 
 rewrite(NutProof.IBFCompressedPacketQueueReady.IBFCompressedPacketQueueReady.actual_ready view extra upper middle b0 b1 b2 b3 p0 p1 p2 valid ready Front)/NutProof.IBFCompressedPacketQueueReady.IBFCompressedPacketQueueReady.expected ReadyWord ValidWord BranchWord. reflexivity.
Qed.
Print Assumptions actual_ready.
End IBFCompressedPacketActualReady.
