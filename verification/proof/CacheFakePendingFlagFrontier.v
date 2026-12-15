From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CacheFakePendingFlagControl CacheFakeProtocolFields CacheFakeProtocolFrontierBindings DUTFrontendPipelineBits.
Module CacheFakePendingFlagFrontier.



Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field := apply CacheFakeProtocolFields.CacheFakeProtocolFields.field_type;cbn[CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto.
Ltac pending := apply CacheFakeProtocolFrontierBindings.CacheFakeProtocolFrontierBindings.control_equation_pending;cbn[CacheFakeProtocolFrontierBindings.CacheFakeProtocolFrontierBindings.control_equation_statements List.In];tauto.
Theorem actual_frontier {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)s already need:
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.word s ->
 Store.acc 5585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::already] ->
 Store.acc 5587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::need] ->
 exists flush high valid ready,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier s already need flush high valid ready).
Proof.
 move=>State Already Need.
 have[ready Ready]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 142%num 141%num ltac:(pending)ltac:(field).
 have[valid Valid]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.reference_bit view 185%num 5596%num (CacheFakeProtocolFields.CacheFakeProtocolFields.connection_pending 59227 185%num 5596%num ltac:(by right;left))ltac:(field).
 have Flush:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 140%num 139%num 2 ltac:(pending)ltac:(field).
 have Width:size(Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Flush ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Bits:exists flush high,Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::flush;high].
 { destruct(Store.acc 140%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))as[|a[|b[|c rest]]];cbn in Width;try discriminate. by exists a,b. }
 destruct Bits as[flush[high Word]]. exists flush,high,valid,ready.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,NutProof.CacheFakePendingFlagControl.CacheFakePendingFlagControl.frontier.
 constructor;[split;[field|exact State]|].
 constructor;[split;[field|exact Already]|].
 constructor;[split;[field|exact Need]|].
 constructor;[split;[field|exact Word]|].
 constructor;[split;[field|exact Ready]|].
 constructor;[split;[field|exact Valid]|constructor].
Qed.
Print Assumptions actual_frontier.
End CacheFakePendingFlagFrontier.
