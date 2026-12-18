From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot MemoryDataWidthRoute ForwardNodes RFPortJointZeroPath.
From NutFixed Require Import MemoryWidthSignal MemoryDataAddressRoute MemoryDataQueueDataRoute.
Module MemoryPayloadSilence.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes CSRRead
 MscratchWriteOwnerZero.MscratchWriteOwnerZero RFJointZeroPath MemoryWidthSignal.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Runtime.
Context {choices phase before sample states} (v:edge_view choices phase before sample states).
Local Notation s:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
Lemma conn x y:Store.acc x s=C.fit (Fuint 64) (Store.acc y s) ->cold s y ->cold s x.
Proof. rewrite /cold. move=> -> Z. exact (zero_fit _ _ Z). Qed.
Lemma silent_load:current true s=false ->cold s 9052%num.
Proof.
 move=> Hold.
 have V9052:=MemoryDataAddressRoute.MemoryDataAddressRoute.reference v 9052%num 9051%num 64 ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.statements List.In];tauto) ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.typed_fields List.In];tauto).
 have V7687:=MemoryDataAddressRoute.MemoryDataAddressRoute.reference v 7687%num 988%num 64 ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.statements List.In];tauto) ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.typed_fields List.In];tauto).
 have V988:=MemoryDataAddressRoute.MemoryDataAddressRoute.reference v 988%num 987%num 64 ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.statements List.In];tauto) ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.typed_fields List.In];tauto).
 have A9051:hit 9051%num (ref 7687%num) by vm_compute;reflexivity.
 have A987:hit 987%num (ref 1796%num) by vm_compute;reflexivity.
 have A1796:hit 1796%num (ref 1797%num) by vm_compute;reflexivity.
 have Start:hit 1797%num (gate (ref 1808%num) (ref 1816%num) blank) by vm_compute;reflexivity.
 have Select:hit 1816%num (gate (ref 13%num) (ref 1825%num) blank) by vm_compute;reflexivity.
 apply (conn _ _ V9052). apply (RFJointZeroPath.alias snap _ _ A9051).
 apply (conn _ _ V7687). apply (conn _ _ V988).
 apply (RFJointZeroPath.alias snap _ _ A987). apply (RFJointZeroPath.alias snap _ _ A1796).
 apply (silence v _ _ _ Start). move=> Fire.
 apply (silence v _ _ _ Select). move=> Read.
 rewrite /current /enabled Fire Read in Hold. discriminate Hold.
Qed.
Lemma silent_store:current false s=false ->cold s 9044%num.
Proof.
 move=> Hold.
 have V9044:=MemoryDataAddressRoute.MemoryDataAddressRoute.reference v 9044%num 9043%num 64 ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.statements List.In];tauto) ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.typed_fields List.In];tauto).
 have V7683:=MemoryDataAddressRoute.MemoryDataAddressRoute.reference v 7683%num 980%num 64 ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.statements List.In];tauto) ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.typed_fields List.In];tauto).
 have V980:=MemoryDataAddressRoute.MemoryDataAddressRoute.reference v 980%num 979%num 64 ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.statements List.In];tauto) ltac:(cbn [MemoryDataAddressRoute.MemoryDataAddressRoute.typed_fields List.In];tauto).
 have A9043:hit 9043%num (ref 7683%num) by vm_compute;reflexivity.
 have A979:hit 979%num (ref 1788%num) by vm_compute;reflexivity.
 have A1788:hit 1788%num (ref 1789%num) by vm_compute;reflexivity.
 have Start:hit 1789%num (gate (ref 1808%num) (ref 1810%num) blank) by vm_compute;reflexivity.
 have Select:hit 1810%num (gate (ref 13%num) blank (ref 1822%num)) by vm_compute;reflexivity.
 have Write:hit 1822%num (gate (ref 11%num) (ref 1826%num) blank) by vm_compute;reflexivity.
 apply (conn _ _ V9044). apply (RFJointZeroPath.alias snap _ _ A9043).
 apply (conn _ _ V7683). apply (conn _ _ V980).
 apply (RFJointZeroPath.alias snap _ _ A979). apply (RFJointZeroPath.alias snap _ _ A1788).
 apply (silence v _ _ _ Start). move=> Fire.
 apply (denied v _ _ _ Select). move=> Read. apply (silence v _ _ _ Write). move=> Store.
 rewrite /current /enabled Fire Read Store in Hold. discriminate Hold.
Qed.
Lemma silent_data:current false s=false ->cold s 9040%num.
Proof.
 move=> Hold.
 have V9040:=MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.reference v 9040%num 9039%num 64 ltac:(cbn [MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.statements List.In];tauto) ltac:(cbn [MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.typed_fields List.In];tauto).
 have V7681:=MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.reference v 7681%num 976%num 64 ltac:(cbn [MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.statements List.In];tauto) ltac:(cbn [MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.typed_fields List.In];tauto).
 have V976:=MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.reference v 976%num 975%num 64 ltac:(cbn [MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.statements List.In];tauto) ltac:(cbn [MemoryDataQueueDataRoute.MemoryDataQueueDataRoute.typed_fields List.In];tauto).
 have A9039:hit 9039%num (ref 7681%num) by vm_compute;reflexivity.
 have A975:hit 975%num (ref 1784%num) by vm_compute;reflexivity.
 have A1784:hit 1784%num (ref 1785%num) by vm_compute;reflexivity.
 have Start:hit 1785%num (gate (ref 1808%num) (ref 1809%num) blank) by vm_compute;reflexivity.
 have Select:hit 1809%num (gate (ref 13%num) blank (ref 1821%num)) by vm_compute;reflexivity.
 have Write:hit 1821%num (gate (ref 11%num) (ref 7%num) blank) by vm_compute;reflexivity.
 apply (conn _ _ V9040). apply (RFJointZeroPath.alias snap _ _ A9039).
 apply (conn _ _ V7681). apply (conn _ _ V976).
 apply (RFJointZeroPath.alias snap _ _ A975). apply (RFJointZeroPath.alias snap _ _ A1784).
 apply (silence v _ _ _ Start). move=> Fire.
 apply (denied v _ _ _ Select). move=> Read. apply (silence v _ _ _ Write). move=> Store.
 rewrite /current /enabled Fire Read Store in Hold. discriminate Hold.
Qed.
End Runtime.
Definition audit:=(@silent_load,@silent_store,@silent_data).
Print Assumptions audit.
End MemoryPayloadSilence.
