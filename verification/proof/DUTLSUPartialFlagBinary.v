From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLSUPartialFlagTypes DUTMemoryArbiterHandshake.
Module DUTLSUPartialFlagBinary.
Theorem partial_bit {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):exists b,Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b].
Proof.
 have T1:TE.vtyp 45518%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1;cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have T2:TE.vtyp 45517%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1;cbn[DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto. }
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45304%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45518%num)(@Eref VarOrder.T 45517%num))ltac:(apply DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.member_pending;cbn[DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements List.In];tauto).
 have[_ Word]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45304%num 45518%num 45517%num T1 T2 Node.
 eexists. exact Word.
Qed.
Print Assumptions partial_bit.
End DUTLSUPartialFlagBinary.
