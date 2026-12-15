From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceREMWCoreArithmetic ReferenceRFIndexedRead Word32SignExtensionCone.
Module ReferenceREMWOperands.




Local Opaque TE.vtyp.
Theorem actual_inputs {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 22548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 22555%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 0 lo_module_0_stmt_43796 Logic.eq_refl Logic.eq_refl.
 have E1:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 1 lo_module_0_stmt_43797 Logic.eq_refl Logic.eq_refl.
 have E2:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 2 lo_module_0_stmt_43798 Logic.eq_refl Logic.eq_refl.
 have E3:=NutProof.ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.equation view 3 lo_module_0_stmt_43799 Logic.eq_refl Logic.eq_refl.
 have LT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 20102%num ltac:(vm_compute;tauto).
 have RT:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.wide_type view 22466%num ltac:(vm_compute;tauto).
 have[T0 V0]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT in T2,V2.
 change(Store.acc 22563%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 20102%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V0.
 change(Store.acc 22562%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in V2.
 change(Store.acc 22548%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22563%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V1.
 change(Store.acc 22555%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 22562%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V3.
 split;[rewrite V1 V0|rewrite V3 V2];
 rewrite(Word32SignExtensionCone.Word32SignExtensionCone.fit_extract 32 31 0 _ Logic.eq_refl) -(@low_as_extract 32 _ Logic.eq_refl) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low;
 exact(low_low _ (Logic.eq_refl true:32<=64)).
Qed.
Print Assumptions actual_inputs.
End ReferenceREMWOperands.
