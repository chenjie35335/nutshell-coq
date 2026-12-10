From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFIdleNoFireClassification IBFIdleNoFireReady IBFExtraTwoNoFireReady DUTIBFStateBindings IBFCarryPCBindings IBFExtraOffsetRegisterStep.
Module IBFIdleNoFireActualStep.
Module N:=IBFIdleNoFireClassification.IBFIdleNoFireClassification.
Module Q:=IBFIdleNoFireReady.IBFIdleNoFireReady.
Module Z:=IBFExtraTwoNoFireReady.IBFExtraTwoNoFireReady.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module PC:=IBFCarryPCBindings.IBFCarryPCBindings.
Module H:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(A.lane_store before)=from_nat 2 0 ->
 (lsb(Store.acc 46226%num(A.lane_store before))&&lsb(Store.acc 46490%num(A.lane_store before)))=false ->
 Store.acc 46488%num(A.lane_store before)=[::false] ->
 (Store.acc 51294%num(A.lane_store after)=from_nat 2 0 /\
 (is_zero(Store.acc 46571%num(A.lane_store before))=false \/
 Store.acc 46570%num(A.lane_store before)=[::false] \/Store.acc 46318%num(A.lane_store before)=[::false])) \/
 (exists wait3,Store.acc 51294%num(A.lane_store after)=from_nat 2(if wait3 then 3 else 2) /\
 is_zero(Store.acc 46571%num(A.lane_store before))=true /\H.overwrite(A.lane_store before)=true /\
 Store.acc 51288%num(A.lane_store after)=Store.acc 46566%num(A.lane_store before)).
Proof.
 move=>State NoFire Mask.
 have StateCarry:=A.lane_current_carry after 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix(V.view_state before)(V.view_root before)ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame.
 have PCRCarry:=A.lane_current_carry after 51288%num 39 46572%num PC.pc_decl_prefix PC.pc_decl_suffix(V.view_state before)(V.view_root before)PC.pc_decl_split PC.pc_decl_after PC.pc_pending_frame.
 destruct(N.next_cases before State NoFire Mask)as[Idle|[Wait2|Wait3]].
 - left. split;first by rewrite StateCarry Idle.
   have[input Input]:=Z.one_connection before 46570%num 46569%num 15596 ltac:(cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
   destruct input;last by right;left.
   case Reset:(is_zero(Store.acc 46571%num(A.lane_store before))).
   + right;right. exact(Q.actual_ready before State NoFire Mask Input Reset Idle).
   + left. reflexivity.
 - right. exists false.
   have[Reset[Overwrite Saved]]:=N.waiting_pcr before false State NoFire Mask Wait2.
   split;first by rewrite StateCarry Wait2. split;first exact Reset. split;first exact Overwrite.
   by rewrite PCRCarry Saved.
 - right. exists true.
   have[Reset[Overwrite Saved]]:=N.waiting_pcr before true State NoFire Mask Wait3.
   split;first by rewrite StateCarry Wait3. split;first exact Reset. split;first exact Overwrite.
   by rewrite PCRCarry Saved.
Qed.
Print Assumptions actual_two_views.
End IBFIdleNoFireActualStep.
