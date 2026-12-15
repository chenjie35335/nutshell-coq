From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion NutCoreSegmentCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTALUPredictedPCSource.




Definition fields:seq(VarOrder.T*fgtyp):=[::(41613%num,Fuint 39);(8006%num,Fuint 39)].
Lemma initial:all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition positions:seq(nat*nat):=[::(171,15);(441,29)].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21903;lo_module_0_stmt_56477].
Lemma rows:statements=map ReferenceAddPathTypeMembers.reference_type_position_statement positions.
Proof. reflexivity. Qed.
Lemma valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite rows in In. apply List.in_map_iff in In as[pos[Same Member]]. subst st.
   exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member pos(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ valid Member)).
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters In).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Lemma field_type{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>In. have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial In.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames In.
 cbn[X0TypeEnvironment.X0TypeEnvironment.wire_initial_check]in Initial. move/eqP:Initial=>Initial.
 exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id typ Initial Frame).
Qed.
Theorem actual_route{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41613%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7674%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41613%num 8006%num 39 ltac:(apply pending;cbn[statements List.In];tauto)(field_type view _ _ (or_introl Logic.eq_refl)).
 have Second:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8006%num 7674%num 39 ltac:(apply pending;cbn[statements List.In];tauto)(field_type view _ _ (or_intror(or_introl Logic.eq_refl))).
 by rewrite First Second NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions actual_route.
End DUTALUPredictedPCSource.
