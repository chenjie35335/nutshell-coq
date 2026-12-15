From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFCarryPCBindings IBFCarryPCStep FetchSequentialPCStep RFInitializationBase ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module IBFCarryPCOwnerHistory.








Definition overwrite store:= ~~is_zero(Store.acc 51334%num store)&&
 (if is_zero(Store.acc 51345%num store)then
 ~~is_zero(Store.acc 51363%num store)&&(~~is_zero(Store.acc 51391%num store)||~~is_zero(Store.acc 51397%num store))
 else ~~is_zero(Store.acc 51419%num store)||~~is_zero(Store.acc 51424%num store)).
Definition origin:=option(nat*Store.t).
Definition value(source:origin):=match source with None=>zeros 39|Some(_,store)=>firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num store)end.
Definition advance k store(source:origin):origin:=if overwrite store then Some(k,store)else source.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ39:=first[exact(NutProof.IBFCarryPCStep.IBFCarryPCStep.old_type view)|exact(NutProof.IBFCarryPCStep.IBFCarryPCStep.output_type view)|apply NutProof.IBFCarryPCStep.IBFCarryPCStep.type39;cbn[NutProof.IBFCarryPCStep.IBFCarryPCStep.targets List.In];tauto].
Ltac pending:=apply NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_pending;cbn[NutProof.IBFCarryPCBindings.IBFCarryPCBindings.control_equation_statements List.In];tauto.
Theorem actual_next:
 Store.acc 51288%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(if overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then Store.acc 51299%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have E0:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51287%num 51334%num 51337%num 51288%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 have E1:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51337%num 51345%num 51351%num 51350%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 have E2:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51351%num 51419%num 51299%num 51422%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 have E3:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51422%num 51424%num 51299%num 51288%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 have E4:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51350%num 51363%num 51366%num 51288%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 have E5:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51366%num 51391%num 51299%num 51394%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 have E6:=FetchSequentialPCStep.FetchSequentialPCStep.mux39 view 51394%num 51397%num 51299%num 51288%num ltac:(pending)ltac:(typ39)ltac:(typ39).
 rewrite(NutProof.IBFCarryPCStep.IBFCarryPCStep.actual_next view)E0 E1 E2 E3 E4 E5 E6 /overwrite.
 case:(is_zero(Store.acc 51334%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51345%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51363%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51419%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51424%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51391%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
 case:(is_zero(Store.acc 51397%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));by rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
End Actual.
Inductive history choices:nat->firrtl.LoCircuit.LoCircuit.circuit_state->origin->Prop:=
| initialized inputs states:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->history choices 0 states None
| step k previous inputs states source(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k previous source ->history choices k.+1 states(advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)source).
Lemma fitted source:firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(value source)=value source.
Proof.
 destruct source as[[id store]|];cbn[value];first exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. exact(size_nseq _ _).
Qed.
Theorem correspondence choices k states source:history choices k states source ->
 exists root,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some root /\Store.acc 51288%num(firrtl.LoCircuit.LoCircuit.next_registers root)=value source.
Proof.
 move=>History. induction History as[inputs states Initialize|k previous inputs states source view History IH].
 - have[root[Root[_ Zero]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts 51288%num 39 46572%num NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix Logic.eq_refl NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame Initialize.
   exists root. exact(conj Root Zero).
 - have[root[Root Old]]:=IH.
   have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51288%num 39 46572%num NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix root Root NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame.
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   rewrite(actual_next view). unfold advance. case Enabled:(overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view));first reflexivity.
   by rewrite Carry Old fitted.
Qed.
Definition capture_event choices id store:Prop:=exists previous inputs states source
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle id)previous inputs states),
 history choices id previous source /\store=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view /\overwrite store=true.
Theorem origin_capture choices k states source:history choices k states source ->forall id store,
 source=Some(id,store)->id<k /\capture_event choices id store.
Proof.
 move=>History. induction History as[inputs states Initialize|k previous inputs states source view History IH];move=>id store At;first discriminate At.
 unfold advance in At. case Enabled:(overwrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in At.
 - inversion At;subst id store. split;first exact(ltnSn k).
   exists previous,inputs,states,source,view. exact(conj History(conj Logic.eq_refl Enabled)).
 - have[Earlier Event]:=IH id store At. exact(conj(ltn_trans Earlier(ltnSn k))Event).
Qed.
Theorem current_value choices k previous inputs states source(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k previous source ->Store.acc 51288%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=value source.
Proof.
 move=>History. have[root[Root Old]]:=correspondence choices k previous source History.
 by rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view 51288%num 39 46572%num NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_prefix NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_suffix root Root NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_split NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_decl_after NutProof.IBFCarryPCBindings.IBFCarryPCBindings.pc_pending_frame)Old.
Qed.
Print Assumptions actual_next.
Print Assumptions correspondence.
Print Assumptions origin_capture.
End IBFCarryPCOwnerHistory.
