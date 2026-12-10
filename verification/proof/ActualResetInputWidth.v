From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoEvalInputs LoExecuteLastEdge DUTMemoryReportWidthOwnerExecution DUTLSUResetEquality DUTLSUInnerStateTransition DUTLSUInnerStateWidth.
From NutProof Require Import NutCoreModel NutCoreStatic ActualFlatEdgeView ActualRegisterLane LoRFInitializationFacts LoRFRegisterFacts.
Module ActualResetInputWidth.
Definition fields := [::2%num].
Lemma register_frames : all(fun id=>all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside id)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_known : all(fun id=>id \in nut_initial_known)fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids nut_initial_known.
Lemma pending_frame id : List.In id fields -> all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets id)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. intro Member. have Known:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_known Member.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. intro Target.
 exact(nut_pending_targets_disjoint_initial_known id Target(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Known)).
Qed.
Theorem actual_input {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id fields -> Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc id(LoCircuit.LoCircuit.input_store inputs).
Proof. intro Member.
 have RegFrame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ register_frames Member.
 have PendingFrame:=pending_frame id Member.
 have [Initialize _]:=LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase [::]lo_module_0_stmts (LoCircuit.LoCircuit.state_at [::]previous) _ _ _ _ _ id(ActualFlatEdgeView.ActualFlatEdgeView.view_initialize view)RegFrame.
 have Settle:Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc id(ActualFlatEdgeView.ActualFlatEdgeView.view_initial_store view).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame;[exact(ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact PendingFrame]. }
 rewrite Settle. exact Initialize.
Qed.
Print Assumptions actual_input.

Lemma fold_input_frame id sample : ~List.In id(map fst sample) ->forall store,
 Store.acc id(List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample store)=Store.acc id store.
Proof.
 induction sample as[|[key word]tail IH];intros Absent store;first reflexivity.
 cbn[List.fold_left]. rewrite IH;last (intro Member;apply Absent;by right).
 apply Store.acc_upd_neq. apply/negP=>/eqP Same. apply Absent. left. symmetry. exact Same.
Qed.
Lemma input_store_lookup sample : uniq(map fst sample)=true ->forall id word,
 LoCircuit.LoCircuit.lookup id sample=Some word ->Store.acc id(LoCircuit.LoCircuit.input_store sample)=word.
Proof.
 intros Unique id word Found. unfold LoCircuit.LoCircuit.input_store.
 have General:forall start,Store.acc id(List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample start)=word.
 { induction sample as[|[key data]tail IH];intros start;first discriminate.
   move/andP:Unique=>[Absent Rest]. cbn[LoCircuit.LoCircuit.lookup]in Found.
   case Same:(id == key)in Found.
   - injection Found as Equal. subst word. move/eqP:Same=>Same. subst id.
     cbn[List.fold_left]. rewrite fold_input_frame.
     + apply Store.acc_upd_eq. reflexivity.
     + intro Member. have Mem:key \in map fst tail:=LoFormalNodeEquations.LoFormalNodeEquations.list_in_to_mem _ _ Member.
       move/negP:Absent=>Absent. exact(Absent Mem).
   - exact(IH Rest Found(Store.upd key data start)). }
 exact(General Store.empty).
Qed.
Lemma reset_sample_width sample : LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample=true ->
 size(Store.acc 2%num(LoCircuit.LoCircuit.input_store sample))= 1.
Proof.
 move=> Valid. unfold LoCircuit.LoCircuit.valid_sample in Valid. move/andP:Valid=>[/andP[Unique Count]Inputs].
 have Member:List.In(@Finput VarOrder.T 2%num(Fuint 1))(filter LoCircuit.LoCircuit.is_input lo_module_0_ports).
 { vm_compute. tauto. }
 have Good:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Inputs Member.
 cbn[LoCircuit.LoCircuit.input_ok LoCircuit.LoCircuit.port_id LoCircuit.LoCircuit.port_type]in Good.
 change((match LoCircuit.LoCircuit.lookup 2%num sample with Some word =>(size word == 1)&&true |None=>false end)=true)in Good.
 case Found:(LoCircuit.LoCircuit.lookup 2%num sample)=>[word|]in Good;last discriminate Good.
 move/andP:Good=>[/eqP Width _].
 by rewrite(input_store_lookup sample Unique 2%num word Found)Width.
Qed.
Theorem actual_eval_reset_width {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)resetting :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs resetting=Some states ->
 size(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1[::lo_module_0]0%num[::]previous inputs resetting states lo_module_0_ports lo_module_0_stmts OriginalALUAssertion.nutcore_top_lookup Run.
 rewrite(actual_input view 2%num(or_introl(erefl _))). exact(reset_sample_width inputs Valid).
Qed.
Theorem reached_reset_width choices initial samples id source : DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial samples id source ->size(Store.acc 2%num source)= 1.
Proof.
 move=>[prefix[suffix[final[state[Whole[Length[Run[Root Same]]]]]]]].
 destruct prefix as[|sample rest];first discriminate Length.
 have[phase[previous[input Evaluate]]]:=LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices[::lo_module_0]0%num rest 0 sample initial final Run.
 have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have Equal:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. inversion Root;reflexivity. }
 subst state. rewrite Same. exact(actual_eval_reset_width view false Evaluate).
Qed.
Theorem reached_reset_alias {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)initial samples id:
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial samples id(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Reached. have Width:=reached_reset_width _ _ _ _ _ Reached.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.member_pending;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.statements List.In];tauto)
 ltac:(apply DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wire_type;cbn[DUTLSUResetEqualityBindings.DUTLSUResetEqualityBindings.wires List.In];tauto).
 by rewrite Alias(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Theorem next_busy_reset_clear choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)initial samples id:
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial samples id(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 is_zero(Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> Reached Busy.
 have Width:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices p0 p1 older i0 s0 i1 s1 before view.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite(DUTLSUResetEquality.DUTLSUResetEquality.same_reset view)(reached_reset_alias view initial samples id Reached)in Next.
 case Test:(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Next;first exact Test.
 rewrite Next in Busy. discriminate Busy.
Qed.
Print Assumptions reached_reset_width.
Print Assumptions next_busy_reset_clear.
End ActualResetInputWidth.
