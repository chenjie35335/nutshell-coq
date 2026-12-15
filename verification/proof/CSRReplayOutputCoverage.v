From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel FastLoEvaluation CSRReplaySettlementCoverage CSRReplayReadyOrder CSRReplayRuntimeChecks.
Module CSRReplayOutputCoverage.
Definition outputs := filter (fun p => ~~ LoCircuit.LoCircuit.is_input p) NutCoreModel.lo_module_0_ports.
Definition connects sink (st : fstmt VarOrder.T) := match st with Sfcnct id _ => id == sink | _ => false end.
Lemma actual_output_connections : all (fun p => has (connects (LoCircuit.LoCircuit.port_id p)) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts)) outputs = true.
Proof. rewrite <- FastLoEvaluation.fast_pending_correct. vm_compute. reflexivity. Qed.
Lemma has_member (A : Type) (P : A -> bool) xs : has P xs = true -> exists x, List.In x xs /\ P x = true.
Proof.
 induction xs as [|head tail IH]; first discriminate.
 cbn. move/orP=>[Head|Tail].
 - exists head. split; [left; reflexivity|exact Head].
 - have [x [Member Check]]:=IH Tail. exists x. split; [right; exact Member|exact Check].
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts outputs.
Theorem actual_outputs_known choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children :
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id outputs) final_known = true.
Proof.
 intro Run. have [_ Covered]:=CSRReplaySettlementCoverage.CSRReplaySettlementCoverage.settle_covers choices phase path modules memories reads child fuel _ known store types children final_store final_types final_known final_children Run.
 unfold LoCircuit.LoCircuit.all_known.
 apply CSRReplayRuntimeChecks.CSRReplayRuntimeChecks.all_from_members. intros id Member.
 apply List.in_map_iff in Member. destruct Member as [p [Equal Member]]. subst id.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_output_connections Member.
 have [st [Pending Connect]]:=has_member _ _ _ Check.
 destruct st; cbn [connects] in Connect; try discriminate.
 move/eqP:Connect=>Equal. subst s.
 exact (CSRReplayReadyOrder.CSRReplayReadyOrder.list_in_mem _ _ (Covered _ _ Pending)).
Qed.
Print Assumptions actual_output_connections.
Print Assumptions actual_outputs_known.
End CSRReplayOutputCoverage.
