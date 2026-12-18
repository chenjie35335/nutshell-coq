From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import TLBAddressQueueMemory TLBAddressQueuePorts TLBPairedQueue TLBWalkLink
 CheckerRows RFPortObservation RFPortStorage RFPortJointWindow RFPortJointZeroPath ForwardNodes TLBAddressQueue.
From NutProof Require Import MscratchWriteOwnerZero.
(* Control cone is the 1-entry Queue OccupancyStep. Register proof uses
   the already checked cursor proof with the three occupied flags. *)
Module MemoryPayloadOccupancy.
Import TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Import ActualFlatEdgeView ActualRegisterLane.
Export SharedCircuitAliases.ExportNodes.
Definition reg:=TLBPairedQueue.full.
Definition decl b:=match b with Level0=>91480|Level1=>91564|Level2=>91648 end.
Definition drive b:=match b with Level0=>91547|Level1=>91631|Level2=>91715 end.
Definition clock b:=match b with Level0=>10143%num|Level1=>10134%num|Level2=>10125%num end.
Definition reset b:=match b with Level0=>10142%num|Level1=>10133%num|Level2=>10124%num end.
Definition leaf b:=match b with Level0=>10854%num|Level1=>10783%num|Level2=>10712%num end.
Definition value b:=match b with Level0=>10911%num|Level1=>10840%num|Level2=>10769%num end.
Definition do_write b:=match b with Level0=>10913%num|Level1=>10842%num|Level2=>10771%num end.
Definition width (_:level):=1.
Definition body b:=@Emux VarOrder.T (@Eref VarOrder.T (reset b))
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (leaf b)).
Definition banks:=[::Level0;Level1;Level2].
Lemma listed b : List.In b banks.
Proof. destruct b; cbn [banks List.In];tauto. Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (take (decl b) ss) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Notation fire:=TLBAddressQueuePorts.TLBAddressQueuePorts.fire.
Lemma wiring b: hit (value b) (gate (ref (do_write b)) (ref (fire b)) (ref (reg b))) /\
   hit (leaf b) (gate (num 1 [::false]) (num 1 [::false]) (ref (value b))).
Proof. destruct b;vm_compute;split;reflexivity. Qed.
Local Opaque S.base S.table dictionary R.eval_module.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (C.value (body b) (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 have Free : F.invalid_free (body b)=true by destruct b.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
Lemma initial choices sample states b :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\ Store.acc (reg b) (C.next_registers st)=zeros (width b).
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [st [Root [_ Cold]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] 0%num
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared b) Q Frame Init.
 exists st. split;first exact Root. by destruct b.
Qed.
Lemma idle_bit bs: size bs= 1 ->is_zero bs=true ->bs=[::false].
Proof. by case:bs=>[|[] [|h t]]. Qed.
Lemma quiet {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) b:
 Store.acc (reg b) (lane_store v)=[::false] -> TLBPairedQueue.accepted b (lane_store v)=false ->
 Store.acc (reg b) (C.next_registers (view_state v))=[::false].
Proof.
 move=> Empty Off.
 have Shut:is_zero (Store.acc (fire b) (lane_store v))=true by exact (negbFE Off).
 have Snap:=RFStorage.snapshot v.
 have [Target Leaf]:=wiring b.
 have Silent:=RFJointZeroPath.chain Snap _ _ _ _ Target (or_intror Shut) ltac:(by rewrite /RFJointZeroPath.cold Empty).
 have [_ Eq]:=read Snap _ _ Leaf Logic.eq_refl.
 rewrite (next v b). apply idle_bit;first by rewrite /width fit_uint_low size_low.
 apply zero_fit. unfold body. apply RFJointZeroPath.mux;first by [].
 rewrite !value_ref. move=> _.
 unfold lane_store. rewrite Eq. apply zero_fit. apply RFJointZeroPath.mux;first by [].
 rewrite !value_ref. exact (fun _=> Silent).
Qed.
Theorem unfilled choices init first l xs states stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some first ->
 RFObservation.logged choices first xs states stores ->
 TLBWalkLink.written l stores=None ->
 exists st,C.state_at [::] states=Some st /\
   Store.acc (reg l) (C.next_registers st)=[::false].
Proof.
 move=> Init Log.
 induction Log as [|p prev tail i final st Before IH Eval Root].
 - move=> _. exact (initial _ _ _ l Init).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst st.
 cbn [TLBWalkLink.written]. case A:(TLBPairedQueue.accepted l _);first discriminate.
 move=> NotWritten. have [old [Prev Clear]]:=IH NotWritten.
 exists (view_state v). split;first exact (view_root v).
 exact (quiet v l (Logic.eq_trans (carry v l old Prev) Clear) A).
Qed.
Theorem seen choices init first l xs states s past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some first ->
 RFObservation.logged choices first xs states (s::past) ->
 exists r older,TLBWalkLink.witness l s past=Some(r,older).
Proof.
 move=> Init Log. unfold TLBWalkLink.witness.
 case E:(TLBPairedQueue.empty l s);first by exists s,past.
 case Found:(TLBWalkLink.written l past)=>[[y rest]|];first by exists y,rest.
 have [p [prev [i [v [Old [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [prior [At Cold]]:=unfilled _ _ _ _ _ _ _ Init Old Found.
 rewrite Y in E. change (AddressQueue.empty_flag (Store.acc (reg l) (lane_store v))=false) in E.
 by rewrite (carry v l _ At) Cold in E.
Qed.
Print Assumptions seen.
End MemoryPayloadOccupancy.
