From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From firrtl Require Import LoFormalSnapshots LoVerification.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples.
From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortGuardIntent CSRPortGuardPolicy
 CSRPortGuard CheckerRows RegisterEdge CSRPortPhysical CSRPortStored CSRPortResetLift CSRPortResetFacts
 CSRPortResetRun CSRPortDelegation EventPortSources TLBExecution RFPortObservation RFPortRun.
Module RFJointMedeleg.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortSilent.CSRPortSilent CSRPortTrapLogic.CSRPortTrapLogic
 CSRPortGuardBindings GroupWrites CSRPortGuardStep.
(* Only register 0x302, its single delay and its reference counterpart.
   There is no prerequisite on an EPC, vector or interrupt register. *)
Definition relation q p s:= linked q p s 76591%num 76592%num 11519%num 79208%num 79207%num.
Definition check (s:Store.t):=Store.acc 9996%num s=[::true].
Definition matched q p s:=
 control q p s /\ compatible q 76591%num 79208%num 79207%num (medeleg_write s).
Local Notation values:=CSRPortGuardSilentHistory.values.
Local Notation widths_cat:=CSRPortGuardSilentHistory.widths_cat.
Definition gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | None => False
 | Some state => matched (values older) (values prev) (LoCircuit.LoCircuit.current_values state)
 end.
Definition protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol gates choices (0%num) [::lo_module_0] inputs.
Definition invariant (_:LoFormalExpr.LoFormalExpr.formal_phase) prev states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 relation (values prev) (Some (LoCircuit.LoCircuit.current_values state)) (LoCircuit.LoCircuit.next_registers state) /\
 check (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> A3 Init.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ medeleg_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ medeleg_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ medeleg_spec_binding Init.
 have B3 := move_link q p _ _ (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) F30 F31 F32 A3.
 exact B3.
Qed.
Lemma base s:medeleg_zero s ->relation None None s.
Proof. move=> Z. exact (start_link _ _ _ _ _ _ Z). Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortGuardWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ medeleg_zero final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ check s.
Proof.
 move=> [Frame [W [_ [_ [_ E3]]]]] A3 [Control G3] Run.
 have [Types Ws] := widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortGuardWriteCones.mideleg_widths _ Last.

 destruct Types as [T76571 Types].
 destruct Types as [T76572 Types].
 destruct Types as [T76583 Types].
 destruct Types as [T76584 Types].
 destruct Types as [T76577 Types].
 destruct Types as [T76578 Types].
 destruct Types as [T76579 Types].
 destruct Types as [T76580 Types].
 destruct Types as [T11503 Types].
 destruct Types as [T11513 Types].
 destruct Types as [T11517 Types].
 destruct Types as [T11519 Types].
 have A3x := move_link q p start s (76591%num) (76592%num) (11519%num) (79208%num) (79207%num)
  (Frame (76591%num) ltac:(do 6 right; by left))
  (Frame (76592%num) ltac:(do 7 right; by left))
  (Frame (11519%num) ltac:(do 11 right; by left))
  A3.
 have [q3 [Rel3 Eff3]] := effective q p s (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) _ A3x G3.
 have [Check3 [Z3 [Sync3 Gen3]]] := medeleg_paths choices phase te s q3 p E3 W3
   T76579 T76580 T11519 Rel3 Eff3.
 split;last exact Check3.
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   exact (init_link _ _ _ _ _ _ _ A3x Reset Zero).
 -
   have B3 := step te q p s final (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) (76681%num) (12069%num) (12068%num)
    Control A3x Z3 Sync3 Gen3
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_spec_binding Drives Fits Logic.eq_refl).
   exact B3.
Qed.
Lemma evaluation choices phase previous sample (resetting:bool) states older :
 (if resetting then older = None else invariant phase older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states ->
 gates older (if resetting then None else Some previous) states ->
 invariant phase (if resetting then None else Some previous) states.
Proof.
 move=> Prior.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) in Run.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have View := CSRPortGuardWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := medeleg_initialize choices phase None _ _ _ _ _ I Init.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   exact (cycle None None choices phase te start s initial initial View
     (base start Current) Quiet (or_introl (conj Logic.eq_refl (conj Logic.eq_refl Initialized)))).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   change (invariant phase older previous) in Prior. destruct Prior as [before [Root [Rel _]]].
   unfold prev in Init. rewrite Root in Init.
   have Held := initialize choices phase before _ _ _ _ _ _ _ Rel Init.
   have Val : values (Some previous) = Some (LoCircuit.LoCircuit.current_values before).
   { unfold values. by rewrite Root. }
   rewrite Val. unfold gates in Quiet. rewrite Val in Quiet.
   apply (cycle _ _ choices phase te start s initial final View Held Quiet).
   right. exists known,raw. by split.
Qed.
Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result -> protocol choices inputs ->
 exists prior, invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) prior (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> H Protocol.
 have Original := ResetExecution.ResetExecution.generated_run_original choices inputs result H.
 apply (CSRPortPairs.CSRPortPairs.quiet_successful_run_inductive_invariant gates choices (0%num) [::lo_module_0]
   inputs result invariant); last exact Original.
 3: exact Protocol.
 - move=> sample states Init. exact (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states None Logic.eq_refl Init).
 - move=> phase index older prev sample next Prior Run.
   exact (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev sample false next older Prior Run).
Qed.

Import CSRPortALU.CSRPortALU CSRPortGuardLocal CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions.
Definition issue q s:=corresponds q 76591%num EXC (Store.acc 21023%num s) medeleg_issue (medeleg_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | None=>False
 | Some st=>let s:=LoCircuit.LoCircuit.current_values st in
   control (values older) (values prev) s /\ issue (values older) s
 end.
Definition source_protocol choices inputs:=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.
Local Notation valid:= (CSRPortGuardPolicy.CSRPortGuardPolicy.valid facts).
Lemma project q p s:valid q ->facts s ->control q p s /\ issue q s ->matched q p s.
Proof.
 move=> Old [Operands [_ [_ [_ P1]]]] [Reset L3]. split;first exact Reset.
 have [_ R3]:=medeleg_projection s Operands P1.
 exact (effect facts _ _ _ _ _ _ _ _ _ Old L3
    (fun x hx=>proj1 (medeleg_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.
Lemma bridge older prev current :
 valid (CSRPortGuardSilentHistory.values older) -> good current -> source_gates older prev current ->
 gates older prev current.
Proof.
 unfold good,source_gates,gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortGuardSilentHistory.values (Some current)).
Proof.
 unfold good,CSRPortGuardSilentHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortGuardSilentHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := CSRPortGuardLocal.evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := CSRPortGuardLocal.evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Theorem assertion30 : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ H3]]]] :=
    run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_57_30.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_30_enable lo_assert_30_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9996%num)
    CSRPortGuardRelaxed.port_type_9996).
 - change (Some (Store.acc (9996%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque C.pending C.type_env C.reg_ids S.base S.table LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma stored phase execution middle ex st:
 C.state_at [::] execution=Some ex ->C.state_at [::] middle=Some st ->
 invariant phase (Some execution) middle ->
 Store.acc 11519%num (C.next_registers st)=read (C.current_values ex) 76591%num.
Proof.
 move=> X M [a [Ra [A _]]]. rewrite M in Ra. injection Ra as E. subst a.
 unfold relation,CSRPortGuardSilentHistory.values in A. rewrite X in A.
 exact (proj2 (proj2 A) (C.current_values ex) Logic.eq_refl).
Qed.
Theorem linked_cell {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :

 invariant p1 (Some s0) s1 ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 read (lane_store u) 11519%num=read (lane_store v) 76591%num.
Proof.
 move=> Prior Eval.
 have [actual [Root [start [initial [env [Init [Frame _]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 rewrite (view_root u) in Root. have Eq:=Some_inj Root. subst actual.
 change (LoFormalCircuit.LoFormalCircuit.initialize_regs choices p2 [::] lo_module_0_stmts (C.state_at [::] s1)
 (LoFirrtl.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
 (C.input_store i2) Store.empty = Some (start,initial)) in Init.
 rewrite (view_root w) in Init.

 have Value:=CSRPortData.CSRPortData.initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ medeleg_spec_binding Init.
 have Prev:=stored _ _ _ _ _ (view_root v) (view_root w) Prior.
 unfold CSRPortData.CSRPortData.read,lane_store.
 rewrite (Frame _ (CSRPortStored.CSRPortStored.held CSRPortPhysical.CSRPortPhysical.RMedeleg)) Value Prev.
 exact (twice _).
Qed.
End RFJointMedeleg.

From NutFixed Require Import CSRPortWindow CSRPortGroupPrefix CSRPortActivity CSRPortActiveTrap
 CSRPortPlainOther CSRPortSyncEvents CSRPortDeniedGuard CSRPortIRQRoute CSRPortGuardRoute
 CSRPortOpcode CSRPortPlainAccess CSRPortFaultCommitted CSRPortInvalidForms FixedCSRAllowed
 CSRPortWritePolicy CSRPortTransactionSlim.
Module RFJointMedelegHistory.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Import RFJointMedeleg CheckerRows.CheckerRows CSRPortResetRun.CSRPortResetRun
 CSRPortResetLift.CSRPortResetLift CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions
 CSRPortData.CSRPortData CSRPortALU.CSRPortALU CSRPortGuardRoute.CSRPortGuardRoute.
Lemma idle q s:CSRPortActivity.CSRPortActivity.inactive q s -> issue q s.
Proof. move=> Off. exact (proj2 (proj2 (proj2 (ActiveGuard.silence q s Off)))). Qed.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 exact (plain _ _ _ Ready).
Qed.
Definition invGuard older current :=
 RFJointMedeleg.invariant F.Initial older current /\
 CSRPortGuardLocal.good current /\
 match older with None=>True | Some p=>CSRPortGuardLocal.good p end.
Lemma nextGuard choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invGuard older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored issue older (if flag then None else Some previous) states ->
 invGuard (if flag then None else Some previous) states.
Proof.
 case:flag.
 - move=> Eq Eval Ready Req. subst older.
   have Good:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=restore_gate _ _ _ Ready Req.
   have G:=RFJointMedeleg.bridge None None states Logic.I Good Source.
   exact (conj (RFJointMedeleg.evaluation choices phase previous sample true states None erefl Eval G) (conj Good Logic.I)).
 - move=> [Prior [Before Past]] Eval Ready Req.
   have Good:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=restore_gate _ _ _ Ready Req.
   have G:RFJointMedeleg.gates older (Some previous) states.
   { apply (RFJointMedeleg.bridge _ _ _);[|exact Good|exact Source].
     destruct older as [p|];last exact Logic.I. exact (RFJointMedeleg.good_values p Past). }
   exact (conj (RFJointMedeleg.evaluation choices phase previous sample false states older Prior Eval G) (conj Good Before)).
Qed.

Lemma blocked x s:CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 CSRPortSyncEvents.CSRPortSyncEvents.blocked s ->issue (Some x) s.
Proof.
 move=> Idle Ref.
 have Rmedeleg : medeleg_reference s = None.
 { case:Ref=>[Low|Block].
   - change (ActiveGuard.medeleg_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - exact (CSRPortDeniedGuard.CSRPortDeniedGuard.medeleg s Block). }
 have Dmedeleg : previous (Some x) medeleg_issue = None.
 { change (medeleg_issue x = None).
   unfold medeleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }

 unfold issue. rewrite Rmedeleg;left;split;[exact Dmedeleg|exact Logic.I].
Qed.
Lemma plain_dut x y :
 size (Store.acc 79019%num x) = 1 -> size (Store.acc 19671%num y) = 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->

 medeleg_issue x = if Rte.writing x then slot y 770 (ex_request x) None else None.
Proof.
 move=> Width Len Same.
 unfold medeleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset.
 change ((if active x 76042%num then None else (if Rte.strobe x 10 770 then Some (Software (ex_request x)) else None)) = if Rte.writing x then slot y 770 (ex_request x) None else None).
 rewrite /Rte.writing (Rte.select x y 10 770 ltac:(vm_compute;repeat split;reflexivity) Width Len Same).
 by case:(active x 76042%num);case:(active x 79019%num).
Qed.

Lemma foreign {choices phase states st te} (u:S.snapshot choices phase states st te) x f :
 let y:=C.current_values st in
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y ->
 size (Store.acc 79019%num x)= 1 ->size (Store.acc 19671%num y)= 12 ->
 Store.acc 78898%num x=Store.acc 19671%num y ->
 W.hit y 770=false ->issue (Some x) y.
Proof.
 move=> y Fetch Width Len Same Miss.
 have Unwritten:previous (Some x) medeleg_issue=None.
 { change (medeleg_issue x=None). rewrite (plain_dut x y Width Len Same) /slot Miss.
   by case:(Rte.writing x). }
 have Unreported:medeleg_reference y=None.
 { case Bad:(FixedCSRAllowed.FixedCSRAllowed.invalid y (CSRPortPlainAccess.CSRPortPlainAccess.mapped f)).
   - exact (CSRPortDeniedGuard.CSRPortDeniedGuard.medeleg y
      (CSRPortInvalidForms.CSRPortInvalidForms.actual u f (proj2 Fetch) Bad)).
   have No:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular u f Fetch Bad.
   rewrite (medeleg_ref y f (proj1 Fetch) No (proj2 Fetch)) /slot Miss.
   by case:(W.permit f y). }
 unfold issue. rewrite Unreported. left;split;[exact Unwritten|exact Logic.I].
Qed.
End RFJointMedelegHistory.

From NutFixed Require Import RFPortJointGuardSwitch RFPortJointIRQOrigin RFPortJointIRQStep RFPortJoint
 RFPortJointCycle RFPortJointWindow RFPortJointScoreBits RFPortCSRBinding CSRPortRS1Prior CSRPortThreeView
 CSRPortPlainWalk CSRPortPlainIdle CSRPortSyncControl CSRPortSyncCells CSRPortGuardShapeHistory
 CSRPortGuardShape CSRPortDelegationShape CSRPortReserved CSRPortGroupWalk CSRPortGroupClose CSRPortTrapPulse
 CSRPortSoftware CSRPortReadSources CSRPortOldBank CSRPortTransactionSlim CSRPortEventRequests
 CSRPortLegalBits CSRPortPhysicalEvidence CSRPortUniform FixedCSRReadResult CSRPortCompressedBank FixedCSRReadPorts FixedCSRPresence FixedCSRGuards FixedCSRXLen
 CSRPortPCResolvedViews ActualEdgeSnapshot.
Module RFJointMedelegCausal.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ProtocolRun CSRPortOpcode.CSRPortOpcode
 CSRPortData.CSRPortData CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions
 CSRPortSyncCells.CSRPortSyncCells CSRPortReserved.CSRPortReserved RFJointMedelegHistory.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Local Notation history:=RFJointMedeleg.issue.
Lemma old_read {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) f :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 selected y -> Store.acc 78898%num x=Store.acc 19671%num y ->
 FixedCSRXLen.FixedCSRXLen.rv64 y -> extract 2 2 (Store.acc 20533%num y)=[::true] ->
 CSRPortReadSources.CSRPortReadSources.gpr f x y ->
 CSRPortOldBank.CSRPortOldBank.prior x y f ->
 CSRPortTransactionSlim.CSRPortTransactionSlim.reads f x y.
Proof.
 move=> x y [n [Member Hit]] Same Mode Compressed GPR Old.
 have Addr:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y n (proj2 (FixedCSRGuards.FixedCSRGuards.address u)) Hit.
 have Good:=proj1 (supported n Member).
 have Inc:Store.acc 19671%num y \in FixedCSRPresence.FixedCSRPresence.keys.
 { rewrite Addr. exact (proj1 (andP Good)). }
 have D k:=CSRPortCompressedBank.CSRPortCompressedBank.read v u k Same Mode Inc Compressed.
 destruct f.
 - exact GPR.
 - exact (conj GPR (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRS Old)).
 - exact (conj GPR (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRC Old)).
 - exact Logic.I.
 - exact (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI Old).
 - exact (D FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI Old).
Qed.
Lemma source accept (Valid:RFJoint.proved accept) choices init start xs final y w x past f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) ->
 @RFJointIRQStep.source_window y w x past f -> CSRPortReadSources.CSRPortReadSources.gpr f x y.
Proof.
 move=> Init Log Earlier.
 have Bank:RFPortJointOperands.RFJointOperands.issued false y w [::] x past ->
   Store.acc 76039%num x=Store.acc 30773%num y.
 { move=> Issue.
   have Ref:=RFPortJointOperands.RFJointOperands.operand accept Valid choices init start xs final y w [::] x past false false Init Log Earlier Issue.
   have [p [st [a [u [Before _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [t [j [m [Prior _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Before.
   have [z [r [k [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Prior.
   have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
   have [_ [Left _]]:=CSRPortThreeView.CSRPortThreeView.ports Snap.
   have Cut:=RFPortJointBus.RFJointBus.value Snap false false.
   change (Store.acc 76039%num (lane_store v)=CSRPortThreeView.CSRPortThreeView.src (Store.acc 8356%num (lane_store v))) in Left.
   change (Store.acc 76117%num (lane_store v)=low 64 (Store.acc 8356%num (lane_store v))) in Cut.
   change (Store.acc 30773%num y=Store.acc 76117%num x) in Ref.
   rewrite Ref X Cut Left /CSRPortThreeView.CSRPortThreeView.src fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
   by rewrite low_low. }

 destruct f;try exact (fun _=>Logic.I);exact Bank.
Qed.
Section Reduction.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).

Lemma next:windows choices inputs
 (CSRPortGroupClose.CSRPortGroupClose.need history invGuard choices accept).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Short Prior.
 pose x:=lane_store v. pose y:=lane_store u.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Seq:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.

 have [Inactive Decode]:=RFJointIRQClosure.actual choices inputs result accept Run Along Events Earlier Modes
   _ _ _ _ _ _ _ _ Init Seq D.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 case:(CSRPortPlainIdle.CSRPortPlainIdle.classify y)=>[Off|[f Fetch]].
 - exact (blocked x y (Inactive Off) (CSRPortSyncEvents.CSRPortSyncEvents.unrelated _ Off)).
 have [Packet [Frame [[Same [Len Width]] [Priv Allowed]]]]:=Decode f Fetch.
 case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y 770);last exact (foreign SU x f Fetch Width Len Same Hit).
 case Bad:(CSRPortLegalBits.CSRPortLegalBits.denied y).
 - have [_ [_ [_ [_ [Wide _]]]]]:=Frame.
   have [Off Closed]:=CSRPortSoftware.CSRPortSoftware.denied_inputs SV SU f
      (RFJointIRQStep.actions v EX) Fetch Same Wide Priv Bad.
   exact (blocked x y (or_intror Off) (or_intror Closed)).
 have [Mode EarlierGPR]:=Allowed Bad.
 have Sel:List.In 770 addresses by unfold addresses;cbn [List.In];repeat first [left;reflexivity|right].
 have Selected:selected y:=ex_intro _ 770 (conj Sel Hit).
 have Addr:Store.acc 19671%num y=CSRPortUniform.CSRPortUniform.addr CSRPortUniform.CSRPortUniform.UMedeleg:=
   CSRPortPlainAccess.CSRPortPlainAccess.selected_address y 770 Len Hit.
 have L:=RFJointMedeleg.linked_cell v w u (proj1 Prior) WB.
 have DX:=CSRPortUniform.CSRPortUniform.dut SV CSRPortUniform.CSRPortUniform.UMedeleg.
 have RY:=CSRPortUniform.CSRPortUniform.reference SU CSRPortUniform.CSRPortUniform.UMedeleg.
 have Full:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite Addr. exact (Logic.eq_trans DX (Logic.eq_sym (Logic.eq_trans RY L))). }
 have OldReg:CSRPortOldBank.CSRPortOldBank.prior x y f by destruct f;try exact Logic.I;exact Full.
 have GPR:=source accept Valid _ _ _ _ _ _ _ _ _ f Init D EarlierGPR
    (RFJointIRQOrigin.operand_source Run Init Seq D f Fetch Packet).
 have Compressed:=RFJointGuardSwitch.misa Run Init Seq D.
 have Read:=old_read SV SU f Selected Same Mode Compressed GPR OldReg.
 have Match:=CSRPortTransactionSlim.CSRPortTransactionSlim.transaction v w u f
    (RFJointIRQStep.actions v EX) (RFJointIRQStep.actions u WB) Fetch Packet Read.
 have [Writable Ordinary]:=supported 770 Sel.
 have Armed:=CSRPortSoftware.CSRPortSoftware.normal SU x f 770 Frame Match Priv Bad Writable Ordinary.
 have Hold:=CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.unmasked_dut v
   CSRPortUniform.CSRPortUniform.UMedeleg (Logic.eq_trans Same Addr).
 have Keep:=CSRPortSoftware.CSRPortSoftware.passive x y f 770 76591%num Frame Read (fun _ _=>Hold).
 have Ref:=proj2 (proj2 (CSRPortGuardShapeHistory.CSRPortGuardShapeHistory.actual v w u _ start xs Init Trace EX Mid WB)).
 have Link:Store.acc 21023%num y=read x 76591%num:=Logic.eq_trans
    (CSRPortPhysical.CSRPortPhysical.current SU CSRPortPhysical.CSRPortPhysical.RMedeleg) L.
 have Shape:=eq_ind _ (CSRPortGuardShape.CSRPortGuardShape.shape exc_mask) Ref _ Link.
 have [E0 E1]:=CSRPortDelegationShape.CSRPortDelegationShape.exception (Store.acc 76591%num x) _ Shape Ref.
 have Limits:limits x y f 770 76591%num EXC 21023%num.
 { unfold limits. move=> _. case:(CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y);first exact (E1 _). exact E0. }
 have No:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch
    (CSRPortSyncControl.CSRPortSyncControl.legal y f Selected Len Bad).
 have Align:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Events _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Clear:active x 77895%num=false.
 { have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.transfer v w u Align.
   change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Pulse. by rewrite Pulse No andbF. }
 exact (GuardCells.slot x y f 770 76591%num EXC 21023%num medeleg_issue medeleg_reference
    (fun z H Clear0=>CSRPortGuardRoute.CSRPortGuardRoute.medeleg_ref z f (proj1 H) Clear0 (proj2 H))
    (CSRPortGuardRoute.CSRPortGuardRoute.medeleg_dut x y)
    Fetch (conj Same (conj Len Width)) Clear No Armed Keep Limits).
Qed.

Lemma antecedent:windows choices inputs (fun _ _ s0 s1 _ _ _=>invGuard (Some s0) s1).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 have Short:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 exact (CSRPortGroupClose.CSRPortGroupClose.before history invGuard idle nextGuard choices accept inputs result
    Run next _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Short).
Qed.
Theorem delegation:windows choices inputs RFJointGuardSwitch.needed.
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live Trap NonM.
 have Prior:=antecedent _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB.
 have Link:=RFJointMedeleg.linked_cell v w u (proj1 Prior) WB.
 have Cur:=CSRPortPhysical.CSRPortPhysical.current (ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)
   CSRPortPhysical.CSRPortPhysical.RMedeleg.
 have Equal:Store.acc 21023%num (lane_store u)=norm (Store.acc 76591%num (lane_store v)):=Logic.eq_trans Cur Link.
 by rewrite Equal.
Qed.
Lemma requests:windows choices inputs (CSRPortGroupWalk.CSRPortGroupWalk.check history).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB.
 exact (next _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB
   (Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)
   (antecedent _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)).
Qed.
Import CSRPortResetFacts.CSRPortResetFacts.
Theorem row30:
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := CSRPortResetRun.CSRPortResetRun.empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_57_30.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_30_enable lo_assert_30_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_medeleg (9997%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.

   have Req:=CSRPortGroupWalk.CSRPortGroupWalk.walk history idle choices inputs result Run Positive requests.
   exact (RFJointMedeleg.assertion30 choices inputs result Run Along
     (CSRPortResetLift.CSRPortResetLift.restore history RFJointMedeleg.source_gates restore_gate choices inputs result Run Positive Req)).
Qed.
Hypothesis PC:windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices).
Theorem mepc:
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->RFJointGuardSwitch.only_mask choices inputs result false.
Proof. exact (RFJointGuardSwitch.mepc choices inputs result accept Run Along Valid Events Earlier Modes PC delegation). Qed.
Theorem mtvec:
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->RFJointGuardSwitch.only_mask choices inputs result true.
Proof. exact (RFJointGuardSwitch.mtvec choices inputs result accept Run Along Valid Events Earlier Modes PC delegation). Qed.
End Reduction.
End RFJointMedelegCausal.
Definition medeleg_audit :=
 (@RFJointMedeleg.evaluation,
  @RFJointMedeleg.linked_cell,
  @RFJointMedelegHistory.nextGuard,
  @RFJointMedelegCausal.next,
  @RFJointMedelegCausal.antecedent,
  @RFJointMedelegCausal.delegation,
  @RFJointMedelegCausal.requests,
  @RFJointMedelegCausal.row30,
  @RFJointMedelegCausal.mepc,
  @RFJointMedelegCausal.mtvec).
Print Assumptions medeleg_audit.
