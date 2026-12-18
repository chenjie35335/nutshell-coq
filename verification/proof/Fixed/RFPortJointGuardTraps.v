From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalResetProtocol LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRPortPCResolved77 CSRPortPCClock CSRPortLog CSRPortSyncControl CSRPortCursorBase CheckerRoutes CSRPortResetType CSRIdPredicates CheckerSnapshot CheckerWiring EventPortCommit CommitPCContract RFPortProduct ForwardNodes CSRPortPCPulse CSRPortPCResolved CSRPortPCResolvedViews CSRPortTrapPC
 RFPortJointGuardSwitch RFPortJointMedeleg RFPortJointGuardVisible RFPortJointGuardOrigin
 RFPortJointIRQOrigin RFPortJointIRQStep RFPortJointThree RFPortJointWindow RFPortJoint RFPortObservation
 RFPortRun RFPortJointPC CSRPortPlainWalk CSRPortEventRequests CSRPortEventCold CSRPortEventSignal
 CSRPortTrapHistory CSRPortFaultCommitted CSRPortData ActualEdgeSnapshot CSRPortGuardIntent
 CSRPortGuardPolicy CSRPortTrapLogic RFPortJointIRQVisible.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutProof Require Import LoRootInstances LoExpressionFacts.
Module RFJointTrapCut.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts generated_lo_circuit C.pending C.reg_ids C.type_env LoFormalCircuit.LoFormalCircuit.eval_module LoFormalCircuit.LoFormalCircuit.run_circuit.
Local Notation crop:=LoFormalVerification.LoFormalVerification.prefix_inputs.
Local Notation words:=LoFormalResetProtocol.LoFormalResetProtocol.reset_words.
Lemma lookup j id inputs :
 C.lookup id (crop j inputs)=option_map (take j) (C.lookup id inputs).
Proof.
 induction inputs as [|[k values] tail IH];first reflexivity.
 change ((if id==k then Some (take j values) else C.lookup id (crop j tail))=
   option_map (take j) (if id==k then Some values else C.lookup id tail)).
 case:(id==k);first reflexivity. exact IH.
Qed.
Lemma reset j n:j<=n ->take j (words n)=words j.
Proof.
 destruct j as [|j];first by rewrite mathcomp.ssreflect.seq.take0. destruct n as [|n];first by [].
 move=> Bound. change (is_true (j<=n)) in Bound.
 change ([::true]::take j (nseq n [::false])=[::true]::nseq j [::false]).
 by rewrite (@take_nseq bits j n [::false] Bound).
Qed.
Lemma repeat_crop j n inputs:j<=n ->crop j (crop n inputs)=crop j inputs.
Proof.
 move=> Bound. unfold LoFormalVerification.LoFormalVerification.prefix_inputs.
 rewrite -map_comp. apply eq_map. move=> [k v] /=. by rewrite (@take_takel bits j n v Bound).
Qed.
Lemma along choices inputs n:
 lo_assumptions_along choices inputs ->n<=LoFormalCircuit.LoFormalCircuit.input_count inputs ->
 lo_assumptions_along choices (crop n inputs).
Proof.
 move=> Along Bound j Pos H.
 rewrite prefix_count (minn_idPl Bound) in H.
 have Hold:=Along j Pos (leq_trans H Bound).
 cbv zeta in Hold |- *. rewrite (repeat_crop j n inputs H). exact Hold.
Qed.
Theorem prefix choices inputs result xs rest:
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 samples inputs=cat xs rest ->xs<>[::] ->
 exists small ret,generated_lo_run choices small=Some ret /\
 lo_assumptions_along choices small /\ samples small=xs /\
 (forall start,ProtocolRun.initial_run choices small start <-> ProtocolRun.initial_run choices inputs start).
Proof.
 move=> Run Along Split Nonempty.
 have Count:size (samples inputs)=LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite /samples size_map size_iota.
 have Bound:size xs<=LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite -Count Split mathcomp.ssreflect.seq.size_cat leq_addr.
 have Pos:0<size xs. { destruct xs;last reflexivity. exact (False_ind _ (Nonempty Logic.eq_refl)). }
 have [Port Word]:=LoFormalResetProtocol.LoFormalResetProtocol.startup_reset_trace
    2%num choices generated_lo_circuit inputs result Run.
 have Check:LoFormalResetProtocol.LoFormalResetProtocol.check generated_lo_reset_policy generated_lo_circuit
    (crop (size xs) inputs)=true.
 { change (LoFormalResetProtocol.LoFormalResetProtocol.top_reset_input generated_lo_circuit 2%num &&
      LoFormalResetProtocol.LoFormalResetProtocol.startup_trace 2%num (crop (size xs) inputs)=true).
   rewrite Port /LoFormalResetProtocol.LoFormalResetProtocol.startup_trace
     lookup Word prefix_count (minn_idPl Bound).
   change ((take (size xs) (words (LoFormalCircuit.LoFormalCircuit.input_count inputs))==words (size xs))=true).
   by rewrite (reset _ _ Bound) eqxx. }
 have Legal:=Along (size xs) Pos Bound.
 cbv zeta in Legal.
 case Success:(LoFormalCircuit.LoFormalCircuit.run_circuit choices generated_lo_circuit (crop (size xs) inputs))=>[ret|] in Legal;
   last exact (False_ind _ Legal).
 exists (crop (size xs) inputs),ret. split.
 - by rewrite /generated_lo_run /LoFormalResetProtocol.LoFormalResetProtocol.run_circuit Check Success.
 split;first exact (along _ _ _ Along Bound).
 split.
 - by rewrite (prefix_samples _ _ Bound) Split (@take_size_cat C.sample (size xs) xs rest Logic.eq_refl).
 move=> start. by rewrite /ProtocolRun.initial_run (prefix_samples _ _ Bound)
   (positive_head_take _ _ _ _ Pos).
Qed.

End RFJointTrapCut.
Module RFJointTrapPC.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma compare_gate:S.lookup 10091%num S.table=Some true.
Proof. vm_compute. reflexivity. Qed.
Lemma gate_cast: ForwardNodes.CSRRead.hit 10657%num
 (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 9944%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma gate_body: ForwardNodes.CSRRead.hit 10091%num
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 10657%num) (@Econst VarOrder.T (Fuint 1) [::false])).
Proof. vm_compute. reflexivity. Qed.
Lemma clock_wire:check_wire S.table S.base 9944%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma clock_path:CheckerWiring.chain S.table S.base CheckerWiring.regs 1 10444%num 9944%num [::92073].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* IMCPC45ObservedFormatBoundary.enable_value with the current guard
   IDs and the canonical type table used by all_instances. *)
Lemma enable_value (s:Store.t) (valid reset_clear:bool):
 Store.acc 9959%num s=[::valid] -> Store.acc 10091%num s=[::reset_clear] ->
 C.value lo_assert_77_enable s S.canonical=[::valid&&reset_clear].
Proof.
 move=> Valid Reset.
 have TV:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have TR:=S.predicate_type _ compare_gate.
 rewrite /lo_assert_77_enable !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn[LoFirrtl.type_of_fexpr]. rewrite TV TR Valid Reset.
 by destruct valid,reset_clear.
Qed.
Lemma checked_enable_type (types:TE.env):
 TE.vtyp 9959%num types=Fuint 1 -> TE.vtyp 10091%num types=Fuint 1 ->
 L.type_of_fexpr lo_assert_77_enable types=Fuint 1.
Proof. move=> TV TR. cbn [lo_assert_77_enable L.type_of_fexpr]. rewrite TV TR. reflexivity. Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma live:
 Store.acc 10444%num s=[::false] ->
 ~~is_zero (Store.acc 9959%num s)=true ->
 enabled PC_now choices phase st.
Proof.
 move=> Cold Hit.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ gate_cast Logic.eq_refl.
 cbn [L.type_of_fexpr] in T,V. rewrite (wire snap _ _ clock_wire) in T V.
 change (TE.vtyp 10657%num te=Fuint 1) in T.
 change (Store.acc 10657%num s=C.fit (Fuint 1) (Store.acc 9944%num s)) in V.
 rewrite (path_value snap _ _ _ _ clock_path) in Cold.
 have [_ Gate]:=ForwardNodes.CSRRead.read snap _ _ gate_body Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Gate. cbn [L.type_of_fexpr] in Gate.
 rewrite T V Cold in Gate.
 change (Store.acc 10091%num s=[::true]) in Gate.
 have [_ [word [_ Eq]]]:=S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left)).
 change (Store.acc 9959%num s=C.fit (L.type_of_fexpr
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 9943%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) word) in Eq.
 cbn [L.type_of_fexpr] in Eq.
 rewrite (wire snap _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire) in Eq.
 change (Store.acc 9959%num s=C.fit (Fuint 1) word) in Eq.
 have [b B]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word.
 rewrite B in Eq. rewrite Eq in Hit.
 have Go:Store.acc 9959%num s=[::true] by rewrite Eq;move:Hit;destruct b.
 apply (proj2 (P.invalid_free_expr_true_iff_legacy choices phase [::] (F.PropertyEnable 77)
   lo_module_0_ports lo_module_0_stmts lo_assert_77_enable st Logic.eq_refl)).
 change (L.type_of_fexpr lo_assert_77_enable S.canonical=Fuint 1 /\
         C.value lo_assert_77_enable s S.canonical=[::true]).
 have Commit:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have G:=S.predicate_type _ compare_gate.
 split;last exact (enable_value _ _ _ Go Gate).
 exact (checked_enable_type S.canonical Commit G).
Qed.
(* PCOriginalComparisonView.comparison_equation, now at statement
   91783. The two wire types come from the verified row. *)
Lemma comparison_equation:
 Store.acc 10090%num s=[::Store.acc 9940%num s==Store.acc 10658%num s].
Proof.
 have Member:List.In PC_now rows.
 { change (List.In (target route_PC_now) rows).
   rewrite -all_targets. apply List.in_map. exact CSRPortPCResolved77.CSRPortPCResolved77.here. }
 have /andP [_ /andP [Left Right]]:=N.all_list_member _ _ _ _ checked Member.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _
    (S.nodes snap _ _ (present PC_now Member)) Logic.eq_refl.
 cbn [driver body PC_now NutFixed.CheckerRows.CheckerRows.lhs NutFixed.CheckerRows.CheckerRows.rhs sink] in Value.
 have DW:TE.vtyp 9940%num te=Fuint 64:=wire snap _ _ Left.
 have RW:TE.vtyp 10658%num te=Fuint 64:=wire snap _ _ Right.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite DW RW in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 have Routes:=N.all_list_member _ _ _ _ all_routes_checked CSRPortPCResolved77.CSRPortPCResolved77.here.
 have [Lft Rgt]:=routed_operands snap route_PC_now Routes.
 have SL:size (Store.acc (lhs PC_now) s)= 64 by rewrite Lft fit_uint_low size_low.
 have SR:size (Store.acc (rhs PC_now) s)= 64 by rewrite Rgt fit_uint_low size_low.
 rewrite SL SR maxnn subnn !zext0 in Value. exact Value.
Qed.
Lemma necessity:
 enabled PC_now choices phase st -> property PC_now choices phase states ->
 Store.acc 9940%num s=Store.acc 10658%num s.
Proof.
 move=> On Property.
 have H:=proj1 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts (number PC_now) choices phase (enable PC_now)
   (@Eref VarOrder.T (sink PC_now)) states nutcore_top_lookup nutcore_instance_free) Property.
 rewrite (S.root snap) in H.
 have Good:=proj2 (H On).
 change (Some (Store.acc 10090%num s)=Some [::true]) in Good.
 rewrite comparison_equation in Good.
 case E:(Store.acc 9940%num s==Store.acc 10658%num s) in Good;first exact (eqP E).
 discriminate Good.
Qed.
Theorem exact_sources:
 enabled PC_now choices phase st ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices phase states <->
  C.fit (Fuint 64) (Store.acc 8988%num s)=C.fit (Fuint 64) (Store.acc 11601%num s)).
Proof.
 move=> On.
 have InList:=CSRPortPCResolved77.CSRPortPCResolved77.here.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked InList.
 have [Left Right]:=routed_operands snap route_PC_now Checked.
 split;last by move=> Equal;apply (from_sources snap route_PC_now InList).
 move=> Prop77.
 have E:=necessity On Prop77.
 change (Store.acc (lhs (target route_PC_now)) s=Store.acc (rhs (target route_PC_now)) s) in E.
 rewrite Left Right in E. exact E.
Qed.
End Snap.
(* The checker equation itself is independent of any earlier PC or
   operand invariant. The width argument is the WB binding at 94132. *)
Theorem observed_value choices inputs result initial u w past:
 generated_lo_run choices inputs=Some result ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) (u::w::past) ->
 fires w=true ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
  <-> Store.acc 19147%num u=head w).
Proof.
 move=> Run Log Fired.
 have [p [prev [i [uv [Tail [U [P Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Cut:samples inputs=cat p [::i] by rewrite P cats1.
 have Root:=view_root uv.
 have [st [te Snap]]:=S.observed choices inputs result Run.
 rewrite (S.root Snap) in Root. have H:=Some_inj Root. subst st.
 subst u w.
 have Enable:=Logic.eq_trans (proj2 (pulse wv uv)) Fired.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset uv _ _ p [::] Run Cut Eval.
 have Nonempty:(size p==0)=false by rewrite (RFJointPC.length _ _ _ _ _ Tail).
 rewrite Nonempty in Reset.
 have Cold:Store.acc 10444%num (lane_store uv)=[::false].
 { unfold lane_store in Reset |- *. rewrite (path_value Snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.master) Reset.
   reflexivity. }
 have [Left Right]:=exact_sources Snap (live Snap Cold Enable).
 have Commit:=CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ wv uv.
 have Arch:=path_value Snap _ _ _ _ RFJointPC.ref_path.
 change (Store.acc 8988%num (lane_store uv)=head (lane_store wv)) in Commit.
 unfold lane_store in Commit |- *.
 split.
 - move=> OK. have Equal:=Left OK.
   rewrite Commit -Arch /head pc_fit in Equal. exact (Logic.eq_sym Equal).
 move=> Next. apply Right. rewrite Commit -Arch Next /head pc_fit. reflexivity.
Qed.
Lemma replay choices small ret start xs final stores:
 generated_lo_run choices small=Some ret -> samples small=xs ->
 ProtocolRun.initial_run choices small start ->
 RFObservation.logged choices start xs final stores ->
 RFObservation.logged choices start (samples small) (C.final_state ret) stores.
Proof.
 move=> Run Eq Init Trace.
 have [st [other [_ [[initial [First Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have Same:initial=start.
 { unfold ProtocolRun.initial_run in First,Init. exact (Some_inj (Logic.eq_trans (Logic.eq_sym First) Init)). }
 subst initial. rewrite -Eq in Trace.
 have E:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Trace Log.
 by rewrite E.
Qed.

End RFJointTrapPC.
Module RFJointGuardMaskLast.
Import CheckerRows.CheckerRows RFJointGuardLedger RFJointGuardOrigin
 CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortData.CSRPortData
 LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
(* These tests are about the latest effective update of each bit.
   A masked reference software write never replaces the retained bit.
   In contrast to the induction premise, a later write can hide an
   earlier discrepancy here. *)
Definition issued_bit b i s:=
 if CSRPortTrapLogic.CSRPortTrapLogic.reset s then Some false else
 match RFJointGuardLedger.issued b s with
 | Some (Software req)=>Some (RFJointIRQOperands.requested i req)
 | Some (Trap pc)=>Some (nth false pc i)
 | None=>None end.
Definition retained (b:bool) stores :=
 if b then false else
 match stores with
 | [::]=>false
 | y::past=>if machine y then nth false (Store.acc 19147%num y) 0 else recent past
 end.
Definition last b i stores :=
 LatestVisibleWrite.latest (issued_bit b i) (fun a=>a) false (behead (behead stores)).
Lemma driven b i s:i<64 -> dport b i s=issued_bit b i s.
Proof.
 move=> N. rewrite /issued_bit /dport. case:(CSRPortTrapLogic.CSRPortTrapLogic.reset s);first reflexivity.
 case:(RFJointGuardLedger.issued b s)=>[[req|pc]|];try reflexivity.
 exact (f_equal (@Some bool) (RFJointIRQOperands.request_bit i req N)).
Qed.
Lemma driven_history b i stores:i<64 ->nth false (core b (behead (behead stores))) i=last b i stores.
Proof.
 move=> N. rewrite (dut_bit _ _ _ N) /last.
 elim:(behead (behead stores))=>[|x older IH];first reflexivity.
 cbn [LatestVisibleWrite.latest]. by rewrite (driven _ _ _ N) IH.
Qed.
Lemma no_pc q:RFJointGuardOrigin.trap q=None ->
 (match q with Some (Trap pc)=>Some (nth false pc 1)|_=>None end)=None.
Proof. by case:q=>[[op|pc]|]. Qed.
Lemma current b stores:nth false (visible b stores) (offset b)=retained b stores.
Proof.
 have N:offset b<64 by destruct b;reflexivity.
 case:stores=>[|x older];first by destruct b;apply reset_zero.
 rewrite /visible /report (from_spec b _ _ _ N) (prior_bit b older).
 have E:=raw_reference b (false,x).
 change (pulse (checked_bit b (offset b)) (reported b x)=exception_source b (false,x)) in E.
 destruct b.
 - change (pulse (checked_bit true (offset true)) (reported true x)=
      match CSRPortGuardIntent.Instructions.mtvec_reference x with Some (Trap pc)=>Some (nth false pc 1)|_=>None end) in E.
   rewrite E (no_pc _ (RFJointGuardOrigin.mtvec x)). reflexivity.
 change (pulse (checked_bit false (offset false)) (reported false x)=
      trap (CSRPortGuardIntent.Instructions.mepc_reference x)) in E.
 rewrite E RFJointGuardOrigin.mepc /retained. case:(machine x);reflexivity.
Qed.

Lemma mask_source b stores:protected_bit b stores <-> last b (offset b) stores=retained b stores.
Proof.
 have N:offset b<64 by destruct b;reflexivity.
 rewrite -(driven_history _ _ _ N) -(current b stores) (dut_bit _ _ _ N) (ref_output _ _ _ N).
 have Eq:LatestVisibleWrite.latest (rport b (offset b)) (fun a=>a) false (samples_at_output stores)=
         LatestVisibleWrite.latest (exception_source b) (fun a=>a) false (samples_at_output stores).
 { elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
   cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH. }
 rewrite Eq. exact (iff_sym (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
Qed.
Definition scope b choices inputs result:=
 forall start stores state,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state ->
 last b (offset b) stores=retained b stores.
Lemma equivalent b choices inputs result:RFJointGuardSwitch.only_mask choices inputs result b <->
 scope b choices inputs result.
Proof.
 split;move=> Source start stores state Init Log Root On.
 - exact (proj1 (mask_source b stores) (Source start stores state Init Log Root On)).
 exact (proj2 (mask_source b stores) (Source start stores state Init Log Root On)).
Qed.
End RFJointGuardMaskLast.
Module RFJointGuardTraps.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCPulse.CSRPortPCPulse
 CSRPortData.CSRPortData RFJointGuardLedger RFJointGuardSwitch.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation ctrl:=CSRPortSyncControl.CSRPortSyncControl.control.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
(* Row 77 at each prefix ending in an actual synchronous trap.  This
   does not inspect the succession of predicted or retired targets. *)
Definition checks choices inputs:=
 windows choices inputs (fun start path _ _ _ _ y =>
 active y 11610%num=true -> active y 19315%num=true ->
 forall small ret,generated_lo_run choices small=Some ret ->
 samples small=path ->ProtocolRun.initial_run choices small start ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (LoFormalCircuit.LoFormalCircuit.observation_phase small) (C.final_state ret)).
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

Theorem exact_traps:checks choices inputs <->
 windows choices inputs CSRPortPCResolvedViews.CSRPortPCResolvedViews.target.
Proof.
 suff Common:windows choices inputs (fun start path _ _ _ x y =>
    active y 11610%num=true ->active y 19315%num=true ->
    forall small ret,generated_lo_run choices small=Some ret ->
    samples small=path ->ProtocolRun.initial_run choices small start ->
    (lo_assert_backend_wbu_checker_checker_assert_10_77 choices
        (LoFormalCircuit.LoFormalCircuit.observation_phase small) (C.final_state ret)
     <-> CSRPortPCResolvedViews.CSRPortPCResolvedViews.target start path start start start x y)).
 { split.
   - move=> Checked start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live Fault.
     have Seq:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
     have Nonempty:rcons (rcons (rcons xs i) j) k<>[::] by move=> E;have Q:=f_equal (@size C.sample) E;rewrite size_rcons in Q.
     have [small [ret [Short [_ [Eq Ret]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Seq Nonempty.
     have First:=proj2 (Ret start) Init.
     exact (proj1 (Common _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live Fault _ _ Short Eq First)
       (Checked _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live Fault _ _ Short Eq First) Live Fault).
   move=> Match start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live Fault small ret Short Eq First.
   exact (proj2 (Common _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB Live Fault _ _ Short Eq First)
      (Match _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB)). }
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB Live Fault small ret Short Eq First.
 have [st [_ [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 have [past [Old _]]:=RFObservation.from_history _ _ _ _ _ Hist.
 have A:=RFObservation.append _ _ _ _ _ _ _ _ Old EX (view_root v).
 have B:=RFObservation.append _ _ _ _ _ j s1 _ A ltac:(by rewrite size_rcons) (view_root w).
 have D:=RFObservation.append _ _ _ _ _ k s2 _ B ltac:(by rewrite !size_rcons) (view_root u).
 have Fire:=Logic.eq_trans (Logic.eq_sym (proj1 (CSRPortPCPulse.CSRPortPCPulse.pulse w u))) Live.
 have On:is_zero (Store.acc 11610%num (lane_store u))=false.
 { unfold active in Live. by move:Live;case:(is_zero _). }
 have Project:=RFJointTrapPC.replay _ _ _ _ _ _ _ Short Eq First D.
 have E:=RFJointTrapPC.observed_value _ _ _ _ _ _ _ Short Project Fire.
 rewrite /CSRPortPCResolved.CSRPortPCResolved.head (CSRPortPCResolvedViews.CSRPortPCResolvedViews.back v w u On) in E.
 have High:=CSRPortTrapPC.CSRPortTrapPC.high (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 split.
 - move=> OK _ _. exact (Logic.eq_trans (proj1 E OK) High).
 move=> Goal. exact (proj2 E (Logic.eq_trans (Goal Live Fault) (Logic.eq_sym High))).
Qed.
Hypothesis Row77:checks choices inputs.
Lemma control:windows choices inputs (fun _ _ _ _ _ x y=>ctrl x y).
Proof.
 move=> start prefix a j k rest older s0 s1 s2 v w u Init Split Exec EX Mid WB.
 pose x:=lane_store v. pose y:=lane_store u.
 have Align:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Events
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Warm [_ [_ [Trap Decision]]]]:=CSRPortEventCold.CSRPortEventCold.actual
   _ _ _ Run _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have [Active NoIRQ]:=Trap Align.
 have XL:=CSRPortTrapHistory.CSRPortTrapHistory.actual _ _ _ Run
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Prev:=Earlier _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Mode:=Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB Prev.
 have D:=RFJointMedelegCausal.delegation choices inputs result accept Run Along Valid Events Earlier Modes _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have Match:=proj1 exact_traps Row77
   _ _ _ _ _ _ _ _ _ _ v w u Init Split Exec EX Mid WB.
 have SV:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have SU:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap u.
 change (active x 77895%num=(active y 11610%num && active y 19315%num)) in Active.
 change (ctrl x y).
 split.
 - case Live:(active y 11610%num);last first.
   { left. split;first by rewrite Active Live. by rewrite Live. }
   case Fault:(active y 19315%num);last first.
   { left. split;first by rewrite Active Fault andbF. exact (fun _=>Fault). }
   right. split;first exact (Warm Live). split;first exact Live.
   have Same:=destination SV SU Align (NoIRQ Live) Live (Mode Live) (D Live Fault).
   have Sel:=Logic.eq_trans Same (CSRPortEventSignal.CSRPortEventSignal.delegated y (XL Live Fault)).
   have Actual:active x 77895%num=true by rewrite Active Live Fault.
   have Raised:=Logic.eq_trans (Logic.eq_sym Decision) Fault.
   exact (conj (proj1 Align Live) (conj (NoIRQ Live) (conj Actual
      (conj Raised (conj Sel (conj (XL Live Fault) (Match Live Fault))))))).
 move=> f Fetch Allowed.
 have Good:active y 19315%num=false:=CSRPortFaultCommitted.CSRPortFaultCommitted.regular SU f Fetch Allowed.
 split;first by rewrite Active Good andbF. exact (fun _=>Good).
Qed.
Lemma inductive_bit b i start:ProtocolRun.initial_run choices inputs start ->
 i<64 ->i<>offset b ->
 forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest ->covered b i stores.
Proof.
 move=> Init N Other. elim=>[|y stores IH] xs final rest Log At;first reflexivity.
 destruct stores as [|w [|x past]].
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 - exact (cold Init _ _ _ _ _ Log Logic.eq_refl).
 have [p [prev [a [u [Before [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Prior:=IH p prev (a::rest) Before Split.
 have Decode:=RFJointIRQClosure.actual choices inputs result accept Run Along Events Earlier Modes
    _ _ _ _ _ _ _ _ Init At Log.
 have Ctrl:ctrl x y.
 { have [pre [s [r [s0 [m [s1 [k [v [wv [uv [X [W [U [Seq [Exec [Ev [Ew [Eu Tail]]]]]]]]]]]]]]]]]]:=
     RFJointThree.window _ _ _ _ _ _ _ _ _ _ At Log.
   subst x w y. exact (control _ _ _ _ _ _ _ _ _ _ v wv uv Init Seq Exec Ev Ew Eu). }
 exact (step Run Init At Log _ Valid b i N Other Decode Ctrl Prior).
Qed.
Theorem reduce b:
 CheckerRows.CheckerRows.property (line b) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)
 <->RFJointGuardSwitch.only_mask choices inputs result b.
Proof.
 refine (iff_trans (run_iff b _ _ _ Run) _).
 split;move=> Rows start stores state Init Log Root On.
 - exact (necessary b stores (Rows start stores state Init Log Root On)).
 move=> i N.
 apply (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)).
 case:(boolP (i==offset b))=>[/eqP ->|Other].
 - have Last:=proj2 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _)
     (Rows start stores state Init Log Root On).
   rewrite Last. elim:(samples_at_output stores)=>[|entry tail IH];first reflexivity.
   cbn [LatestVisibleWrite.latest]. by rewrite raw_reference IH.
 rewrite -(dut_bit _ _ _ N) -(ref_output _ _ _ N).
 exact (inductive_bit b i start Init N (fun E=>negP Other (introT eqP E))
     _ _ _ [::] Log (Logic.eq_sym (cats0 _))).
Qed.

End Reduction.
Section Joint.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution)
 (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Earlier:windows choices inputs (fun start path _ _ final _ _=>
 RFJointIRQClosure.before choices accept start path final).
Hypothesis Modes:windows choices inputs (RFJointIRQClosure.mode choices accept).
(* Trap observations are original row 77 on actual prefixes and are
   retained on both sides. Only the Guard rows are evaluated at the end. *)
Theorem joint:
 (checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (checks choices inputs /\ RFJointGuardMaskLast.scope false choices inputs result /\
     RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 have M PC b:=iff_trans (reduce choices inputs result accept Run Along Valid Events Earlier Modes PC b)
     (RFJointGuardMaskLast.equivalent b choices inputs result).
 split;move=> [PC [E T]].
 - exact (conj PC (conj (proj1 (M PC false) E) (proj1 (M PC true) T))).
 exact (conj PC (conj (proj2 (M PC false) E) (proj2 (M PC true) T))).
Qed.
End Joint.
End RFJointGuardTraps.
From NutFixed Require Import RFPortReference RFPortTypes RFPortEffect RFPortAssertions RFPortIMC RFPortJointActive RFPortJointCycle CSRPortLegalBits.
Module RFJointGuardEarlier.
Import ReferenceLayout ReferenceTypes RFObservation.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Import CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples ActualFlatEdgeView ActualRegisterLane
 CSRPortPCPulse.CSRPortPCPulse ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition ids:seq (VarOrder.T*VarOrder.T):=[::
 (10087%num,10651%num);
 (10085%num,10648%num);
 (10083%num,10645%num);
 (10081%num,10642%num);
 (10079%num,10639%num);
 (10077%num,10636%num);
 (10075%num,10633%num);
 (10073%num,10630%num);
 (10071%num,10627%num);
 (10069%num,10624%num);
 (10067%num,10621%num);
 (10065%num,10618%num);
 (10063%num,10615%num);
 (10061%num,10612%num);
 (10059%num,10609%num);
 (10057%num,10606%num);
 (10055%num,10603%num);
 (10053%num,10600%num);
 (10051%num,10597%num);
 (10049%num,10594%num);
 (10047%num,10591%num);
 (10045%num,10588%num);
 (10043%num,10585%num);
 (10041%num,10582%num);
 (10039%num,10579%num);
 (10037%num,10576%num);
 (10035%num,10573%num);
 (10033%num,10570%num);
 (10031%num,10567%num);
 (10029%num,10564%num);
 (10027%num,10561%num)].
Definition pair e:=nth (0%num,0%num) ids (index e).-1.
Definition test g:=@Eprim_binop VarOrder.T Band
 (@Eprim_binop VarOrder.T Band
   (@Eprim_binop VarOrder.T Band (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T 9959%num))
    (@Eref VarOrder.T g)) (@Econst VarOrder.T (Fuint 1) [::true]).
Definition cast j:=@Ecast VarOrder.T AsUInt (@Eref VarOrder.T j).
Definition clear j:=@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T j) (@Econst VarOrder.T (Fuint 1) [::false]).
Definition checks e:=
 (S.lookup (pair e).1 S.table==Some true) &&
 (ForwardNodes.CSRRead.hit (pair e).2 (cast 9944%num) &&
  ForwardNodes.CSRRead.hit (pair e).1 (clear (pair e).2)).
Lemma valid:all checks lanes.
Proof. vm_compute. reflexivity. Qed.
Lemma shapes:map (fun e=>enable (target (path e))) lanes=map (fun e=>test (pair e).1) lanes.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module lanes.
Lemma typed (types:TE.env) g:
 TE.vtyp 9959%num types=Fuint 1 -> TE.vtyp g types=Fuint 1 ->
 L.type_of_fexpr (test g) types=Fuint 1.
Proof. move=> TV TR. cbn [test L.type_of_fexpr]. rewrite TV TR. reflexivity. Qed.
Lemma value_at (types:TE.env) g s:
 TE.vtyp 9959%num types=Fuint 1 ->TE.vtyp g types=Fuint 1 ->
 Store.acc 9959%num s=[::true] -> Store.acc g s=[::true] ->
 C.value (test g) s types=[::true].
Proof.
 move=> TV TR Go Gate.
 rewrite /test !value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal.
 cbn [L.type_of_fexpr]. rewrite TV TR Go Gate. reflexivity.
Qed.
Lemma bits g s:
 S.lookup g S.table=Some true ->Store.acc 9959%num s=[::true] ->Store.acc g s=[::true] ->
 L.type_of_fexpr (test g) S.canonical=Fuint 1 /\ C.value (test g) s S.canonical=[::true].
Proof.
 move=> Mark Go Gate.
 have TV:TE.vtyp 9959%num S.canonical=Fuint 1:=CSRPortResetType.CSRPortResetType.commit_type.
 have TR:=S.predicate_type _ Mark.
 exact (conj (typed _ _ TV TR) (value_at _ _ _ TV TR Go Gate)).
Qed.
Local Transparent S.base.
Lemma checked {choices phase states st te} (snap:S.snapshot choices phase states st te) e:
 let s:=C.current_values st in
 List.In e lanes ->Store.acc 10444%num s=[::false] ->~~is_zero (Store.acc 9959%num s)=true ->
 enabled (target (path e)) choices phase st.
Proof.
 move=> s Member Cold Hit.
 have /andP[/eqP Mark /andP[Cast Body]]:=N.all_list_member _ _ _ _ valid Member.
 have [T V]:=ForwardNodes.CSRRead.read snap _ _ Cast Logic.eq_refl.
 unfold cast in T,V. cbn [L.type_of_fexpr] in T,V. rewrite (wire snap _ _ RFJointTrapPC.clock_wire) in T V.
 change (TE.vtyp (pair e).2 te=Fuint 1) in T.
 change (Store.acc (pair e).2 s=C.fit (Fuint 1) (Store.acc 9944%num s)) in V.
 rewrite (path_value snap _ _ _ _ RFJointTrapPC.clock_path) in Cold.
 have [_ Gate]:=ForwardNodes.CSRRead.read snap _ _ Body Logic.eq_refl.
 unfold clear in Gate. rewrite value_binary value_ref value_literal in Gate. cbn [L.type_of_fexpr] in Gate.
 unfold s in V,Cold. rewrite T V Cold in Gate.
 change (Store.acc (pair e).1 s=[::true]) in Gate.
 have [_ [word [_ Eq]]]:=S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left)).
 change (Store.acc 9959%num s=C.fit (L.type_of_fexpr
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 9943%num) (@Econst VarOrder.T (Fuint 1) [::true])) te) word) in Eq.
 cbn [L.type_of_fexpr] in Eq.
 rewrite (wire snap _ _ CSRPortCursorBase.CSRPortCursorBase.enable_wire) in Eq.
 change (Store.acc 9959%num s=C.fit (Fuint 1) word) in Eq.
 have [b B]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word.
 rewrite B in Eq. rewrite Eq in Hit.
 have Go:Store.acc 9959%num s=[::true] by rewrite Eq;move:Hit;destruct b.
 have BodyEq:=mapped _ _ _ _ _ shapes e Member.
 unfold enabled. rewrite BodyEq.
 apply (proj2 (P.invalid_free_expr_true_iff_legacy choices phase [::] (F.PropertyEnable (number (target (path e))))
   lo_module_0_ports lo_module_0_stmts (test (pair e).1) st Logic.eq_refl)).
 have Done:=bits (pair e).1 s Mark Go Gate.
 unfold S.canonical,S.base in Done. exact Done.
Qed.
Lemma current choices inputs result start u w past e:
 generated_lo_run choices inputs=Some result ->
 logged choices start (samples inputs) (C.final_state result) (u::w::past) ->
 List.In e lanes -> RFJointActive.valid u ->exists st,C.state_at [::] (C.final_state result)=Some st /\
 enabled (target (path e)) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) st.
Proof.
 move=> Run Log In Live.
 have [p [prev [i [uv [Tail [U [P Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Cut:samples inputs=cat p [::i] by rewrite P cats1.
 have Root:=view_root uv.
 have [st [te Snap]]:=S.observed choices inputs result Run.
 rewrite (S.root Snap) in Root. have H:=Some_inj Root. subst st.
 subst u w. have Fired:=Logic.eq_trans (Logic.eq_sym (proj1 (pulse wv uv))) (negbT Live).
 have Enable:=Logic.eq_trans (proj2 (pulse wv uv)) Fired.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset uv _ _ p [::] Run Cut Eval.
 have Nonempty:(size p==0)=false by rewrite (RFJointPC.length _ _ _ _ _ Tail).
 rewrite Nonempty in Reset.
 have Cold:Store.acc 10444%num (lane_store uv)=[::false].
 { unfold lane_store in Reset |- *. rewrite (path_value Snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.master) Reset.
   reflexivity. }
 exists (view_state uv). exact (conj (S.root Snap) (checked Snap e In Cold Enable)).
Qed.
Local Transparent lanes.
Lemma lane choices inputs result e: RFIMC.nonzero_gprs choices inputs result ->List.In e lanes ->
 property (target (path e)) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> G In.
 have All:List.Forall (fun e=>property (target (path e)) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result)) lanes.
 { unfold RFIMC.nonzero_gprs in G.
   move:G=> [H31 [H30 [H29 [H28 [H27 [H26 [H25 [H24 [H23 [H22 [H21 [H20 [H19 [H18 [H17 [H16 [H15 [H14 [H13 [H12 [H11 [H10 [H9 [H8 [H7 [H6 [H5 [H4 [H3 [H2 H1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].

   constructor;first exact H1.
   constructor;first exact H2.
   constructor;first exact H3.
   constructor;first exact H4.
   constructor;first exact H5.
   constructor;first exact H6.
   constructor;first exact H7.
   constructor;first exact H8.
   constructor;first exact H9.
   constructor;first exact H10.
   constructor;first exact H11.
   constructor;first exact H12.
   constructor;first exact H13.
   constructor;first exact H14.
   constructor;first exact H15.
   constructor;first exact H16.
   constructor;first exact H17.
   constructor;first exact H18.
   constructor;first exact H19.
   constructor;first exact H20.
   constructor;first exact H21.
   constructor;first exact H22.
   constructor;first exact H23.
   constructor;first exact H24.
   constructor;first exact H25.
   constructor;first exact H26.
   constructor;first exact H27.
   constructor;first exact H28.
   constructor;first exact H29.
   constructor;first exact H30.
   constructor;first exact H31.
   constructor. }
 exact (proj1 (List.Forall_forall _ _) All e In).
Qed.

(* An acceptance witness for strictly shorter prefixes. Its validity is
   immediate. Its occurrence follows from real enabled GPR comparisons. *)
Definition accept:RFJoint.rule:=fun e u w older=>
 low 64 (Store.acc (RFEffect.reference_source e u) u)=source (latest (index e) (w::older)).
Lemma proved:RFJoint.proved accept.
Proof. move=> choices start xs states e w past phase sample final v Log Good. exact Good. Qed.
Definition previous choices inputs:=
 forall small ret j rest,generated_lo_run choices small=Some ret ->
 lo_assumptions_along choices small ->samples inputs=cat (samples small) (j::rest) ->
 (forall base,ProtocolRun.initial_run choices small base <-> ProtocolRun.initial_run choices inputs base) ->
 RFIMC.nonzero_gprs choices small ret.
Lemma real choices inputs result start u w past e:
 generated_lo_run choices inputs=Some result -> ProtocolRun.initial_run choices inputs start ->
 logged choices start (samples inputs) (C.final_state result) (u::w::past) ->
 List.In e lanes -> RFJointActive.valid u -> RFIMC.nonzero_gprs choices inputs result ->
 accept e u w past.
Proof.
 move=> Run Init Log Member Live Rows.
 have Compare:=lane _ _ _ e Rows Member.
 have [state [Root On]]:=current _ _ _ _ _ _ _ _ Run Log Member Live.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have [observed [entries [Recorded [[base [Old D]] Values]]]]:=generated_observation _ _ _ Run.
 rewrite (S.root Snap) in Recorded. have SameSt:=Some_inj Recorded. subst observed.
 unfold ProtocolRun.initial_run in Init,Old.
 have SameStart:=Some_inj (Logic.eq_trans (Logic.eq_sym Init) Old). subst base.
 have SameLog:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log D. subst entries.

 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Last:=view_root uv. rewrite (S.root Snap) in Last.
 have Ended:u=C.current_values st by rewrite U /lane_store (Some_inj Last).
 clear U. subst u.
 have [_ [_ [Port Size]]]:=RFEffect.facts e Member.
 have Route:=RFAssertions.routed e Member.
 have Checked:=N.all_list_member _ _ _ _ all_routes_checked Route.
 have [Left Right]:=routed_operands Snap (path e) Checked.
 have Row:List.In (target (path e)) rows.
 { rewrite -all_targets. apply List.in_map. exact Route. }
 have LW:size (Store.acc (lhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Left fit_uint_low size_low. }
 have RW:size (Store.acc (rhs (target (path e))) (C.current_values st))=width (target (path e)).
 { by rewrite Right fit_uint_low size_low. }
 have Idx:List.In (index e) (iota 1 31).
 { rewrite -ReferenceLayout.indices. exact (List.in_map index lanes e Member). }
 have Eq:=proj1 (CheckerRowsExact.CheckerRowsExact.property_iff Snap _ Row LW RW) Compare On.
 rewrite Left Right Port Size (Values _ Idx) (fit_at_width _ _ (source_width _)) (RFEffect.effect Snap e Member) in Eq.
 exact (Logic.eq_sym Eq).
Qed.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section Strict.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq (seq bool))) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis History:previous choices inputs.
Lemma prior start xs states stores:
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states stores ->
 forall j rest,samples inputs=cat xs (j::rest) ->RFJointCycle.all_before accept stores.
Proof.
 move=> Init Log. induction Log as [|prefix prev past i cur st Tail IH Eval Root].
 - move=> j rest Cut e In. exact Logic.I.
 move=> j rest Cut e In.
 have Pre:samples inputs=cat prefix (i::j::rest) by rewrite Cut cat_rcons.
 split;first exact (IH _ _ Pre e In).
 move=> _ _. have D:=RFObservation.append _ _ _ _ _ _ _ _ Tail Eval Root.
 apply (RFJointActive.step accept e _ _ _ _ _ _ _ Init D).
 destruct past as [|w [|x older]].
 - exact Logic.I.
 - exact Logic.I.
 move=> Live _ _ _. right.
 have NE:rcons prefix i<>[::].
 { move=> E. have Q:=f_equal (@size C.sample) E. rewrite size_rcons in Q. discriminate Q. }
 have [small [ret [Short [Legal [Eq First]]]]]:=RFJointTrapCut.prefix _ _ _ _ _ Run Along Cut NE.
 have Base:=proj2 (First start) Init.
 have Project:=RFJointTrapPC.replay _ _ _ _ _ _ _ Short Eq Base D.
 have Split:samples inputs=cat (samples small) (j::rest) by rewrite Eq.
 exact (real _ _ _ _ _ _ _ _ Short Base Project In Live (History _ _ _ _ Short Legal Split First)).
Qed.
Theorem earlier:windows choices inputs (fun start path _ _ final _ _ =>
 RFJointIRQClosure.before choices accept start path final).
Proof.
 move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB a older Log.
 have [p [s [z [view [Old [_ [Eq _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=cat (rcons (rcons (rcons xs i) j) k) tail by rewrite Cut !cat_rcons.
 rewrite Eq cat_rcons in Split. exact (prior _ _ _ _ Init Old z tail Split).
Qed.
End Strict.
Definition modes choices inputs:=windows choices inputs (fun _ _ _ _ _ x y =>
 CSRPortData.CSRPortData.active y 11610%num=true ->CSRPortLegalBits.CSRPortLegalBits.privilege_prior x y).
Section All.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq (seq bool))) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Mode:modes choices inputs.
Lemma privileges:windows choices inputs (RFJointIRQClosure.mode choices accept).
Proof. move=> start xs i j k tail prev s0 s1 s2 v w u Init Cut Trace EX Mid WB _.
 exact (Mode _ _ _ _ _ _ _ _ _ _ v w u Init Cut Trace EX Mid WB). Qed.
Theorem joint:
 (previous choices inputs /\ RFJointGuardTraps.checks choices inputs /\
  lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result) /\
  lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result))
 <-> (previous choices inputs /\ RFJointGuardTraps.checks choices inputs /\
      RFJointGuardMaskLast.scope false choices inputs result /\
      RFJointGuardMaskLast.scope true choices inputs result).
Proof.
 split.
 - move=> [Old [PC [_ Both]]]. split;first exact Old.
   exact (proj1 (RFJointGuardTraps.joint choices inputs result accept Run Along proved Events
      (earlier choices inputs result Run Along Old) privileges) (conj PC Both)).
 move=> [Old [PC Masks]].
 have Past:=earlier choices inputs result Run Along Old.
 have Both:=proj2 (RFJointGuardTraps.joint choices inputs result accept Run Along proved Events Past privileges) (conj PC Masks).
 have Row:=RFJointMedelegCausal.row30 choices inputs result accept Run Along proved Events Past privileges.
 exact (conj Old (conj PC (conj Row (proj2 Both)))).
Qed.
End All.
End RFJointGuardEarlier.

Definition guard_traps_audit:=
 (@RFJointTrapCut.prefix,
  @RFJointTrapPC.exact_sources,
  @RFJointTrapPC.observed_value,
  @RFJointGuardMaskLast.mask_source,
  @RFJointGuardTraps.exact_traps,
  @RFJointGuardTraps.control,
  @RFJointGuardTraps.inductive_bit,
  @RFJointGuardTraps.reduce,
  @RFJointGuardTraps.joint,
  @RFJointGuardEarlier.proved,
  @RFJointGuardEarlier.real,
  @RFJointGuardEarlier.prior,
  @RFJointGuardEarlier.earlier,
  @RFJointGuardEarlier.joint).
Print Assumptions guard_traps_audit.
