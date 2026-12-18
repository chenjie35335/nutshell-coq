From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 EventPortCommit CheckerWiring MemoryLaneReference CSRPortResetFacts CSRPortResetWarm
 RFPortObservation ForwardNodes MemoryDataQueuePorts MemoryWidthQueue MemoryWidthHistory
 MemoryWidthSignal MemoryWidthMatch MemoryWidthLaunch MemoryWidthSame MemoryWidthEX MemoryWidthScope MemoryWidthReference MemoryDataSizes.
Module MemoryWidthOwner.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 MemoryDataQueuePorts.MemoryDataQueuePorts MemoryWidthHistory MemoryWidthQueue MemoryWidthSignal.
Local Notation active:=(ForwardNodes.CSRRead.enabled).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Fixpoint newest (stores:seq Store.t):option Store.t:=
 match stores with
 | [::]=>None
 | x::past=>if active x 1835%num || active x 1852%num then Some x else newest past
 end.
Definition response load x past:=if current load x then newest past else None.
Fixpoint buffered load (stores:seq Store.t):option Store.t:=
 match stores with
 | [::]=>None
 | x::past=>if active x (fire (port load)) then response load x past else buffered load past
 end.
Definition owner load stores:=
 match stores with
 | [::]=>None
 | x::past=>if active x (empty load) then response load x past else buffered load past
 end.
Definition width_of (o:option Store.t):=match o with
 | Some x=>MemoryWidthEX.code x++[::false]
 | None=>[::] end.
Definition encoded s:=Store.acc 101%num s=MemoryWidthEX.code s++[::false].
Lemma request_owner stores:List.Forall encoded stores ->
 request stores=width_of (newest stores).
Proof.
 move=> H. induction H as [|x past Eq All IH];first reflexivity.
 cbn [request newest]. case:(active x 1835%num || active x 1852%num);[exact Eq|exact IH].
Qed.
Lemma response_owner load x past:List.Forall encoded past ->
 response_size load x past=width_of (response load x past).
Proof.
 move=> H. unfold response_size,response. case:(current load x);[exact (request_owner _ H)|reflexivity].
Qed.
Lemma buffered_owner load stores:List.Forall encoded stores ->
 saved load stores=width_of (buffered load stores).
Proof.
 move=> H. induction H as [|x past Eq All IH];first reflexivity.
 cbn [saved buffered]. case:(active x (fire (port load)));[exact (response_owner _ _ _ All)|exact IH].
Qed.
Lemma selected_owner load stores:List.Forall encoded stores ->
 observed load stores=width_of (owner load stores).
Proof.
 move=> H. destruct H as [|x past Eq All];first reflexivity.
 cbn [observed owner]. case:(active x (empty load));[exact (response_owner _ _ _ All)|exact (buffered_owner _ _ All)].
Qed.
Lemma newest_located stores x:
 newest stores=Some x -> List.In x stores /\ MemoryWidthLaunch.sent x.
Proof.
 elim:stores=>[|z past IH];first discriminate.
 cbn [newest]. case H:(active z 1835%num || active z 1852%num).
 - move=> E. have Same:=Some_inj E. subst x. split;[by left|exact H].
 move=> E. have [In V]:=IH E. split;[by right|exact V].
Qed.
Lemma responded load z past x:
 response load z past=Some x -> List.In x past /\ MemoryWidthLaunch.sent x.
Proof.
 unfold response. case:(current load z);[exact (newest_located _ _)|discriminate].
Qed.
Lemma buffered_located load stores x:
 buffered load stores=Some x -> List.In x stores /\ MemoryWidthLaunch.sent x.
Proof.
 elim:stores=>[|z past IH];first discriminate.
 cbn [buffered]. case:(active z (fire (port load))).
 - move=> E. have [In V]:=responded _ _ _ _ E. split;[by right|exact V].
 move=> E. have [In V]:=IH E. split;[by right|exact V].
Qed.
Lemma located load stores x:
 owner load stores=Some x -> List.In x stores /\ MemoryWidthLaunch.sent x.
Proof.
 case:stores=>[|z past];first discriminate.
 cbn [owner]. case:(active z (empty load)).
 - move=> E. have [In V]:=responded _ _ _ _ E. split;[by right|exact V].
 move=> E. have [In V]:=buffered_located _ _ _ E. split;[by right|exact V].
Qed.
Definition cold choices state n:=
 match n with
 | 0=>CSRPortResetWarm.CSRPortResetWarm.idle state /\ forall x next,
 R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] 0%num [::] state x false=Some next ->
 CSRPortResetWarm.CSRPortResetWarm.idle next /\ forall y after,
 R.eval_module choices (F.Cycle 1) 1 [::lo_module_0] 0%num [::] next y false=Some after ->
 CSRPortResetWarm.CSRPortResetWarm.idle after
 | 1=>CSRPortResetWarm.CSRPortResetWarm.idle state /\ forall y after,
 R.eval_module choices (F.Cycle 1) 1 [::lo_module_0] 0%num [::] state y false=Some after ->
 CSRPortResetWarm.CSRPortResetWarm.idle after
 | 2=>CSRPortResetWarm.CSRPortResetWarm.idle state
 | _=>True
 end.
Lemma count choices start xs final stores:
 RFObservation.logged choices start xs final stores -> size xs=size stores.
Proof.
 move=>Log. induction Log;first reflexivity. by rewrite size_rcons IHLog.
Qed.
Lemma warm choices input start xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some start ->
 RFObservation.logged choices start xs final stores ->
 cold choices final (size stores).
Proof.
 move=> Init Log.
 induction Log as [|p prev tail i states st Log IH Eval At];first exact (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init).
 rewrite (count _ _ _ _ _ Log) in Eval.
 change (cold choices states (size tail).+1).
 case:(size tail)=>[|[|n]] in Eval IH *;last exact I.
 - exact (proj2 IH i states Eval).
 exact (proj2 IH i states Eval).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)).
Hypothesis Along:lo_assumptions_along choices inputs.
Lemma history start xs final stores:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> List.Forall encoded stores.
Proof.
 move=> Init Log. induction Log as [|p prev tail i states st Log IH Eval At];move=> rest Split;first constructor.
 rewrite -cats1 -catA in Split.
 change (samples inputs=cat p (i::rest)) in Split.
 constructor;last exact (IH _ Split).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 rewrite (view_root v) in At. have Same:=Some_inj At. subst st.
 exact (proj2 (MemoryWidthEX.actual _ _ _ _ _ _ _ _ v Init Along Split Trace)).
Qed.
Lemma source start xs final stores x:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest -> List.In x stores -> MemoryWidthLaunch.sent x ->
 exists p st past,RFObservation.logged choices start p st (x::past) /\
 Store.acc 8367%num x=from_nat 3 1.
Proof.
 move=> Init Log. induction Log as [|p prev tail i states st Log IH Eval At];move=> rest Split;first by move=> [].
 rewrite -cats1 -catA in Split.
 change (samples inputs=cat p (i::rest)) in Split.
 move=> [Eq|In] Sent;last exact (IH _ Split In Sent).
 subst x. exists (rcons p i),states,tail. split.
 - exact (RFObservation.append _ _ _ _ _ _ _ _ Log Eval At).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Trace:=MemoryWidthHistory.execute _ _ _ _ _ Log.
 rewrite (view_root v) in At. have Same:=Some_inj At. subst st.
 exact (proj2 (MemoryWidthLaunch.launched _ _ _ _ _ _ _ _ v Init Along Split Trace Sent)).
Qed.
Definition instruction read stores state:=
 exists x, owner read stores=Some x /\
 exists a b,MemoryDataSizes.MemoryDataSizes.selected (MemoryWidthReference.opcode read) (C.current_values state)=
      Some (MemoryDataSizes.MemoryDataSizes.tag a b) /\
 MemoryWidthEX.code x=[::a;b].
Lemma instruction_iff read stores state:
 List.Forall encoded stores ->
 (MemoryWidthScope.compatible read stores state <-> instruction read stores state).
Proof.
 move=> All. unfold MemoryWidthScope.compatible,instruction.
 split.
 - move=> [a [b [Key V]]]. rewrite (selected_owner _ _ All) in V.
   case O:(owner read stores)=>[x|] in V;last discriminate V.
   exists x. split;first exact O. exists a,b. split;first exact Key.
   change (MemoryWidthEX.code x++[::false]=[::a;b]++[::false]) in V.
   have W:size (MemoryWidthEX.code x)= 2 by rewrite /MemoryWidthEX.code size_low.
   have T:=f_equal (take 2) V. rewrite (@take_size_cat bool 2 (MemoryWidthEX.code x) [::false] W) in T. exact T.
 move=> [x [O [a [b [Key Op]]]]]. exists a,b. split;first exact Key.
 rewrite (selected_owner _ _ All) O. cbn [width_of]. by rewrite Op.
Qed.
Definition matches read result:=
 forall start stores state,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled (MemoryWidthReference.check read) choices (R.observation_phase inputs) state ->
 instruction read stores state.
Theorem exact_instructions result (Run:generated_lo_run choices inputs=Some result) read:
 property (MemoryWidthReference.check read) choices (R.observation_phase inputs) (C.final_state result) <->
 matches read result.
Proof.
 rewrite (MemoryWidthScope.run_iff choices inputs result Run read).
 split;move=> H start stores state Init Log Root On.
 - exact (proj1 (instruction_iff _ _ _ (history _ _ _ _ Init Log [::] ltac:(by rewrite cats0)))
     (H _ _ _ Init Log Root On)).
 exact (proj2 (instruction_iff _ _ _ (history _ _ _ _ Init Log [::] ltac:(by rewrite cats0)))
     (H _ _ _ Init Log Root On)).
Qed.
Definition aligned read result:=
 forall start stores state,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled (MemoryWidthReference.check read) choices (R.observation_phase inputs) state ->
 exists x,owner read stores=Some x /\
 Store.acc 19145%num (C.current_values state)=low 32 (Store.acc 8408%num x).
Theorem matching result (Run:generated_lo_run choices inputs=Some result) read:
 aligned read result -> property (MemoryWidthReference.check read) choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> H. apply (proj2 (exact_instructions _ Run read)).
 move=> start stores state Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst state.
 have [x [O Word]]:=H _ _ _ Init Log (S.root Snap) On.
 have [In Sent]:=located _ _ _ O.
 have [p [t [past [Trace Unit]]]]:=source _ _ _ _ _ Init Log [::] ltac:(by rewrite cats0) In Sent.
 have [a [b [D _]]]:=MemoryWidthReference.expected Snap read On.
 have [Op _]:=MemoryWidthSame.same Snap read _ _ _ _ _ _ _ _ Init Trace Unit D Word.
 exists x. split;first exact O. exists a,b. split;first exact D.
 destruct a,b;exact Op.
Qed.
(* No assumption about an instruction word, size or address.  Occupancy
   and the actual bypass flag select the report. Its issuing sample must
   lie in the uninterrupted EX interval that retired at observation. *)
Definition slot read result:=
 forall start state u w x past,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) (u::w::x::past) ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled (MemoryWidthReference.check read) choices (R.observation_phase inputs) state ->
 exists q,owner read (u::w::x::past)=Some q /\ MemoryWidthInterval.resident x past q.
Theorem in_order result (Run:generated_lo_run choices inputs=Some result) read:
 slot read result -> property (MemoryWidthReference.check read) choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> H. apply (matching _ Run read).
 move=> start stores state Init Log Root On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst state.
 have Cold:=warm _ _ _ _ _ _ Init Log.
 have Good:~CSRPortResetWarm.CSRPortResetWarm.idle (C.final_state result).
 { move=> Idle.
   have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted Snap (Idle _ (S.root Snap)).
   have [Live _]:=MemoryLaneReference.access Snap read (number (MemoryWidthReference.check read))
     (MemoryWidthReference.reset read) ltac:(destruct read;exact On).
   change (~~is_zero (Store.acc 11610%num (C.current_values st))=true) in Live.
   rewrite (path_value Snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live. }
 destruct stores as [|u [|w [|x past]]].
 - exfalso. exact (Good (proj1 Cold)).
 - exfalso. exact (Good (proj1 Cold)).
 - exfalso. exact (Good Cold).
 have [q [O Held]]:=H _ _ _ _ _ _ Init Log (S.root Snap) On.
 exists q. split;first exact O.
 exact (MemoryWidthInterval.retired _ _ _ _ _ _ _ _ _ _ _ _ read Log Snap On Held).
Qed.
End Run.
Print Assumptions exact_instructions.
Print Assumptions matching.
Print Assumptions in_order.
End MemoryWidthOwner.
