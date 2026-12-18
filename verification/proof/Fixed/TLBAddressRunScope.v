From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot RFPortObservation TLBAddressCold TLBBindings TLBPTERead TLBReadMuxGeneral
 TLBAddressQueueMemory TLBAddressBindings TLBAddressQueue TLBAddressAssertions TLBPairedQueue
 TLBAddressFields TLBPageAddressShape TLBAddressSourceCore TLBReferenceAddressShape TLBWalkSource TLBAddressCanonicalFields.
Module TLBAddressRunScope.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ProtocolRun ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressSourceCore.TLBAddressSourceCore.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition check l := match l with Level2=>TLB_Anotherread_2_addr
 |Level1=>TLB_Anotherread_1_addr|Level0=>TLB_Anotherread_0_addr end.
Definition reference l := match l with Level2=>19032%num|Level1=>19035%num|Level0=>19038%num end.
Import TLBAddressCanonicalFields.TLBAddressCanonicalFields.
Definition physical l stores := if stores is x::past then (TLBWalkSource.issued l x past).1 else TLBWalkSource.NoneYet.
Definition boundary l stores s :=
 let word:=Store.acc (reference l) s in
 TLBWalkSource.fields (physical l stores) (page word) (index word).
Definition supported l choices inputs result :=
 forall init stores state,initial_run choices inputs init ->
 RFObservation.logged choices init (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled (check l) choices (R.observation_phase inputs) state ->
 boundary l stores (C.current_values state).
Lemma row_in l :List.In (check l) rows.
Proof. destruct l;[exact AddressAssertions.row78|exact AddressAssertions.row79|exact AddressAssertions.row80]. Qed.
Lemma last_store choices initial xs states stores :
 RFObservation.logged choices initial xs states stores ->
 match stores with
 | [::] => states=initial
 | x::_ => forall state, C.state_at [::] states=Some state -> x=C.current_values state
 end.
Proof.
 move=> Log. destruct Log as [|p prev earlier i st root Prior Eval At];first reflexivity.
 move=> state Root. rewrite Root in At. have Eq:=Some_inj At. subst root. reflexivity.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma source l:source_shape te s (reference l).
Proof.
 have [A [B D]]:=TLBReferenceAddressShape.TLBReferenceAddressShape.sources snap.
 destruct l;[exact A|exact B|exact D].
Qed.
Import AddressBindings.
Lemma actual l:Store.acc (rhs (check l)) s=Store.acc (reference l) s.
Proof.
 have [TypeSource Shape]:=source l. have Fit:=shape_fit _ Shape.
 destruct l;cbn [reference check rhs TLB_Anotherread_2_addr TLB_Anotherread_1_addr TLB_Anotherread_0_addr] in TypeSource,Fit |- *.
 - have Mid := copied snap 13827%num 19032%num 64 TypeSource ltac:(unfold statements; do 17 right; by left).
 rewrite (connected snap 10661%num 12939%num 64 ltac:(unfold fields; do 20 right; by left) ltac:(unfold statements; do 19 right; by left))
   (connected snap 12939%num 13827%num 64 ltac:(unfold fields; do 19 right; by left) ltac:(unfold statements; do 18 right; by left)) Mid. by rewrite !Fit.
 - have Mid := copied snap 13830%num 19035%num 64 TypeSource ltac:(unfold statements; do 29 right; by left).
 rewrite (connected snap 10667%num 12943%num 64 ltac:(unfold fields; do 24 right; by left) ltac:(unfold statements; do 31 right; by left))
   (connected snap 12943%num 13830%num 64 ltac:(unfold fields; do 23 right; by left) ltac:(unfold statements; do 30 right; by left)) Mid. by rewrite !Fit.
 - have Mid := copied snap 13833%num 19038%num 64 TypeSource ltac:(unfold statements; do 41 right; by left).
 rewrite (connected snap 10672%num 12947%num 64 ltac:(unfold fields; do 28 right; by left) ltac:(unfold statements; do 43 right; by left))
   (connected snap 12947%num 13833%num 64 ltac:(unfold fields; do 27 right; by left) ltac:(unfold statements; do 42 right; by left)) Mid. by rewrite !Fit.
Qed.
Lemma zero_inputs sample :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some states ->
 Store.acc 4278%num s=zeros 64 /\
 forall l, Store.acc (TLBPairedQueue.full l) s=[::false].
Proof.
 move=> Init.
 have Cold b: Store.acc (TLBAddressCold.reg b) s=zeros (TLBAddressCold.width b).
 { have [other [Root Z]]:=TLBAddressCold.initial _ _ _ b Init.
   rewrite (S.root snap) in Root. have Eq:=Some_inj Root. subst other. exact Z. }
 split;last by move=> l;destruct l;[exact (Cold TLBAddressCold.Q2)|exact (Cold TLBAddressCold.Q1)|exact (Cold TLBAddressCold.Q0)].
 have Z:Store.acc 4298%num s=zeros 3:=Cold TLBAddressCold.State.
 have Ty:=PTEBindings.typ snap 4298%num 3 ltac:(unfold PTEBindings.fields;left;reflexivity).
 have Node : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] te s 5017%num
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [::false;false;false]) (@Eref VarOrder.T 4298%num)).
 { apply (S.nodes snap). apply ProtocolBindings.statement_member.
   unfold ProtocolBindings.statements. left. reflexivity. }
 have [_ V]:=node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite Ty Z in V.
 have On:Store.acc 5017%num s=[::true]:=V.
 have [_ [_ [A _]]]:=PTECapture.captured snap.
 by rewrite A /TLBReadMuxGeneral.TLBReadMuxGeneral.selected On.
Qed.
Lemma zero_port sample l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some states ->
 Store.acc (TLBPairedQueue.addr_out l) s=zeros 64.
Proof.
 move=> Init. have [A Full]:=zero_inputs _ Init.
 have E:=Full l.
 destruct l;cbn [TLBPairedQueue.full TLBPairedQueue.addr_out] in E |- *.
 - by rewrite (AddressQueue.dequeue_2 snap) /AddressQueue.queue_word E A.
 - by rewrite (AddressQueue.dequeue_1 snap) /AddressQueue.queue_word E A.
 by rewrite (AddressQueue.dequeue_0 snap) /AddressQueue.queue_word E A.
Qed.
Lemma history sample initial xs stores l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some initial ->
 RFObservation.logged choices initial xs states stores ->
 Store.acc (TLBPairedQueue.addr_out l) s=zext 32 (TLBWalkSource.physical (physical l stores)).
Proof.
 move=> Init Log. have Last:=last_store _ _ _ _ _ Log.
 destruct stores as [|x past].
 - change (states=initial) in Last. rewrite -Last in Init. exact (zero_port _ l Init).
 have Pair:=TLBWalkSource.logged _ _ _ _ _ _ _ l Init Log.
 have Row:x=s:=Last _ (S.root snap).
 subst x. exact (f_equal (@fst bits bits) Pair).
Qed.
Lemma exact_boundary sample initial xs stores l :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some initial ->
 RFObservation.logged choices initial xs states stores ->
 (property (check l) choices phase states <->
  (enabled (check l) choices phase state -> boundary l stores s)).
Proof.
 move=> Init Log.
 have Left:=history _ _ _ _ l Init Log.
 have Right:=actual l.
 have Width:width (check l)=64 by destruct l.
 have Out:lhs (check l)=TLBPairedQueue.addr_out l by destruct l.
 have LW:size (Store.acc (lhs (check l)) s)=width (check l).
 { by rewrite Width Out Left size_zext TLBWalkSource.width. }
 have Canon:=proj2 (source l).
 have RW:size (Store.acc (rhs (check l)) s)=width (check l).
 { rewrite Width Right. exact (shape_size _ Canon). }
 have [P [I Word]]:=canonical _ Canon.
 refine (iff_trans (CheckerRowsExact.CheckerRowsExact.property_iff snap _ (row_in l) LW RW) _).
 rewrite Out Left Right.
 have E:=TLBWalkSource.criterion (physical l stores) _ _ P I.
 split.
 - move=> Match On. apply (proj1 E). exact (Logic.eq_trans (Match On) Word).
 move=> Scope On. exact (Logic.eq_trans (proj2 E (Scope On)) (Logic.eq_sym Word)).
Qed.
End Runtime.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Theorem run_iff l :
 property (check l) choices (R.observation_phase inputs) (C.final_state result) <->
 supported l choices inputs result.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check init stores state Init Log Root.
   rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
   exact (proj1 (exact_boundary Snap _ _ _ _ l Init Log) Check).
 move=> Scope.
 have [r [stores [At [[init [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (exact_boundary Snap _ _ _ _ l Init Log) (Scope _ _ _ Init Log (S.root Snap))).
Qed.
Theorem checked_upper l state :
 C.state_at [::] (C.final_state result)=Some state ->
 property (check l) choices (R.observation_phase inputs) (C.final_state result) ->
 enabled (check l) choices (R.observation_phase inputs) state ->
 high 24 (page (Store.acc (reference l) (C.current_values state)))=zeros 24.
Proof.
 move=> Root Check On.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state.
 have [r [stores [At [[init [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have Shape:=proj2 (source Snap l).
 have [P [I Word]]:=canonical _ Shape.
 have Cond:=proj1 (run_iff l) Check _ _ _ Init Log (S.root Snap) On.
 have Eq:=proj2 (TLBWalkSource.criterion (physical l stores) _ _ P I) Cond.
 refine (upper_necessary _ _ Shape _ (Logic.eq_trans Eq (Logic.eq_sym Word))).
 exact (@high_size_cat 32 _ _ (size_zeros 32)).
Qed.
Theorem assert78_iff :
 lo_assert_backend_wbu_checker_checker_assert_9_78 choices (R.observation_phase inputs) (C.final_state result) <->
 supported Level2 choices inputs result.
Proof. exact (run_iff Level2). Qed.
Theorem assertion78 :
 supported Level2 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_9_78 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert78_iff). Qed.
Theorem assert79_iff :
 lo_assert_backend_wbu_checker_checker_assert_8_79 choices (R.observation_phase inputs) (C.final_state result) <->
 supported Level1 choices inputs result.
Proof. exact (run_iff Level1). Qed.
Theorem assertion79 :
 supported Level1 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_8_79 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert79_iff). Qed.
Theorem assert80_iff :
 lo_assert_backend_wbu_checker_checker_assert_7_80 choices (R.observation_phase inputs) (C.final_state result) <->
 supported Level0 choices inputs result.
Proof. exact (run_iff Level0). Qed.
Theorem assertion80 :
 supported Level0 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_7_80 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assert80_iff). Qed.
End Run.
End TLBAddressRunScope.
Print Assumptions TLBAddressRunScope.assert78_iff.
Print Assumptions TLBAddressRunScope.assertion78.
Print Assumptions TLBAddressRunScope.assert79_iff.
Print Assumptions TLBAddressRunScope.assertion79.
Print Assumptions TLBAddressRunScope.assert80_iff.
Print Assumptions TLBAddressRunScope.assertion80.
Print Assumptions TLBAddressRunScope.checked_upper.
