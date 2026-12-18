From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation RFPortJointWindow CheckerWiring CheckerRoutes MemoryDataSizes MemoryLaneReference
 CSRPortResetWarm CSRPortResetFacts EventPortCommit CSRPortIssueCapture CSRPortIssueRegisters
 MemoryDataRequest MemoryWidthOwner MemoryWidthReference MemoryWidthSame MemoryWidthEX MemoryDataBypass
 MemoryDataAddressReference MemoryDataQueueDataReference MemoryDataQueueDataChecker
 MemoryDataQueueDataCapture MemoryDataQueueDataFormat MemoryPayloadGate MemoryPayloadHeld
 MemoryPayloadQueue MemoryPayloadAddress MemoryPayloadDecode MemoryPayloadOrigin.
Module MemoryPayloadEndpoint.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryWidthInterval
 LoRunPrefixSamples.LoRunPrefixSamples MemoryPayloadQueue.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table TE.vtyp R.eval_module.
Local Notation chosen:=MemoryPayloadAddress.first_hit.
Local Notation bank:=MemoryPayloadAddress.rows.
Local Notation gate:=MemoryDataAddressReference.MemoryDataAddressReference.decode.
Local Notation reg:=MemoryDataAddressReference.MemoryDataAddressReference.operand.
Local Notation data_node:=MemoryPayloadDecode.store_src.
Local Notation select:=MemoryDataSizes.MemoryDataSizes.selected.
Local Notation tag:=MemoryDataSizes.MemoryDataSizes.tag.
Local Notation mbase:=MemoryPayloadHeld.base.
Local Notation offset:=MemoryPayloadHeld.offset.
Local Notation payload:=MemoryPayloadHeld.payload.
Local Notation fit64:=(C.fit (Fuint 64)).
Lemma opcode choices start x older q:
 resident x older q -> forall xs state,
 RFObservation.logged choices start xs state (x::older) ->
 Store.acc 8366%num x=Store.acc 8366%num q.
Proof.
 move=> H. induction H as [x xs|x y past q Quiet Old IH];move=> path state Log;first reflexivity.
 have [p [s1 [i [u [Tail [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [r [s0 [j [v [Mid [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 refine (Logic.eq_trans _ (IH _ _ Tail)).
 subst x y. exact ((proj1 (CSRPortIssueCapture.CSRPortIssueCapture.locked v u))
   Quiet CSRPortIssueRegisters.CSRPortIssueRegisters.Func).
Qed.
Definition address_inputs r u x:=
 mbase x=Store.acc (reg r) u /\ offset x=Store.acc 52564%num u.
Definition data_input r u x:=payload x=Store.acc (data_node (gate r)) u.
Definition fields (f:item) r u x:=
 if f is StoreValue then data_input r u x
 else address_inputs r u x /\ MemoryPayloadAddress.comparable r u.
Definition reached f choices phase st:=
 match f with
 | LoadLocation=>enabled load_addr choices phase st
 | StoreLocation=>enabled store_addr choices phase st
 | StoreValue=>MemoryPayloadGate.on choices phase st 81 10103%num 10102%num
 end.
Section Run.
Variables (choices:F.invalid_choices)(inputs:seq (VarOrder.T*seq bits))(result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition evidence f:=
 forall start st u w x past r,ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (u::w::x::past) ->
 C.state_at [::] final=Some st -> reached f choices tick st ->
 chosen (bank (direction f)) u=Some r -> List.In r (bank (direction f)) ->
 is_zero (Store.acc (gate r) u)=false ->
 Store.acc 19145%num u=low 32 (Store.acc 8408%num x) ->
 fields f r u x.
Context {st te} (snap:S.snapshot choices tick final st te).
Local Notation s:=(C.current_values st).
Lemma observe f:
 MemoryWidthOwner.slot choices inputs (direction f) result -> evidence f ->
 reached f choices tick st ->
 is_zero (Store.acc 11610%num s)=false /\
 exists r x q a b,chosen (bank (direction f)) s=Some r /\
 select (MemoryWidthReference.opcode (direction f)) s=Some (tag a b) /\
 low 2 (MemoryPayloadHeld.op x)=[::a;b] /\
 Store.acc (tap f) s=MemoryPayloadQueue.source f q /\
 MemoryPayloadHeld.source x q /\ fields f r s x.
Proof.
 move=> Slot Inputs Check.
 have On:enabled (MemoryWidthReference.check (direction f)) choices tick st.
 { destruct f.
   - exact (MemoryPayloadGate.address snap true Check).
   - exact (MemoryPayloadGate.address snap false Check).
   exact (MemoryPayloadGate.data snap Check). }
 have [Live _]:=MemoryLaneReference.access snap (direction f)
   (number (MemoryWidthReference.check (direction f))) (MemoryWidthReference.reset (direction f))
   ltac:(destruct f;exact On).
 split;first exact (negbTE Live).
 have [_ [stores [_ [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 have Cold:=MemoryWidthOwner.warm _ _ _ _ _ _ Init Log.
 have Good:~CSRPortResetWarm.CSRPortResetWarm.idle final.
 { move=> Idle.
   have Zero:=CSRPortResetFacts.CSRPortResetFacts.rooted snap (Idle _ (S.root snap)).
   change (~~is_zero (Store.acc 11610%num s)=true) in Live.
   rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.ref_valid)
     (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit _ _ Zero) in Live. discriminate Live. }
 destruct stores as [|u [|w [|x past]]].
 - exfalso. exact (Good (proj1 Cold)).
 - exfalso. exact (Good (proj1 Cold)).
 - exfalso. exact (Good Cold).
 have [q [O Held]]:=Slot _ _ _ _ _ _ Init Log (S.root snap) On.
 have [p2 [s1 [c [uv [Tail [U [Eq2 Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [b0 [wv [Mid [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Seq:samples inputs=p1++[::b0;c] by rewrite Eq2 Eq1 -!cats1 -catA.
 have H:=MemoryPayloadHeld.actual _ _ _ Init Along _ _ _ Held _ _ Mid _ Seq.
 have Ins:=MemoryWidthInterval.retired _ _ _ _ _ _ _ _ _ _ _ _ (direction f) Log snap On Held.
 rewrite -(MemoryWidthInterval.retained _ _ _ _ _ Held _ _ Mid) in Ins.
 have Right:=MemoryWidthOwner.in_order choices inputs Along result Run (direction f) Slot.
 have Matched:=proj1 (MemoryWidthOwner.exact_instructions choices inputs Along result Run (direction f)) Right.
 have [z [Z [a [b [Sel Bits]]]]]:=Matched _ _ _ Init Log (S.root snap) On.
 rewrite O in Z. injection Z as Same. subst z.
 have [r [Pick [In Gate]]]:=MemoryPayloadDecode.winner s _ _ _
   (MemoryPayloadDecode.addresses (direction f)) Sel.
 have U0:=view_root uv. rewrite (S.root snap) in U0.
 have U1:u=s by rewrite U /lane_store -(Some_inj U0).
 have P:=Inputs start st u w x past r Init Log (S.root snap) Check.
 rewrite U1 in P.
 have Out:=MemoryPayloadQueue.selected choices _ start Init f _ _ _ _ uv _ q Tail Eval
    ltac:(by rewrite -U).
 rewrite -U U1 in Out.
 have Size:low 2 (MemoryPayloadHeld.op x)=[::a;b].
 { rewrite /MemoryPayloadHeld.op (opcode _ _ _ _ _ Held _ _ Mid). exact Bits. }
 exists r,x,q,a,b. exact (conj Pick (conj Sel (conj Size (conj Out (conj H (P Pick In Gate Ins)))))).
Qed.
Definition channel (read:bool):=if read then route_load_addr else route_store_addr.
Definition location (read:bool):=if read then LoadLocation else StoreLocation.
Lemma address read:
 MemoryWidthOwner.slot choices inputs read result -> evidence (location read) ->
 property (target (channel read)) choices tick final.
Proof.
 move=> Slot Inputs.
 apply (from_sources snap (channel read)).
 - rewrite MemoryDataBypass.MemoryDataBypass.routes_include.
   apply List.in_or_app. right. destruct read;[do 3 right;by left|right;by left].
 move=> On.
 have [Live [r [x [q [a [b [Pick [_ [_ [Out [[Sent _] Fields]]]]]]]]]]]:=
    observe (location read) ltac:(destruct read;exact Slot) Inputs ltac:(destruct read;exact On).
 have [[A B] OK]:address_inputs r s x /\ MemoryPayloadAddress.comparable r s
   by destruct read;exact Fields.
 have Left:Store.acc (left_source (channel read)) s=MemoryPayloadOrigin.addr q by destruct read;exact Out.
 have Sel:chosen (bank read) s=Some r by destruct read;exact Pick.
 have Right:Store.acc (right_source (channel read)) s=MemoryPayloadAddress.chosen r s.
 { have H:=MemoryPayloadAddress.actual snap read r Sel Live. destruct read;exact H. }
 rewrite Left Right -(MemoryPayloadAddress.adequate _ _ OK) /MemoryPayloadOrigin.addr
  Sent A B /MemoryPayloadAddress.report /MemoryPayloadAddress.operands
  /MemoryDataAddressReference.MemoryDataAddressReference.effective.
 by rewrite fit_idempotent MemoryDataRequest.MemoryDataRequest.fit39_over64.
Qed.
Lemma data:
 MemoryWidthOwner.slot choices inputs false result -> evidence StoreValue ->
 lo_assert_backend_wbu_checker_checker_assert_6_81 choices tick final.
Proof.
 move=> Slot Inputs.
 have Local:=instance_free_all_instances_at_root 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 81 choices tick lo_assert_81_enable
   lo_assert_81_predicate final nutcore_top_lookup nutcore_instance_free.
 apply (proj2 Local). rewrite (S.root snap). move=> On.
 have [Live [r [x [q [a [b [Pick [Sel [Size [Out [[_ Form] Fields]]]]]]]]]]]:=
    observe StoreValue Slot Inputs On.
 have Dec:=MemoryPayloadDecode.store _ a b r Sel Pick.
 have D:data_input r s x:=Fields.
 have Left:Store.acc 10681%num s=MemoryDataQueueDataCapture.MemoryDataQueueDataCapture.sent
   a b (Store.acc (data_node (gate r)) s).
 { change (Store.acc 10681%num s=MemoryPayloadOrigin.data q) in Out.
   unfold data_input in D. by rewrite Out /MemoryPayloadOrigin.data (Form a b Size) D. }
 have Checked:=MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.checked
     snap a b _ (conj Sel Dec) Live Left.
 have H:=proj1 Local Checked. rewrite (S.root snap) in H. exact (H On).
Qed.
End Run.
Definition roots:=(@data,@address).
Print Assumptions roots.
End MemoryPayloadEndpoint.
