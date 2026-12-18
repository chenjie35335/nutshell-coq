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
From NutFixed Require Import CheckerWiring.
(* The PTE return bus multiplexes two independently held input samples. *)
Module MemoryPayloadBus.
Import TLBAddressQueueMemory.TLBAddressQueueMemory CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Import ActualFlatEdgeView ActualRegisterLane.
Export SharedCircuitAliases.ExportNodes.
Inductive source:=Route|First|Second.
Definition reg b:=match b with Route=>3434%num|First=>3418%num|Second=>3414%num end.
Definition decl b:=match b with Route=>99435|First=>99500|Second=>99506 end.
Definition drive b:=match b with Route=>99583|First=>99591|Second=>99593 end.
Definition clock (_:source):=61%num.
Definition leaf b:=match b with Route=>3433%num|First=>3417%num|Second=>3413%num end.
Definition gate_id b:=match b with Route=>3526%num|First=>3480%num|Second=>3478%num end.
Definition data b:=match b with Route=>3437%num|First=>15%num|Second=>37%num end.
Definition width b:=match b with Route=>1|_=>64 end.
Definition body b:=@Eref VarOrder.T (leaf b).
Definition banks:=[::Route;First;Second].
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
Lemma wiring b:hit (leaf b) (gate (ref (gate_id b)) (ref (data b)) (ref (reg b))) &&
 check_wire S.table S.base (reg b) (width b).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma bus:
 [&& CheckerWiring.chain S.table S.base CheckerWiring.regs 64 3605%num 3440%num [::99333;102840;95024;102771;99561],
 hit 3440%num (gate (ref 3434%num) (ref 3418%num) (ref 3414%num)),
 CheckerWiring.chain S.table S.base CheckerWiring.regs 64 15%num 273%num [::102873;94773;102737] &
 CheckerWiring.chain S.table S.base CheckerWiring.regs 64 37%num 36%num [::102862]].
Proof. vm_compute;reflexivity. Qed.
Lemma control:
 [&& hit 3437%num (bin Bor (ref 3528%num) (ref 3527%num)),
 hit 3528%num (bin (Bcomp Beq) (ref 3531%num) blank),
 hit 3527%num (bin (Bcomp Beq) (ref 3529%num) blank),
 check_wire S.table S.base 15%num 64 & check_wire S.table S.base 37%num 64].
Proof. vm_compute;reflexivity. Qed.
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
Definition sample b s:=match b with
 |Route=>Store.acc 3437%num s|First=>Store.acc 273%num s|Second=>Store.acc 36%num s end.
Fixpoint latest b past:bits:=match past with
 |[::]=>zeros (width b)
 |s::older=>if enabled s (gate_id b) then C.fit (Fuint (width b)) (sample b s)
             else latest b older end.
Definition returned past:=if is_zero (latest Route past) then latest Second past else latest First past.
Lemma sized b past:size (latest b past)=width b.
Proof.
 elim:past=>[|x xs IH];first exact (size_zeros _).
 cbn [latest]. case:(enabled _ _);last exact IH. by rewrite fit_uint_low size_low.
Qed.
Section Data.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation s:=(lane_store v).
Local Notation te:=(view_types v).
Lemma typed b:TE.vtyp (data b) te=Fuint (width b).
Proof.
 have Snap:=RFStorage.snapshot v.
 have /andP[A /andP[B /andP[D /andP[E J]]]]:=control.
 destruct b;[|exact (wire Snap _ _ E)|exact (wire Snap _ _ J)].
 have [T _]:=read Snap _ _ A Logic.eq_refl.
 have [X _]:=read Snap _ _ B Logic.eq_refl.
 have [Y _]:=read Snap _ _ D Logic.eq_refl.
 cbn [bin ref blank num LoFirrtl.type_of_fexpr] in T,X,Y.
 rewrite X Y in T. exact T.
Qed.
Lemma input b:C.fit (Fuint (width b)) (Store.acc (data b) s)=C.fit (Fuint (width b)) (sample b s).
Proof.
 have Snap:=RFStorage.snapshot v.
 have /andP[_ /andP[_ /andP[P Q]]]:=bus.
 unfold lane_store. destruct b;first reflexivity.
 - cbn [width data sample]. by rewrite (CheckerWiring.path_value Snap _ _ _ _ P) fit_idempotent.
 cbn [width data sample]. by rewrite (CheckerWiring.path_value Snap _ _ _ _ Q) fit_idempotent.
Qed.
Lemma updated b past:Store.acc (reg b) s=latest b past ->
 Store.acc (reg b) (C.next_registers (view_state v))=latest b (s::past).
Proof.
 move=> Old.
 have Snap:=RFStorage.snapshot v.
 have /andP[Hit Cell]:=wiring b.
 have [T V]:=read Snap _ _ Hit Logic.eq_refl.
 rewrite /gate value_mux !value_ref in V.
 cbn [gate ref LoFirrtl.type_of_fexpr] in T,V.
 rewrite (typed b) (wire Snap _ _ Cell) in T V.
 rewrite (next v b) /body value_ref.
 cbn [LoFirrtl.type_of_fexpr]. unfold lane_store in Old |- *.
 rewrite V Old ?Nat.max_id ?maxnn ?subnn ?zext0 ?fit_idempotent.
 cbn [latest]. unfold enabled. case:(~~ is_zero _);first exact (input b).
 exact (fit_at_width _ _ (sized b past)).
Qed.
Lemma response past:
 (forall b,Store.acc (reg b) s=latest b past) ->
 Store.acc 3605%num s=returned past.
Proof.
 move=> Old. have Snap:=RFStorage.snapshot v.
 have /andP[Chain /andP[Gate _]]:=bus.
 have /andP[_ A]:=wiring First. have /andP[_ B]:=wiring Second.
 have [_ V]:=read Snap _ _ Gate Logic.eq_refl.
 rewrite /gate /ref (value_mux64 (@Eref VarOrder.T 3434%num) (@Eref VarOrder.T 3418%num) (@Eref VarOrder.T 3414%num) _ te (wire Snap _ _ A) (wire Snap _ _ B)) !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V.
 have X:TE.vtyp 3418%num te=Fuint 64:=wire Snap _ _ A.
 have Y:TE.vtyp 3414%num te=Fuint 64:=wire Snap _ _ B.
 rewrite X Y in V.
 have P:=Old Route. have Q:=Old First. have Z:=Old Second.
 cbn [reg] in P,Q,Z. unfold lane_store in P,Q,Z |- *.
 rewrite (CheckerWiring.path_value Snap _ _ _ _ Chain) V P Q Z /returned.
 case:(is_zero _);rewrite fit_idempotent;apply fit_at_width;
   [exact (sized Second past)|exact (sized First past)].
Qed.
End Data.
Section Run.
Variables (choices:F.invalid_choices) (init:C.sample) (first:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some first.
Lemma history xs states stores:
 RFObservation.logged choices first xs states stores ->
 forall b,exists st,C.state_at [::] states=Some st /\ Store.acc (reg b) (C.next_registers st)=latest b stores.
Proof.
 move=> Log. induction Log as [|p prev tail i final st Before IH Eval Root].
 - move=> b. exact (initial _ _ _ b Init).
 move=> b. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst st.
 have [old [At Prev]]:=IH b.
 exists (view_state v). split;first exact (view_root v).
 exact (updated v b tail (Logic.eq_trans (carry v b old At) Prev)).
Qed.
Theorem consumed xs states x past:
 RFObservation.logged choices first xs states (x::past) ->Store.acc 3605%num x=returned past.
Proof.
 move=> Log. have [p [st [i [v [Earlier [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 rewrite Eq. apply response. move=> b.
 have [old [At Prev]]:=history _ _ _ Earlier b.
 exact (Logic.eq_trans (carry v b old At) Prev).
Qed.
End Run.
Print Assumptions consumed.
End MemoryPayloadBus.
