From NutFixed Require Import RFPortJointIRQExactRead RFPortJointIRQReadback.
From NutFixed Require Import RFPortJointIRQSpecialRead.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

From NutFixed Require Import RFPortJointIRQRules RFPortJointScoreBits.
From NutFixed Require Import RFPortJointIRQStep RFPortJointPC CSRPortModeTime CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim CSRPortRS1Prior CSRPortWritePolicy.
From NutFixed Require Import CSRPortActiveState CSRPortResetWarm RFPortJointActive EventPortCommit.
From NutFixed Require Import RFPortJointIRQInduction FixedCSRReadPorts FixedCSRXLen CSRPortPlainFrame CSRPortLegalBits.
From NutFixed Require Import CSRPortPermission CSRPortPlainEnable CSRPortIssueEnable CSRPortThreeView.
From NutFixed Require Import RFPortJointIRQOrigin RFPortJointIRQDispatch RFPortJointProjection RFPortJointCSR RFPortJointCSRPrefix
 CSRPortIRQExposure CSRPortIRQFields CSRPortViews FixedCSRReadResult FixedCSRPresence FixedCSRPrefixWires
 CSRPortOldBank CSRPortStatusPolicy RFPortJointScoreBits RFPortJointCycle RFPortJoint CSRPortPlainWalk CSRPortEventRequests.
From NutFixed Require Import CSRPortLog RFPortJointThree CSRPortPlainIdle PCPortRegisters CSRPortEventOwnership CSRPortNoForeign.
Module RFJointIRQLatest.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQIntent.CSRPortIRQInstructions RFJointIRQLedger
 RFJointIRQRules.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
(* The latest enabled write selects an entire payload.  SIE and SIP clear
   the upper part of their underlying DUT bank.  Neither clears the machine
   bits in the reference bank.  A reset is always an effective zero write. *)
Definition choose (clear:bool) (cmd:option command):option bits:=
 match cmd with
 |Some (Access Supervisor _) => if clear then Some (zeros 64) else None
 |Some (Access _ op)=>Some (data op)
 |None=>Some (zeros 64)
 end.
Definition select_word (a:option (option command)) (f:option command->option bits):=
 if a is Some c then f c else None.
Definition dut b clear x:=select_word (left_action b x) (choose clear).
Definition reference_port b y:=select_word (right_action b y) (choose false).
Definition payload {X:Type} (port:X->option bits) (xs:seq X):=
 LatestVisibleWrite.latest port (fun a=>a) (zeros 64) xs.
Definition low_word b:=payload (dut b false).
Definition high_word b:=payload (dut b true).
Definition reported_word b:=payload (reference_port b).
Definition even_low i:=i \in [::0;2;4;6;8].
Definition clean (b:bool) xs ys :=
 let lo:=low_word b xs in let hi:=high_word b xs in let spec:=reported_word b ys in
 (forall i,even_low i -> nth false lo i=false) /\
 if b then nth false hi 10=false /\ nth false spec 7=false /\ nth false spec 11=false
 else forall i,10<=i -> i<64 -> nth false hi i=(if i==11 then nth false spec 11 else false).
Lemma latest_bit {X:Type} (p:X->option bits) (f:X->option bool) i :
 (forall x,f x=option_map (fun a=>nth false a i) (p x)) ->
 forall xs,first f xs=nth false (payload p xs) i.
Proof.
 move=> E. elim=>[|x xs IH];first exact (Logic.eq_sym (reset_zero i)).
 rewrite apply_first E /payload. cbn [LatestVisibleWrite.latest].
 case:(p x)=>[a|];first reflexivity. exact IH.
Qed.
Lemma priority b i :i<64 -> common b i=false -> supervisor_write i=false.
Proof.
 move=> N Off.
 have T:all (fun j=>supervisor_write j ==> common b j) (iota 0 64) by destruct b;vm_compute.
 have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have A:=allP T i In. by rewrite Off implybF in A;exact (negbTE A).
Qed.
Lemma local_word b i xs:i<64 -> common b i=false -> dut_zero b i=false ->
 first (dport b i) xs=nth false (if i<10 then low_word b xs else high_word b xs) i.
Proof.
 move=> N Off Writes. have S:=priority _ _ N Off.
 have E:first (dport b i) xs=nth false (payload (dut b (~~(i<10))) xs) i.
 { apply latest_bit. move=> x.
   rewrite /dport /dut /left_action. case:(reset x);first by rewrite /select_word /choose /= reset_zero.
   case:(issuer b x)=>[->|[req [->|->]]];first reflexivity.
   - rewrite /pulse (proj1 (table i req N)) /local_supervisor /supervisor_rule S.
     case:(i<10);first reflexivity. by rewrite /select_word /choose /= reset_zero.
   rewrite /pulse (proj1 (proj2 (proj2 (table i req N)) b)) /local_machine.
   destruct b;last reflexivity.
   have P:pending_write i. { rewrite /dut_zero andTb in Writes. exact (negbFE Writes). }
   by rewrite P. }
 rewrite E. by case:(i<10).
Qed.
Lemma reference_word b i ys:i<64 ->common b i=false -> machine_write i ->
 first (rport b i) ys=nth false (reported_word b ys) i.
Proof.
 move=> N Off M. have S:=priority _ _ N Off.
 apply latest_bit. move=> y.
 rewrite /rport /reference_port /right_action.
 case:(y.1 && _);first by rewrite /select_word /choose /= reset_zero.
 case:(reporter b y.2)=>[->|[req [->|->]]];first reflexivity.
 - by rewrite /pulse (proj1 (proj2 (table i req N))) /supervisor_rule S.
 rewrite /pulse (proj2 (proj2 (proj2 (table i req N)) b)) /machine_rule M.
 by destruct b.
Qed.
Lemma low_index i:even_low i ->
 i<10 /\ i<64 /\ (forall b,common b i=false /\ dut_zero b i=false) /\ ref_zero i=true.
Proof.
 rewrite /even_low !in_cons in_nil orbF.
 move=> /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/orP[/eqP->|/eqP->]]]];
  repeat split;try reflexivity;destruct b;reflexivity.
Qed.
Lemma high_index i:10<=i -> i<64 ->
 common false i=false /\ ref_zero i=(i!=11).
Proof.
 move=> Hi N.
 have T:all (fun j=>(10<=j) ==> (~~common false j && (ref_zero j == (j!=11)))) (iota 0 64) by vm_compute.
 have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have /andP[/negbTE A /eqP B]:=elimT implyP (allP T i In) Hi. exact (conj A B).
Qed.
Lemma low_rule b i xs ys:even_low i ->
 (required b i xs ys <-> nth false (low_word b xs) i=false).
Proof.
 move=> E. have [Small [N [P K]]]:=low_index i E. have [Off W]:=P b.
 rewrite /required W K (local_word _ _ _ N Off W) Small. exact (iff_refl _).
Qed.
Lemma high_rule i xs ys:10<=i -> i<64 ->
 (required false i xs ys <-> nth false (high_word false xs) i=
  (if i==11 then nth false (reported_word false ys) 11 else false)).
Proof.
 move=> Hi N. have [Off K]:=high_index i Hi N.
 rewrite /required (local_word false i xs N Off Logic.eq_refl) (leq_gtF Hi) K.
 case E:(i==11);last exact (iff_refl _).
 move/eqP:E=> Eq. subst i. rewrite (reference_word false 11 ys N Off Logic.eq_refl).
 exact (iff_refl _).
Qed.
Lemma ref_rule i xs ys:i \in [::7;11] ->
 (required true i xs ys <-> nth false (reported_word true ys) i=false).
Proof.
 rewrite !in_cons in_nil orbF. move=> /orP[/eqP->|/eqP->].
 - rewrite /required (reference_word true 7 ys Logic.eq_refl Logic.eq_refl Logic.eq_refl). exact (iff_refl _).
 rewrite /required (reference_word true 11 ys Logic.eq_refl Logic.eq_refl Logic.eq_refl). exact (iff_refl _).
Qed.
Lemma pending_rule xs ys:
 (required true 10 xs ys <-> nth false (high_word true xs) 10=false).
Proof.
 rewrite /required (local_word true 10 xs Logic.eq_refl Logic.eq_refl Logic.eq_refl). exact (iff_refl _).
Qed.
Lemma rest b i:i<64 -> common b i=false -> even_low i=false ->
 if b then i \in [::7;11] \/ i= 10 \/ (dut_zero b i=true /\ ref_zero i=true)
 else 10<=i.
Proof.
 move=> N Off Other.
 have T:all (fun j=>(~~common b j && ~~even_low j) ==>
   if b then (j \in [::7;11]) || (j==10) || (dut_zero b j && ref_zero j)
   else 10<=j) (iota 0 64) by destruct b;vm_compute.
 have In:i \in iota 0 64 by rewrite mem_iota add0n leq0n.
 have E:=elimT implyP (allP T i In) (introT andP (conj (negbT Off) (negbT Other))).
 destruct b;last exact E. move/orP:E=>[/orP[A|/eqP B]|/andP[C D]].
 - exact (or_introl A).
 - exact (or_intror (or_introl B)).
 exact (or_intror (or_intror (conj C D))).
Qed.
Definition outside b xs ys:=forall i,i<64 -> common b i=false ->required b i xs ys.
Theorem compressed b xs ys:outside b xs ys <->clean b xs ys.
Proof.
 split.
 - move=> H. split.
   + move=> i L. have [_ [N [P _]]]:=low_index _ L.
     exact (proj1 (low_rule _ _ _ _ L) (H i N (proj1 (P b)))).
   destruct b.
   + exact (conj (proj1 (pending_rule xs ys) (H 10 Logic.eq_refl Logic.eq_refl))
      (conj (proj1 (ref_rule 7 xs ys Logic.eq_refl) (H 7 Logic.eq_refl Logic.eq_refl))
        (proj1 (ref_rule 11 xs ys Logic.eq_refl) (H 11 Logic.eq_refl Logic.eq_refl)))).
   move=> i Hi N. exact (proj1 (high_rule i xs ys Hi N) (H i N (proj1 (high_index _ Hi N)))).
 move=> [L H] i N Off.
 case E:(even_low i);first exact (proj2 (low_rule _ _ _ _ E) (L i E)).
 have Remaining:=rest b i N Off E.
 destruct b;last exact (proj2 (high_rule i xs ys Remaining N) (H i Remaining N)).
 case:Remaining=>[M|[->|[A B]]].
 - apply (proj2 (ref_rule _ _ _ M)).
   rewrite !in_cons in_nil orbF in M. move/orP:M=>[/eqP->|/eqP->].
   + exact (proj1 (proj2 H)).
   exact (proj2 (proj2 H)).
 - exact (proj2 (pending_rule xs ys) (proj1 H)).
 rewrite /required A B. exact Logic.I.
Qed.
Theorem output b ss:
 RFJointIRQInduction.outside b ss <->
 clean b (behead (behead ss)) (samples_at_output ss).
Proof. exact (compressed b _ _). Qed.
Theorem readback b sup xs ys:
 RFJointIRQReadback.residual b sup xs ys <->
 if sup then True else clean b xs (tagged ys).
Proof. destruct sup;first exact (iff_refl _). exact (compressed b _ _). Qed.
End RFJointIRQLatest.
Module RFJointIRQSelectedHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 RFJointIRQLedger RFJointIRQPrior RFJointIRQClosure RFJointIRQLatest.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Local Notation windows:=CSRPortPlainWalk.CSRPortPlainWalk.windows.
Section Replay.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution) (accept:RFJoint.rule).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Events:windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices).
Hypothesis Valid:RFJoint.proved accept.
Hypothesis Modes:windows choices inputs (mode choices accept).
Theorem selected b sup k start xs final rest y w x past:
 initial_run choices inputs start ->samples inputs=xs++rest ->
 RFObservation.logged choices start xs final (y::w::x::past) ->
 RFJointCycle.all_before accept (w::x::past) ->
 Store.acc 78898%num x=addr b sup -> Store.acc 19671%num y=addr b sup ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 (Store.acc 76944%num x=Store.acc (RFJointCSR.output k) y <->
  if sup then True else clean b past (tagged (w::x::past))).
Proof.
 move=> Init At Log Earlier Dut Ref Mode.
 exact (iff_trans (RFJointIRQExactRead.selected_iff _ _ _ _ Run Along Events Valid Modes
   b sup k _ _ _ _ _ _ _ _ Init At Log Earlier Dut Ref Mode) (readback b sup _ _)).
Qed.
Theorem checked b sup:
 windows choices inputs (fun start path _ _ final _ _=>before choices accept start path final) ->
 (CheckerRows.CheckerRows.property (RFJointIRQLedger.line b sup) choices
   (R.observation_phase inputs) (C.final_state result) <->
  RFJointIRQInduction.on_check b sup choices inputs result
   (fun ss=>clean b (behead (behead ss)) (samples_at_output ss))).
Proof.
 move=> Short.
 refine (iff_trans (common_reduction _ _ _ _ Run Along Events Short Modes Valid b sup) _).
 split;move=> H start stores state Init Log Root On.
 - exact (proj1 (output b stores) (H _ _ _ Init Log Root On)).
 exact (proj2 (output b stores) (H _ _ _ Init Log Root On)).
Qed.
End Replay.
End RFJointIRQSelectedHistory.


Definition irq_latest_audit :=
 (@RFJointIRQLatest.compressed,
  @RFJointIRQLatest.output,
  @RFJointIRQLatest.readback,
  @RFJointIRQSelectedHistory.selected,
  @RFJointIRQSelectedHistory.checked).
Print Assumptions irq_latest_audit.
