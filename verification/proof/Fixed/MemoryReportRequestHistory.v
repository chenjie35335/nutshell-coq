From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution MemoryDataHistory
 MemoryReportFlagStep MemoryReportFlagBoolean MemoryReportSourceCases.
Module MemoryReportRequestHistory.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryDataHistory.MemoryDataHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation flag := (MemoryReportFlagStep.MemoryReportFlagStep.reg).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
(* The formal reporter samples a presented request (valid), not req.fire. *)
Definition requested choices read start xs packet :=
 exists prefix sample suffix previous after
 (view:edge_view choices (F.Cycle (size prefix)) previous sample after),
 xs = prefix ++ sample :: suffix /\ ProtocolRun.execute choices start prefix previous /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::]
 previous sample false = Some after /\ H.issue read (lane_store view) /\ packet = lane_store view.
Lemma extend choices read start xs packet sample :
 requested choices read start xs packet -> requested choices read start (rcons xs sample) packet.
Proof.
 move=> [prefix [input [suffix [before [after [view [Eq Rest]]]]]]].
 exists prefix,input,(rcons suffix sample),before,after,view.
 split; last exact Rest. by rewrite Eq rcons_cat.
Qed.
Section Runtime.
Variables (choices:LoFormalExpr.LoFormalExpr.invalid_choices) (read:bool)
 (recorded:Store.t -> Store.t -> Prop).
Hypothesis Capture : forall phase previous sample states (view:edge_view choices phase previous sample states),
 H.issue read (lane_store view) -> recorded (lane_store view) (C.next_registers (view_state view)).
Hypothesis Keep : forall packet phase previous sample states (view:edge_view choices phase previous sample states),
 H.quiet (lane_store view) -> recorded packet (lane_store view) -> recorded packet (C.next_registers (view_state view)).
Hypothesis Carry : forall packet phase previous sample states (view:edge_view choices phase previous sample states) old,
 C.state_at [::] previous = Some old -> recorded packet (C.next_registers old) -> recorded packet (lane_store view).
Theorem history init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall final state, ProtocolRun.execute choices start xs final -> C.state_at [::] final = Some state ->
 Store.acc (flag read) (C.next_registers state) = [::true] ->
 exists packet, requested choices read start xs packet /\ recorded packet (C.next_registers state).
Proof.
 move=> Init. elim/last_ind: xs => [|xs sample IH] final state Trace Root Live.
 - have [old [At [_ Zero]]] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.initialized read choices _ _ Init.
   change (Some start = Some final) in Trace. injection Trace as Same. subst final.
   rewrite Root in At. injection At as Same. subst old. rewrite Zero in Live. discriminate.
 - have [previous [Before Eval]] := ProtocolRun.split_last choices start xs sample final Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have At := view_root view. rewrite Root in At. injection At as Same. subst state.
   have Cases := MemoryReportSourceCases.MemoryReportSourceCases.capture_or_hold
    choices read init start xs Init _ _ _ _ view Before Live.
   destruct Cases as [Source|[Quiet Held]].
   + exists (lane_store view). split; last exact (Capture _ _ _ _ view Source).
     exists xs,sample,[::],previous,final,view. split; first by rewrite cats1.
     exact (conj Before (conj Eval (conj Source Logic.eq_refl))).
   + have [old [bit [OldRoot Word]]] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.prefix_bit
      choices read init start xs Init previous Before.
     have Current : Store.acc (flag read) (lane_store view) = [::bit]
      by rewrite (MemoryReportFlagStep.MemoryReportFlagStep.current_carry view read old OldRoot) Word.
     destruct bit; last (rewrite Current in Held; discriminate).
     have [packet [Found Saved]] := IH previous old Before OldRoot Word.
     exists packet. split; first exact (extend _ _ _ _ _ _ Found).
     exact (Keep packet _ _ _ _ view Quiet (Carry packet _ _ _ _ view old OldRoot Saved)).
Qed.
Theorem origin init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous -> Store.acc (flag read) (lane_store view) = [::true] ->
 exists packet, requested choices read start xs packet /\ recorded packet (lane_store view).
Proof.
 move=> Init phase previous sample states view Trace Live.
 have [old [bit [Root Word]]] := MemoryReportFlagBoolean.MemoryReportFlagBoolean.prefix_bit
 choices read init start xs Init previous Trace.
 have Current : Store.acc (flag read) (lane_store view) = [::bit]
 by rewrite (MemoryReportFlagStep.MemoryReportFlagStep.current_carry view read old Root) Word.
 destruct bit; last (rewrite Current in Live; discriminate).
 have [packet [Found Saved]] := history init start xs Init previous old Trace Root Word.
 exists packet. split; first exact Found.
 exact (Carry packet _ _ _ _ view old Root Saved).
Qed.
End Runtime.
Print Assumptions history.
Print Assumptions origin.
End MemoryReportRequestHistory.
