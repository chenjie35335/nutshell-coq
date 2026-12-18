From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 MemoryReportFlagBits MemoryReportFlagCone MemoryReportFlagStep.
Module MemoryReportReadAdvance.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module O := MemoryReportFlagCone.MemoryReportFlagCone.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma field_value te store front id typ word :
 V.frontier_facts te store front -> List.In (id,(typ,word)) front -> Store.acc id store = word.
Proof.
 move=> Facts Member. unfold V.frontier_facts in Facts.
 exact (proj2 ((proj1 (List.Forall_forall _ _) Facts) _ Member)).
Qed.
Lemma pending r w rr wr :
 (rr = true \/ (r = true /\ wr = false)) -> O.next_read r w rr wr false = true.
Proof. destruct r,w,rr,wr; cbn [O.next_read O.pending_read]; intros H; try reflexivity; destruct H as [H|[H K]]; congruence. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Theorem advance choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 2%num (lane_store view)) = true ->
 is_zero (Store.acc 1808%num (lane_store view)) = true ->
 (is_zero (Store.acc 1835%num (lane_store view)) = false \/
  (Store.acc 13%num (lane_store view) = [::true] /\
   is_zero (Store.acc 1852%num (lane_store view)) = true)) ->
 Store.acc 13%num (C.next_registers (view_state view)) = [::true].
Proof.
 move=> Init Trace Normal NoResponse Source.
 have [r [w [rr [wr [response Front]]]]] := MemoryReportFlagBits.MemoryReportFlagBits.frontier
 choices init start xs Init phase previous sample states view Trace.
 have Read := field_value _ _ _ 13%num (Fuint 1) [::r] Front
 ltac:(unfold O.frontier; cbn [List.In]; tauto).
 have RReq := field_value _ _ _ 1835%num (Fuint 1) [::rr] Front
 ltac:(unfold O.frontier; cbn [List.In]; tauto).
 have WReq := field_value _ _ _ 1852%num (Fuint 1) [::wr] Front
 ltac:(unfold O.frontier; cbn [List.In]; tauto).
 have Resp := field_value _ _ _ 1808%num (Fuint 1) [::response] Front
 ltac:(unfold O.frontier; cbn [List.In]; tauto).
 rewrite Resp in NoResponse. destruct response; first discriminate.
 have Pending : rr = true \/ (r = true /\ wr = false).
 { destruct Source as [Issue|[Saved NoWrite]].
   - rewrite RReq in Issue. destruct rr; [by left|discriminate].
   - rewrite Read in Saved. injection Saved as Saved.
     rewrite WReq in NoWrite. destruct wr; first discriminate.
     right. exact (conj Saved Logic.eq_refl). }
 have Next := MemoryReportFlagStep.MemoryReportFlagStep.next_value view true r w rr wr false Front.
 change (Store.acc 13%num (C.next_registers (view_state view)) =
 [::if is_zero (Store.acc 2%num (lane_store view)) then O.next_read r w rr wr false else false]) in Next.
 rewrite Normal (pending r w rr wr Pending) in Next. exact Next.
Qed.
Print Assumptions advance.
End MemoryReportReadAdvance.
