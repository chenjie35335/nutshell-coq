From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows LSUNoRequestCone.
From NutProof Require Import ValueFlowCertificates.
Module LSUNoRequestSlim.
Import CheckerRows.CheckerRows.
Import ActualFlatEdgeView ActualRegisterLane.
Definition positions := [::18552;18225;18226].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_18552;lo_module_0_stmt_18225;lo_module_0_stmt_18226].
Definition fields : seq (VarOrder.T*nat) := [::(80458%num,2);(80174%num,1);(80187%num,1);(80186%num,1)].
Lemma wires : all (fun p=>check_wire S.table S.base p.1 p.2) fields.
Proof. vm_compute; reflexivity. Qed.
Definition pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end.
Lemma selected : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute; reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute; reflexivity. Qed.
Lemma checked : all pending_filter statements.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Lemma member st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> InList. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Present := InList. rewrite -selected in Present.
   apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact Present.
   move=> i I. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds I).
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ checked InList).
Qed.
Lemma typed {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id width :
 List.In (id,width) fields -> TE.vtyp id (view_types view) = Fuint width.
Proof.
 move=> Member. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) id width
 (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ wires Member)).
Qed.
Lemma connection_bit {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id body :
 List.In (@Sfcnct VarOrder.T id body) statements -> List.In (id,1) fields ->
 exists b, Store.acc id (lane_store view) = [::b].
Proof.
 move=> Present Field.
 have [word [Value Sink]] := view_connections view id body (member _ Present).
 rewrite (typed view id 1 Field) in Sink. rewrite Sink.
 exact (ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit word).
Qed.
Theorem waiting {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80458%num (lane_store view) = [::false;true] ->
 Store.acc 80470%num (lane_store view) = [::false].
Proof.
 move=> State.
 have [valid Valid] := connection_bit view 80174%num (@Eref VarOrder.T 80173%num)
 ltac:(unfold statements; cbn [List.In]; tauto) ltac:(unfold fields; cbn [List.In]; tauto).
 have [lma LMA] := connection_bit view 80187%num (@Eref VarOrder.T 80463%num)
 ltac:(unfold statements; cbn [List.In]; tauto) ltac:(unfold fields; cbn [List.In]; tauto).
 have [sma SMA] := connection_bit view 80186%num (@Eref VarOrder.T 80462%num)
 ltac:(unfold statements; cbn [List.In]; tauto) ltac:(unfold fields; cbn [List.In]; tauto).
 have Front : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) (lane_store view) (LSUNoRequestCone.LSUNoRequestCone.frontier valid lma sma).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,LSUNoRequestCone.LSUNoRequestCone.frontier.
   constructor; first (split; [exact (typed view 80458%num 2 ltac:(unfold fields; cbn [List.In]; tauto))|exact State]).
   constructor; first (split; [exact (typed view 80174%num 1 ltac:(unfold fields; cbn [List.In]; tauto))|exact Valid]).
   constructor; first (split; [exact (typed view 80187%num 1 ltac:(unfold fields; cbn [List.In]; tauto))|exact LMA]).
   constructor; last constructor. split; [exact (typed view 80186%num 1 ltac:(unfold fields; cbn [List.In]; tauto))|exact SMA]. }
 exact (proj2 (LSUNoRequestCone.LSUNoRequestCone.control_value view valid lma sma 80470%num (Fuint 1) [::false] Front ltac:(unfold LSUNoRequestCone.LSUNoRequestCone.targets; by left))).
Qed.
Print Assumptions waiting.
End LSUNoRequestSlim.
