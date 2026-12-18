From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortLoadHistoryControl RFPortJointAlignFunc LSUIdleHistory.
Module MemoryWidthEX.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane ForwardNodes.ForwardNodes LoRunPrefixSamples.LoRunPrefixSamples.
Lemma p101:chain S.table S.base regs 3 101%num 80194%num [::93896;23194;18532].
Proof. vm_compute;reflexivity. Qed.
Lemma t80194:check_wire S.table S.base 80194%num 3.
Proof. vm_compute;reflexivity. Qed.
Lemma extract_node:check_node dictionary lo_module_0_stmt_17990.
Proof. vm_compute;reflexivity. Qed.
Definition positions:=[::18218].
Definition ss:=[::lo_module_0_stmt_18218].
Lemma outside:~~ KeyTrie.seen 80194%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma locations : CheckerWiring.select positions = ss.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Definition code s:=low 2 (Store.acc 8366%num s).
Lemma pad bits:size bits= 2 ->
 C.fit (Fuint 3) (LoFirrtl.eunop_op (Upad 3) (Fuint 2) bits)=bits++[::false].
Proof.
 case:bits=>[|a [|b [|c d]]];try discriminate. by destruct a,b.
Qed.
Theorem actual choices inputs start xs rest previous sample states
 (v:edge_view choices (F.Cycle (size xs)) previous sample states):
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs=cat xs rest -> ProtocolRun.execute choices start xs previous ->
 let s:=lane_store v in
 Store.acc 80468%num s=code s /\ Store.acc 101%num s=code s++[::false].
Proof.
 move=> Init Along Split Trace s.
 have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed _ _ _ _ _ _ _ _ v Init Along Split Trace.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Op:=RFJointAlignFunc.actual Snap Idle.
 have [Ty Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _ (find_member _ extract_node)) Logic.eq_refl.
 change (TE.vtyp 80468%num (view_types v)=Fuint 2) in Ty.
 change (Store.acc 80468%num s=C.fit (Fuint 2)
  (LoFirrtl.eunop_op (Uextr 1 0) (TE.vtyp 80169%num (view_types v)) (Store.acc 80169%num s))) in Val.
 change (Store.acc 80169%num s=C.fit (Fuint 7) (Store.acc 8366%num s)) in Op.
 rewrite (wire Snap _ _ RFLoadControl.t80157) Op in Val.
 change (Store.acc 80468%num s=C.fit (Fuint 2) (extract 1 0 (C.fit (Fuint 7) (Store.acc 8366%num s)))) in Val.
 rewrite -(@low_as_extract 2 _ (erefl true)) !fit_uint_low
  (low_low _ (Logic.eq_refl true:2<=2)) (low_low _ (Logic.eq_refl true:2<=7)) in Val.
 split;first exact Val.
 have [z [E Save]]:=S.connections Snap _ _ (connection_pending _ _ (member lo_module_0_stmt_18218 ltac:(by left)) outside).
 change (Some (LoFirrtl.eunop_op (Upad 3) (TE.vtyp 80468%num (view_types v)) (Store.acc 80468%num s))=Some z) in E.
 change (Store.acc 80468%num s=code s) in Val.
 rewrite Ty Val in E. rewrite (path_value Snap _ _ _ _ p101) Save (wire Snap _ _ t80194) -(Some_inj E) fit_idempotent.
 have W:size (code s)= 2 by rewrite /code size_low.
 exact (pad (code s) W).
Qed.
Print Assumptions actual.
End MemoryWidthEX.
