From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoVerification LoFormalVerification LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances LoExpressionFacts MscratchWriteOwnerZero X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CheckerRows X0Logic MemoryLane MemoryCertificate
 MemoryObservation MemoryHistory.

Module MemoryAssertion.
Import X0Logic.X0Logic MemoryLane.MemoryLane MemoryCertificate.MemoryCertificate MemoryHistory.MemoryHistory.
Definition band (l r:fexpr VarOrder.T) := @Eprim_binop VarOrder.T Band l r.
Definition enable req guard := band (band (band bit1 (ref req)) (ref guard)) bit1.
Lemma inactive te s req guard :
 TE.vtyp req te = Fuint 1 -> Store.acc req s = [::false] ->
 C.value (enable req guard) s te = [::true] -> False.
Proof.
 move=> Ty Off E.
 have Z0 : is_zero (C.value (enable req guard) s te).
 { unfold enable,band,ref,bit1. rewrite !value_binary.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left.
   apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left.
   cbn [L.type_of_fexpr]. rewrite Ty.
   change (C.value (@Eref VarOrder.T req) s te) with (Store.acc req s).
   by rewrite Off. }
 by rewrite E in Z0.
Qed.
Lemma node_types_frame identifier ss : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) ss -> forall te,
 TE.vtyp identifier (firrtl.LoVerification.LoVerification.node_types ss te) = TE.vtyp identifier te.
Proof.
 elim: ss => [|st rest IH] /=; first by [].
 move/andP => [Head Tail] te.
 change (TE.vtyp identifier (firrtl.LoVerification.LoVerification.node_types rest (match st with Snode sink body => TE.add sink (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) te | _ => te end)) = TE.vtyp identifier te).
 rewrite (IH Tail). destruct st; try reflexivity. exact (TE.vtyp_add_neq Head).
Qed.
Lemma complete_types_last n ss : forall te, firrtl.LoVerification.LoVerification.complete_types n.+1 ss te = firrtl.LoVerification.LoVerification.node_types ss (firrtl.LoVerification.LoVerification.complete_types n ss te).
Proof. elim: n => [|n IH] te; [reflexivity|]. simpl. exact (IH (firrtl.LoVerification.LoVerification.node_types ss te)). Qed.
Lemma complete_types_frame identifier ss : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside identifier) ss -> forall n te,
 TE.vtyp identifier (firrtl.LoVerification.LoVerification.complete_types n ss te) = TE.vtyp identifier te.
Proof. move=> Outside. elim=> [|n IH] te; first reflexivity.
 rewrite complete_types_last (node_types_frame identifier ss Outside). exact (IH te). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp LoVerification.LoVerification.complete_types.
Lemma canonical_wire v : List.In v wires ->
 TE.vtyp v CheckerSnapshot.CheckerSnapshot.canonical = Fuint 1.
Proof.
 move=> M. have /andP [W _] := checked.
 have /andP [/eqP Absent /eqP Ty] := N.all_list_member _ _ _ _ W M.
 have [Frame _] := CheckerSnapshot.CheckerSnapshot.scan_absent v lo_module_0_stmts (CheckerSnapshot.CheckerSnapshot.M.empty bool) Absent.
 unfold CheckerSnapshot.CheckerSnapshot.canonical. rewrite (complete_types_frame _ _ Frame).
 exact Ty.
Qed.
Lemma root_property choices phase states state n req guard pred :
 C.state_at [::] states = Some state ->
 List.In req wires -> List.In pred comparisons ->
 (Store.acc req (C.current_values state) = [::false] \/ Store.acc pred (C.current_values state) = [::true]) ->
 LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num n choices phase
   (enable req guard) (ref pred) states.
Proof.
 move=> Root Req Pred Cases.
 apply (proj2 (instance_free_all_instances_at_root 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts n choices phase (enable req guard)
   (ref pred) states nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> [_ Val]. destruct Cases as [Off|TrueBit].
 - rewrite (F.invalid_free_value (enable req guard) choices phase [::] (F.PropertyEnable n)
    (C.current_values state) CheckerSnapshot.CheckerSnapshot.canonical Logic.eq_refl) in Val.
   exfalso. exact (inactive _ _ req guard (canonical_wire _ Req) Off (Some_inj Val)).
 - split.
   + have /andP [_ K] := checked.
     have Key := eqP (N.all_list_member _ _ _ _ K Pred).
     have Ty := CheckerSnapshot.CheckerSnapshot.predicate_type pred Key.
     unfold CheckerSnapshot.CheckerSnapshot.canonical, CheckerSnapshot.CheckerSnapshot.base in Ty.
     exact Ty.
   + change (Some (Store.acc pred (C.current_values state)) = Some [::true]). exact (f_equal (@Some bits) TrueBit).
Qed.
End MemoryAssertion.

(* The correspondence obligations remain explicit for the end-to-end
   pipeline refinement. No memory valid, commit exception, or predicate
   value occurs in these hypotheses. *)
Definition store_fault_alignment choices inputs result :=
 MemoryHistory.MemoryHistory.alignment choices inputs (LoCircuit.LoCircuit.final_state result)
   MemoryCertificate.MemoryCertificate.stores 6 15.
Definition load_fault_alignment choices inputs result :=
 MemoryHistory.MemoryHistory.alignment choices inputs (LoCircuit.LoCircuit.final_state result)
   MemoryCertificate.MemoryCertificate.loads 4 13.

Theorem store_exception_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result ->
 store_fault_alignment choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_3_84 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Scope.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 have Root := CheckerSnapshot.CheckerSnapshot.root Snap.
 apply (MemoryAssertion.root_property choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result) state 84 10103%num 10109%num 10108%num Root
   ltac:(do 2 right; by left) ltac:(by left)).
 have [Blocked|Held] := MemoryHistory.MemoryHistory.observed choices inputs result MemoryCertificate.MemoryCertificate.stores 6 15 state Run Scope Root.
 - left. exact (MemoryObservation.MemoryObservation.write_invalid Snap Blocked).
 - right. exact (proj1 (MemoryObservation.MemoryObservation.predicates Snap Held)).
Qed.
Print Assumptions store_exception_at_observation.

Theorem load_exception_at_observation choices inputs result :
 generated_lo_run choices inputs = Some result ->
 load_fault_alignment choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_87 choices
   (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run Scope.
 have [state [te Snap]] := CheckerSnapshot.CheckerSnapshot.observed choices inputs result Run.
 have Root := CheckerSnapshot.CheckerSnapshot.root Snap.
 apply (MemoryAssertion.root_property choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result) state 87 10112%num 10116%num 10115%num Root
   ltac:(do 3 right; by left) ltac:(do 2 right; by left)).
 have [Blocked|Held] := MemoryHistory.MemoryHistory.observed choices inputs result MemoryCertificate.MemoryCertificate.loads 4 13 state Run Scope Root.
 - left. exact (MemoryObservation.MemoryObservation.read_invalid Snap Blocked).
 - right. exact (proj2 (MemoryObservation.MemoryObservation.predicates Snap Held)).
Qed.
Print Assumptions load_exception_at_observation.
