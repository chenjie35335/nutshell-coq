From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutFixed Require Import RFPortTypes.
Import ReferenceTypes.
Module RFEffect.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.

(* A reference write is chosen by the first enabled, destination-matching
   instruction row. The disabled path retains the current reference bank. *)
Fixpoint winner cfg s (xs:seq write_row) : option VarOrder.T :=
 match xs with
 | [::] => None
 | x::rest => if row_active cfg s x then Some (row_data x) else winner cfg s rest
 end.
Definition reference_source e s :=
 if is_zero (Store.acc 11610%num s) then state_reg e else
 if winner (config e) s writes is Some v then v else state_reg e.
Lemma selected cfg s old xs : apply_rows cfg s (Store.acc old s) xs =
 low 64 (Store.acc (if winner cfg s xs is Some v then v else old) s).
Proof.
 induction xs as [|x xs IH]; first reflexivity.
 cbn [apply_rows winner]. destruct (row_active cfg s x); [reflexivity|exact IH].
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table S.base TE.vtyp lanes dictionary writes.
Lemma facts e : List.In e lanes ->
 encoding (config e) /\ layout_valid (config e) writes (paths e) /\
 left_source (path e) = RFTrace.bank (index e) /\ width (target (path e)) = 64.
Proof.
 move=> In. have Cert := N.all_list_member _ _ _ _ checked In.
 move/andP: Cert=> [/andP[/andP[/andP[/andP[Pos Bound] /andP[Width /eqP Literal]] Layout] /eqP DUT] /eqP Size].
 exact (conj (conj Width (conj Bound Literal)) (conj Layout (conj DUT Size))).
Qed.
Lemma pending_link e : List.In e lanes -> List.In (connections e) nut_pending.
Proof.
 move=> In. have /andP [_ Outside] := N.all_list_member _ _ _ _ link_wire In.
 unfold nut_pending,C.pending. apply List.filter_In. split; last exact Outside.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts link_positions).
 - move=> i Member. exact (N.all_list_member _ _ _ _ link_ok Member).
 - rewrite links. exact (List.in_map connections lanes e In).
Qed.
Local Opaque C.pending.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem effect e : List.In e lanes ->
 C.fit (Fuint 64) (Store.acc (right_source (path e)) s) =
 low 64 (Store.acc (reference_source e s) s).
Proof.
 move=> In.
 have [Enc [Layout _]] := facts e In.
 have /andP [Width _] := N.all_list_member _ _ _ _ link_wire In.
 have T := wire snap _ _ Width.
 have [word [Ev Save]] := S.connections snap _ _ (pending_link e In).
 change (Some (Store.acc (state_reg e) s) = Some word) in Ev.
 rewrite -(Some_inj Ev) T in Save.
 have All := lane_equations snap e In. unfold actual in All.
 apply List.Forall_app in All as [Aliases Core].
 have H := List.Forall_inv Aliases.
 have G := List.Forall_inv (List.Forall_inv_tail Aliases).
 have R := List.Forall_inv (List.Forall_inv_tail (List.Forall_inv_tail Aliases)).
 have [Th Vh] := P.node_legacy choices phase [::] te s _ _ H Logic.eq_refl.
 have [Tg Vg] := P.node_legacy choices phase [::] te s _ _ G Logic.eq_refl.
 have [Tr Vr] := P.node_legacy choices phase [::] te s _ _ R Logic.eq_refl.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Th,Vh,Tg,Vg,Vr.
 rewrite T in Th,Vh. rewrite P.value_ref Save P.fit_idempotent in Vh.
 have Base : low 64 (Store.acc (hold e) s) = low 64 (Store.acc (state_reg e) s).
 { by rewrite Vh -!P.fit_uint_low P.fit_idempotent. }
 have Types := lane_paths_typed snap e In.
 have Ta : TE.vtyp (active e) te = Fuint 64 := layout_root_wide te _ _ Th Types.
 have E := layout_value choices phase [::] (config e) te s (hold e)
   (Store.acc (state_reg e) s) writes Enc Th (paths e) Layout
   (lane_rows_typed snap) Types Core Base.
 change (low 64 (Store.acc (active e) s) = apply_rows (config e) s (Store.acc (state_reg e) s) writes) in E.
 rewrite Ta Th in Tg,Vg.
 rewrite (P.value_mux64 (@Eref VarOrder.T 11610%num) (@Eref VarOrder.T (active e))
    (@Eref VarOrder.T (hold e)) s te Ta Th) !P.value_ref in Vg.
 change (TE.vtyp (gate e) te = Fuint 64) in Tg.
 rewrite Tg P.value_ref Vg P.fit_idempotent in Vr.
 rewrite Vr P.fit_idempotent P.fit_uint_low /reference_source.
 case: (is_zero (Store.acc 11610%num s)); first exact Base.
 rewrite E. exact (selected _ _ _ _).
Qed.
End Runtime.
End RFEffect.
Print Assumptions RFEffect.effect.
