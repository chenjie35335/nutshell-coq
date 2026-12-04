From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel DUTRFSharedInitialization
 ReferenceRFSharedInitialization.
Module SharedRFInitialCorrespondence.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D := DUTRFSharedMetadata.DUTRFSharedMetadata.
Module M := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module R := LoFormalCircuit.LoFormalCircuit.

(* Only the initialization base of the RF relation.  This does not assert
   cycle preservation, or identify reference storage with checker-next. *)
Definition rf_storage_correspondence state : Prop :=
 forall d r, List.In d D.lanes -> List.In r M.lanes ->
 P.rf_index d = M.lane_index r ->
 Store.acc (P.rf_register d) (C.current_values state) =
 Store.acc (M.current_register r) (C.current_values state) /\
 Store.acc (P.rf_register d) (C.next_registers state) =
 Store.acc (M.current_register r) (C.next_registers state).

Theorem initial_rf_storage_correspondence choices inputs states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num)
   [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
   rf_storage_correspondence state.
Proof.
 move=> Run.
 have [state [Root DUT]] :=
   DUTRFSharedInitialization.DUTRFSharedInitialization.initial_all_nonzero_rf_zero
     choices inputs states Run.
 have [reference_state [ReferenceRoot REF]] :=
   ReferenceRFSharedInitialization.ReferenceRFSharedInitialization.initial_all_nonzero_rf_zero
     choices inputs states Run.
 rewrite Root in ReferenceRoot.
 have Equal := Some_inj ReferenceRoot. subst reference_state.
 exists state. split; first exact Root.
 move=> d r DMember RMember SameIndex.
 have [DC DN] := (proj1 (List.Forall_forall _ _) DUT) d DMember.
 have [RC RN] := (proj1 (List.Forall_forall _ _) REF) r RMember.
 split; [by rewrite DC RC | by rewrite DN RN].
Qed.
Print Assumptions initial_rf_storage_correspondence.
End SharedRFInitialCorrespondence.
