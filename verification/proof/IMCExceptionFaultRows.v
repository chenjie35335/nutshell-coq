From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceRFEffectSemantics
 ReferenceRFActiveEffectBindings DecoderMaskDisjoint MscratchWriteOwnerZero ReferenceRFSharedTypeCertificates.

Module IMCExceptionFaultRows.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.

(* The five inherently nonwriting encodings do not need a destination premise.
   For a trapping load, use its own deasserted alignment flag. *)
Inductive instruction := ECALL | EBREAK | LH | LW | LHU | LWU | LD | SH | SW | SD.
Definition selected i := match i with
 | ECALL=>row_30276 | EBREAK=>row_30289
 | LH=>row_32041 | LW=>row_31682 | LHU=>row_31021 | LWU=>row_28704 | LD=>row_28347
 | SH=>row_30547 | SW=>row_30298 | SD=>row_28098 end.
Definition load_alignment i := match i with
 | LH=>Some 32143%num | LW=>Some 31784%num | LHU=>Some 31123%num
 | LWU=>Some 28806%num | LD=>Some 28449%num | _=>None end.
Definition load_failed i (s:Store.t) := match load_alignment i with
 | None=>True | Some flag=>is_zero (Store.acc flag s)=true end.
Lemma selected_member i : List.In (selected i) all_rows.
Proof.
 destruct i;unfold selected,all_rows.
 - do 81 right;left;reflexivity.
 - do 82 right;left;reflexivity.
 - do 89 right;left;reflexivity.
 - do 88 right;left;reflexivity.
 - do 86 right;left;reflexivity.
 - do 64 right;left;reflexivity.
 - do 63 right;left;reflexivity.
 - do 84 right;left;reflexivity.
 - do 83 right;left;reflexivity.
 - do 62 right;left;reflexivity.
Qed.
Definition key i:=guard_id (selected i).
Definition covered i r := (0<size (row_flags r)) &&
 (head 0%num (row_flags r) \in targets) &&
 ((head 0%num (row_flags r) != key i) ||
 match load_alignment i with None=>false | Some f=>f \in row_flags r end).
Lemma write_coverage i : all (covered i) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows=true.
Proof. destruct i;vm_compute;reflexivity. Qed.
Lemma disjoint i : all (fun r=>(class_id r==key i) ||
 (andB (literal32 (selected i)) (mask32 r) != andB (literal32 r) (mask32 (selected i)))) all_rows=true.
Proof. destruct i;vm_compute;reflexivity. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma other_class_zero i r :
 is_zero (Store.acc (key i) wires)=false -> List.In r all_rows -> class_id r != key i ->
 is_zero (Store.acc (class_id r) wires)=true.
Proof.
 move=>Active Member Different.
 have X:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (disjoint i) Member.
 rewrite (negbTE Different) orFb in X.
 have Off:is_zero (Store.acc (guard_id r) wires)=true.
 { case Guard:(is_zero (Store.acc (guard_id r) wires));first reflexivity.
   have A:=selected_pattern (selected i) view (selected_member i) Active.
   have B:=selected_pattern r view Member Guard.
   have [W1 _]:=proj1 (List.Forall_forall _ _) padded (selected i) (selected_member i).
   have [W2 _]:=proj1 (List.Forall_forall _ _) padded r Member.
   have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32 (low 32 (Store.acc 14936%num wires))
     (mask32 (selected i)) (mask32 r) (size_low _ _) W1 W2.
   rewrite A B in Cross. by rewrite Cross eqxx in X. }
 case Shape:(and_other r)=>[other|].
 - have In:List.In (class_statement r) (row_statements r).
   { unfold row_statements. rewrite Shape. right;right;left;reflexivity. }
   unfold class_statement in In. rewrite Shape in In.
   have [_ V]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _
       (node_equation view r _ _ Member In) Logic.eq_refl.
   rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V.
   rewrite V. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left _ _ _ _ Off).
 - have Eq:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member.
   rewrite Shape in Eq. move/eqP:Eq=>Eq. by rewrite Eq.
Qed.
Theorem fault_inactive i :
 is_zero (Store.acc (key i) wires)=false -> load_failed i wires ->
 forall config, List.Forall (fun r=>row_active config wires r=false)
   ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 move=>Active Failed config. apply List.Forall_forall. move=>r Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (write_coverage i) Member.
 unfold covered in Check. move/andP:Check=>[/andP[Nonempty In] /orP[Different|Aligned]].
 - have At:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ In.
   have Off:is_zero (Store.acc (head 0%num (row_flags r)) wires)=true.
   { unfold targets in At. apply List.in_app_or in At as [Mapped|[Same|Absent]];last contradiction.
     - apply List.in_map_iff in Mapped as [k [Equal KM]].
       rewrite -Equal in Different |- *. exact(other_class_zero i k Active KM Different).
     - by rewrite -Same (disabled_false view). }
   unfold row_active. move: Nonempty Off.
   case: (row_flags r)=>[|id tail]; first by [].
   move=> _ Off. cbn [head] in Off. cbn [all]. by rewrite Off.
 - unfold load_failed in Failed. move: Aligned Failed.
   case: (load_alignment i)=>[flag|]; last by [].
   move=> Aligned Failed.
   unfold row_active. case All:(all (fun id=> ~~is_zero (Store.acc id wires)) (row_flags r));last reflexivity.
   have Enabled:=(elimT allP All) flag Aligned. by rewrite Failed in Enabled.
Qed.
End Actual.
Print Assumptions fault_inactive.
End IMCExceptionFaultRows.
