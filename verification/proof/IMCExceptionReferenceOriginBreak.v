From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceImmediateMuxSemantics
  DecoderMaskProjection DecoderMaskDisjoint MscratchWriteOwnerZero.
From NutProof Require IMCExceptionReferenceOriginDefault.

Module IMCExceptionReferenceOriginBreak.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Local Opaque TE.vtyp Store.acc.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.

(* Little-endian bits of 0x9002. Only the low halfword participates. *)
Definition c_ebreak := [::false;true;false;false; false;false;false;false;
                          false;false;false;false; true;false;false;true].
Definition possible (mask value:bits) (exceptions:seq VarOrder.T) r :=
 (class_id r \in exceptions) ||
 (andB (low 16 (literal32 r)) mask != andB value (low 16 (mask32 r))).
Lemma coverage : all (fun id=>id \in targets) guards=true.
Proof. vm_compute; reflexivity. Qed.
Lemma break_masks : all (possible (ones 16) c_ebreak [::25679%num;26790%num]) all_rows=true.
Proof. vm_compute; reflexivity. Qed.
Lemma add_row : List.In row_25679 all_rows.
Proof. unfold all_rows. do 42 right; by left. Qed.
Lemma jalr_row : List.In row_26790 all_rows.
Proof. unfold all_rows. do 55 right; by left. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation decoded := (low 16 (Store.acc 14936%num s)).
Local Notation eqn := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).

Lemma guard_clear r : List.In r all_rows ->
 is_zero (Store.acc (guard_id r) s)=true -> is_zero (Store.acc (class_id r) s)=true.
Proof.
 move=>Member Off. case Shape:(and_other r)=>[other|].
 - have In:List.In (class_statement r) (row_statements r).
   { unfold row_statements. rewrite Shape. right; right; by left. }
   unfold class_statement in In. rewrite Shape in In.
   have [_ V]:=node_legacy _ _ _ _ _ _ _ (node_equation view r _ _ Member In) Logic.eq_refl.
   rewrite value_binary !value_ref in V.
   rewrite V. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
   exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left _ _ _ _ Off).
 - have Eq:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ simple_classes Member.
   rewrite Shape in Eq. move/eqP:Eq=>Eq. by rewrite Eq.
Qed.
Lemma other_clear r other : List.In r all_rows -> and_other r=Some other ->
 is_zero (Store.acc other s)=true -> is_zero (Store.acc (class_id r) s)=true.
Proof.
 move=>Member Shape Off.
 have In:List.In (class_statement r) (row_statements r).
 { unfold row_statements. rewrite Shape. right; right; by left. }
 unfold class_statement in In. rewrite Shape in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (node_equation view r _ _ Member In) Logic.eq_refl.
 have G:=actual_type r view (guard_id r) Member ltac:(unfold type_targets;by left).
 have O:=actual_type r view other Member ltac:(unfold type_targets;rewrite Shape;right;right;by left).
 rewrite value_binary !value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite V G O. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Off).
Qed.
Lemma all_clear mask value exceptions :
 size mask= 16 ->
 all (possible mask value exceptions) all_rows=true ->
 andB decoded mask=value ->
 (forall id, List.In id exceptions -> is_zero (Store.acc id s)=true) ->
 forall id, List.In id guards -> is_zero (Store.acc id s)=true.
Proof.
 move=>Width Table Selected Rest id In.
 have Has:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ coverage In.
 have Target:=listed id targets Has. unfold targets in Target.
 apply List.in_app_or in Target as [Target|[Eq|Nil]].
 - apply List.in_map_iff in Target as [r [Eq Member]]. subst id.
   have T:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table Member.
   unfold possible in T. move/orP:T=>[Special|Miss].
   + exact (Rest _ (listed _ _ Special)).
   + apply (guard_clear r Member).
     case G:(is_zero (Store.acc (guard_id r) s)); first reflexivity.
     have Pattern:=selected_pattern r view Member G.
     have Low:=f_equal (low 16) Pattern.
     have Bound:16<=32 by reflexivity.
     rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB (low_low _ Bound) in Low.
     have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 16 decoded
       (low 16 (mask32 r)) mask (size_low _ _) (size_low _ _) Width.
     rewrite Low Selected in Cross. by rewrite Cross eqxx in Miss.
 - subst id. by rewrite (disabled_false view).
 - by case:Nil.
Qed.
Lemma rd_test px pt x t :
 reference_type_position_statement px=@Snode VarOrder.T x
   (@Eprim_unop VarOrder.T (Uextr 11 7) (@Eref VarOrder.T 14936%num)) ->
 reference_type_position_statement pt=@Snode VarOrder.T t
   (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T x) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 valid_position px=true -> valid_position pt=true ->
 extract 11 7 decoded=zeros 5 -> is_zero (Store.acc t s)=true.
Proof.
 move=>EX ET VX VT RD.
 have B:11+1<=16 by reflexivity.
 unfold extract in RD. rewrite (low_low _ B) in RD.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (eqn px x _ EX VX) Logic.eq_refl.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (eqn pt t _ ET VT) Logic.eq_refl.
 change (TE.vtyp x te=Fuint 5) in T.
 change (Store.acc x s=LoCircuit.LoCircuit.fit (Fuint 5) (extract 11 7 (Store.acc 14936%num s))) in V.
 unfold extract in V. rewrite RD in V.
 rewrite value_binary value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr] in W.
 by rewrite W T V.
Qed.
Lemma left_clear position dst a b :
 reference_type_position_statement position=@Snode VarOrder.T dst
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 valid_position position=true ->
 is_zero (Store.acc a s)=true -> is_zero (Store.acc dst s)=true.
Proof.
 move=>Eq Valid Clear.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (eqn position dst _ Eq Valid) Logic.eq_refl.
 rewrite value_binary !value_ref in V. rewrite V.
 apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 exact (MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left _ _ _ _ Clear).
Qed.
Lemma add_clear : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 25679%num s)=true.
Proof.
 move=>R. apply (other_clear row_25679 40476%num add_row Logic.eq_refl).
 apply (left_clear (186,112) 40476%num 40479%num 40478%num Logic.eq_refl Logic.eq_refl).
 exact (rd_test (186,108) (186,109) 40481%num 40479%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl R).
Qed.
Lemma jalr_clear : extract 11 7 decoded=zeros 5 -> is_zero (Store.acc 26790%num s)=true.
Proof.
 move=>R. apply (other_clear row_26790 40424%num jalr_row Logic.eq_refl).
 exact (rd_test (187,68) (187,69) 40426%num 40424%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl R).
Qed.
Theorem break_no_handler :
 decoded=c_ebreak -> forall id, List.In id guards -> is_zero (Store.acc id s)=true.
Proof.
 move=>Break. have R:extract 11 7 decoded=zeros 5 by rewrite Break.
 apply (all_clear (ones 16) c_ebreak [::25679%num;26790%num] Logic.eq_refl break_masks).
 - by rewrite Break.
 - move=>id [E|[E|[]]]; subst id; [exact (add_clear R)|exact (jalr_clear R)].
Qed.
Lemma unhandled :
 is_zero (Store.acc 9772%num s)=false ->
 (forall id,List.In id guards -> is_zero (Store.acc id s)=true) ->
 is_zero (Store.acc 22229%num s)=false /\ Store.acc 14810%num s=[::true].
Proof.
 move=>Valid NoneActive. have D:=proj2 (active_default view Valid) NoneActive.
 split; first exact D. apply (active_word view).
 apply (proj2 (valid_and_origin view)). split; first exact Valid.
 unfold sources. apply/orP; right. by rewrite /default_event /enabled D.
Qed.
Theorem break_event :
 is_zero (Store.acc 9772%num s)=false -> decoded=c_ebreak ->
 is_zero (Store.acc 22229%num s)=false /\ Store.acc 14810%num s=[::true].
Proof. move=>V Break. exact (unhandled V (break_no_handler Break)). Qed.
End Actual.
Print Assumptions all_clear.
Print Assumptions break_no_handler.
Print Assumptions break_event.
End IMCExceptionReferenceOriginBreak.
