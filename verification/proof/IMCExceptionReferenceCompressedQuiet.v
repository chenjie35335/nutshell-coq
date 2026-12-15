From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceRFSharedTypeCertificates DecoderMaskProjection.
From NutProof Require IMCExceptionReferenceBareMemory IMCExceptionReferenceOriginBreak.

Module IMCExceptionReferenceCompressedQuiet.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Local Notation to_list := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
Local Opaque Store.acc TE.vtyp.

(* The low two bits classify each actual handler, including the additional
   register tests in the C.LWSP and C.LDSP class guards. *)
Definition full r := low 2 (literal32 r)==ones 2.
Definition grouped (rs:list mask_row) (wide:bool) :=
 List.map class_id (List.filter (fun r=>full r==wide) rs).
Definition group := grouped all_rows.
Definition memory_keys : seq VarOrder.T :=
 [::27167%num;24204%num;26844%num;23905%num;27790%num;24778%num;27562%num;24549%num].
Lemma checked_masks : all (fun r=>low 2 (mask32 r)==ones 2) all_rows=true.
Proof. vm_compute; reflexivity. Qed.
Lemma short_coverage : all (fun id=>id \in guards) (group false)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma memory_coverage : all (fun id=>id \in group false) memory_keys=true.
Proof. vm_compute; reflexivity. Qed.
Lemma short_count : size (group false)=32.
Proof. vm_compute; reflexivity. Qed.


Lemma group_row (rs : list mask_row) wide id :
 id \in grouped rs wide ->
 exists r, class_id r=id /\ List.In r rs /\ full r=wide.
Proof.
 move=>Member. have M:=to_list _ _ _ Member. unfold grouped in M.
 apply List.in_map_iff in M as [r [Same In]].
 apply List.filter_In in In as [Row Kind]. move/eqP:Kind=>Kind.
 exists r. by split; [exact Same|split].
Qed.
Lemma group_row_all wide id :
 id \in group wide -> exists r, class_id r=id /\ List.In r all_rows /\ full r=wide.
Proof.
 case: wide; [exact (group_row all_rows true id)|exact (group_row all_rows false id)].
Qed.
Lemma pattern_length (d:bits) r :
 low 2 (mask32 r)=ones 2 ->
 andB (low 32 d) (mask32 r)=literal32 r ->
 (low 2 d==ones 2)=full r.
Proof.
 move=>Mask Eq. have Low:=f_equal (low 2) Eq.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB Mask
   (low_low _ (Logic.eq_refl true:2<=32)) in Low.
 have One:=andB1 (low 2 d). rewrite size_low in One.
 rewrite One in Low. by rewrite Low.
Qed.
Definition full_keys : seq VarOrder.T := [:: 33018%num;32893%num;32868%num;32843%num;32818%num;32793%num;32768%num;32743%num;32400%num;32041%num;31682%num;31377%num;31021%num;30795%num;30547%num;30298%num;30289%num;30276%num;28704%num;28347%num;28098%num;21070%num;20870%num;19917%num;18992%num;18066%num;17133%num;16207%num;15276%num].
Lemma full_coverage : all (fun id=>id \in group true) full_keys=true.
Proof. vm_compute; reflexivity. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation decoded := (Store.acc 14936%num s).
Local Notation short := (low 2 decoded != ones 2).
Local Notation machine := (Store.acc 9626%num s=[::true;true]).
Local Notation root := (Store.acc 14638%num s=zeros 64).

Lemma active_length wide id :
 id \in group wide -> is_zero (Store.acc id s)=false ->
 (low 2 decoded == ones 2)=wide.
Proof.
 move=>Member Active.
 have [r [Same [Row Kind]]]:=group_row_all wide id Member.
 rewrite -Same in Active.
 have Compare:is_zero (Store.acc (guard_id r) s)=false.
 { case G:(is_zero (Store.acc (guard_id r) s)); last reflexivity.
   rewrite (IMCExceptionReferenceOriginBreak.IMCExceptionReferenceOriginBreak.guard_clear view r Row G) in Active.
   discriminate Active. }
 have /eqP Mask:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ checked_masks Row.
 exact (Logic.eq_trans (pattern_length decoded r Mask (selected_pattern r view Row Compare)) Kind).
Qed.
Lemma full_off id : short -> id \in group true -> enabled s id=false.
Proof.
 move=>S M. unfold enabled. case A:(is_zero (Store.acc id s)); first reflexivity.
 by rewrite (active_length true id M A) in S.
Qed.
Lemma full_off_key id : short -> id \in full_keys -> enabled s id=false.
Proof.
 move=>S K. apply (full_off id S).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
   full_coverage (to_list _ _ _ K)).
Qed.
Theorem short_sources :
 machine -> root -> short -> sources view=default_event view.
Proof.
 move=>Machine Root S.
 have Fetch:=IMCExceptionReferenceOriginIllegal.IMCExceptionReferenceOriginIllegal.no_fetch_page_fault view Machine.
 have NoFetch:enabled s 34920%num=false by rewrite /enabled Fetch.
 have C:=IMCExceptionReferenceBareMemory.IMCExceptionReferenceBareMemory.compressed view Root.
 unfold sources,initial_event,jump_or_branch,memory_before_system,system_event,
        memory_after_system,return_event,csr_event.
 rewrite NoFetch C.
 rewrite (full_off_key 33018%num S Logic.eq_refl).
 rewrite (full_off_key 32893%num S Logic.eq_refl).
 rewrite (full_off_key 32868%num S Logic.eq_refl).
 rewrite (full_off_key 32843%num S Logic.eq_refl).
 rewrite (full_off_key 32818%num S Logic.eq_refl).
 rewrite (full_off_key 32793%num S Logic.eq_refl).
 rewrite (full_off_key 32768%num S Logic.eq_refl).
 rewrite (full_off_key 32743%num S Logic.eq_refl).
 rewrite (full_off_key 32400%num S Logic.eq_refl).
 rewrite (full_off_key 32041%num S Logic.eq_refl).
 rewrite (full_off_key 31682%num S Logic.eq_refl).
 rewrite (full_off_key 31377%num S Logic.eq_refl).
 rewrite (full_off_key 31021%num S Logic.eq_refl).
 rewrite (full_off_key 30795%num S Logic.eq_refl).
 rewrite (full_off_key 30547%num S Logic.eq_refl).
 rewrite (full_off_key 30298%num S Logic.eq_refl).
 rewrite (full_off_key 30289%num S Logic.eq_refl).
 rewrite (full_off_key 30276%num S Logic.eq_refl).
 rewrite (full_off_key 28704%num S Logic.eq_refl).
 rewrite (full_off_key 28347%num S Logic.eq_refl).
 rewrite (full_off_key 28098%num S Logic.eq_refl).
 rewrite (full_off_key 21070%num S Logic.eq_refl).
 rewrite (full_off_key 20870%num S Logic.eq_refl).
 rewrite (full_off_key 19917%num S Logic.eq_refl).
 rewrite (full_off_key 18992%num S Logic.eq_refl).
 rewrite (full_off_key 18066%num S Logic.eq_refl).
 rewrite (full_off_key 17133%num S Logic.eq_refl).
 rewrite (full_off_key 16207%num S Logic.eq_refl).
 rewrite (full_off_key 15276%num S Logic.eq_refl).
 reflexivity.
Qed.

Theorem short_quiet id :
 machine -> root -> id \in group false -> is_zero (Store.acc id s)=false ->
 is_zero (Store.acc 14810%num s)=true.
Proof.
 move=>M R Member Active.
 have S:short by rewrite (active_length false id Member Active).
 have Hit:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
     short_coverage (to_list _ _ _ Member).
 case Event:(is_zero (Store.acc 14810%num s)); first reflexivity.
 have [V D]:=proj1 (valid_and_origin view) Event.
 rewrite (short_sources M R S) /default_event /enabled in D.
 move/negPf:D=>D.
 have Clear:=proj1 (active_default view V) D id (to_list _ _ _ Hit).
 by rewrite Active in Clear.
Qed.
Theorem memory_quiet id :
 machine -> root -> id \in memory_keys -> is_zero (Store.acc id s)=false ->
 is_zero (Store.acc 14810%num s)=true.
Proof.
 move=>M R Member A. refine (short_quiet id M R _ A).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _
    memory_coverage (to_list _ _ _ Member)).
Qed.
End Actual.
Print Assumptions short_sources.
Print Assumptions short_quiet.
Print Assumptions memory_quiet.
End IMCExceptionReferenceCompressedQuiet.
