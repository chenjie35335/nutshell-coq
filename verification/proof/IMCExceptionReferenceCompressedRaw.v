From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CompressedMemoryDecodeSelection FrontendIMCLegalInstructionDomain
 ReferenceMemoryInstructionView ReferenceFrontendIMCActualSelection FrontendIMCFamilyCoverage.
From NutProof Require IMCExceptionReferenceCompressedQuiet IMCExceptionReferenceOriginScope.

Module IMCExceptionReferenceCompressedRaw.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceCompressedQuiet.IMCExceptionReferenceCompressedQuiet.
Import RVCFamilyGuards.RVCFamilyGuards CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Local Notation im_row := CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.row.
Local Notation flag := CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard.
Local Notation family_guard := RVCFamilyGuards.RVCFamilyGuards.guard.
Local Notation family_row := RVCFamilyGuards.RVCFamilyGuards.row.
Local Notation families := FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families.
Local Notation selected_row := ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row.
Local Notation class_id := ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id.
Local Opaque TE.vtyp Store.acc.

Definition decode_family op := match op with
 | CLW=>C_LW | CLD=>C_LD | CSW=>C_SW | CSD=>C_SD
 | CLWSP=>C_LWSP | CLDSP=>C_LDSP | CSWSP=>C_SWSP | CSDSP=>C_SDSP end.
Definition legal_memory op word : Prop :=
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard (im_row op) (low 32 (low 16 word))=true /\
 legal (im_row op) (low 32 (low 16 word))=true.
Lemma row_map op : family_row (decode_family op)=im_row op.
Proof. by destruct op. Qed.
Lemma key_map op : class_id (selected_row (decode_family op))=flag op.
Proof. by destruct op. Qed.
Lemma family_member op : List.In (decode_family op) families.
Proof. destruct op; cbn[decode_family FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families List.In];tauto. Qed.
Lemma key_member op : flag op \in memory_keys.
Proof. destruct op; reflexivity. Qed.
Lemma memory_guard op word : legal_memory op word ->
 family_guard (decode_family op) (low 32 word).
Proof.
 move=>[Class L].
 have In:List.In (im_row op) c_rows.
 { apply (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _).
   destruct op; reflexivity. }
 have Keep:((im_row op==5) || ~~hint (im_row op) (low 32 (low 16 word)))=true by destruct op.
 have Field:=retained_fields _ _ L (proj2 (andP Class)) Keep.
 have C:=class_guard_low16 (im_row op) word In. rewrite Class in C.
 unfold RVCFamilyGuards.RVCFamilyGuards.guard. apply/andP. split.
 - rewrite row_map. exact (proj1 (andP C)).
 - rewrite FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.legality_agrees row_map normal_low.
   exact Field.
Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation raw := (Store.acc 9773%num s).
Local Notation machine := (Store.acc 9626%num s=[::true;true]).
Local Notation root := (Store.acc 14638%num s=zeros 64).
Local Notation valid := (is_zero (Store.acc 9772%num s)=false).

Theorem memory_active op :
 machine -> valid -> legal_memory op raw ->
 is_zero (Store.acc (flag op) s)=false.
Proof.
 move=>M V Raw.
 have G:family_guard (decode_family op) (low 32 (Store.acc 14936%num s)).
 { rewrite (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)
     V (machine_unblocked view M) (low_low _ (leqnn 32)).
   exact (memory_guard _ _ Raw). }
 rewrite -(key_map op).
 exact (ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.family_selected
   view _ (family_member op) G).
Qed.
Theorem memory_clear op :
 machine -> root -> valid -> legal_memory op raw -> is_zero (Store.acc 14810%num s)=true.
Proof.
 move=>M R V Raw.
 exact (memory_quiet view _ M R (key_member op) (memory_active op M V Raw)).
Qed.

(* For a legal compressed checker word, missing handlers are the only
   reference event source under machine mode and bare translation. *)
Theorem compressed_event_iff :
 machine -> root -> valid -> c_word raw ->
 (is_zero (Store.acc 14810%num s)=false <-> omitted_word raw).
Proof.
 move=>M R V Legal.
 have S:low 2 (Store.acc 14936%num s)!=ones 2.
 { rewrite (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)
     V (machine_unblocked view M) (low_low _ (Logic.eq_refl true:2<=32)).
   exact (c_word_low_two _ Legal). }
 have D:=IMCExceptionReferenceOriginScope.IMCExceptionReferenceOriginScope.default_iff
   view M V (or_intror Legal).
 have Src:=short_sources view M R S.
 split.
 - move=>Event. have [_ H]:=proj1 (valid_and_origin view) Event.
   apply (proj1 D). by rewrite -Src.
 - move=>Absent. apply (proj2 (valid_and_origin view)).
   split; first exact V. rewrite Src. exact (proj2 D Absent).
Qed.
End Actual.
Print Assumptions memory_guard.
Print Assumptions memory_active.
Print Assumptions memory_clear.
Print Assumptions compressed_event_iff.
End IMCExceptionReferenceCompressedRaw.
