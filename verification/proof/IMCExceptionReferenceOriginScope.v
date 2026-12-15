From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require ReferenceFrontendIMCActualSelection ReferenceMemoryInstructionView
 ReferenceRFSharedTypeCertificates FrontendIMCLegalInstructionDomain.
From NutProof Require IMCExceptionReferenceOriginPartition IMCExceptionReferenceOriginRaw
 IMCExceptionReferenceOriginDefault.

Module IMCExceptionReferenceOriginScope.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionReferenceOriginPartition.IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceOriginCatalog.IMCExceptionReferenceOriginCatalogFields.
Import IMCExceptionReferenceOriginCatalog.IMCExceptionReferenceOriginCatalog.
Import IMCExceptionReferenceOriginRaw.IMCExceptionReferenceOriginRaw.
Import IMCExceptionReferenceOriginBreak.IMCExceptionReferenceOriginBreak.
Import IMCExceptionReferenceOriginHints.IMCExceptionReferenceOriginHints.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Local Notation class_id := ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id.
Local Notation selected := ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row.
Local Notation legal := FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word.
Local Notation normal := FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.imc_word.
Local Notation member := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member.
Local Notation listed := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
Local Opaque Store.acc TE.vtyp.
Lemma ordinary_IM : all (fun r => class_id r \in guards)
 ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute; reflexivity. Qed.
Lemma ordinary_C : all (fun f => class_id (selected f) \in guards)
 FrontendIMCFamilyCoverage.FrontendIMCFamilyCoverage.families=true.
Proof. vm_compute; reflexivity. Qed.
Lemma omitted_not_5 row : List.In row omitted -> row<>5.
Proof.
 move=>In E. subst row. unfold omitted in In. cbn[List.In] in In. intuition discriminate.
Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation raw := (Store.acc 9773%num s).
Local Notation missing := (forall id,List.In id guards -> is_zero (Store.acc id s)=true).
Hypothesis Machine:Store.acc 9626%num s=[::true;true].
Hypothesis Valid:is_zero (Store.acc 9772%num s)=false.

Lemma ordinary_handled : normal raw -> missing -> False.
Proof.
 move=>Ord N.
 have Decoded:normal (Store.acc 14936%num s).
 { rewrite (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)
     Valid (machine_unblocked view Machine).
   exact (proj2 (FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.imc_word_low32 _) Ord). }
 have Row:=ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.decoded_selected view Decoded.
 destruct Row as [[r [In Active]]|[f [In Active]]].
 - have Bound:=listed _ _ _ (member _ _ _ _ ordinary_IM In).
   rewrite (N _ Bound) in Active. discriminate Active.
 - have Bound:=listed _ _ _ (member _ _ _ _ ordinary_C In).
   rewrite (N _ Bound) in Active. discriminate Active.
Qed.

Lemma omitted_unhandled : omitted_word raw -> missing.
Proof.
 move=>[Class|[row [In Src]]].
 - apply (break_no_handler view). rewrite (machine_low view Machine Valid). exact (class28 _ Class).
 - have [f H]:=omitted_hint row raw (omitted_not_5 row In) Src.
   apply (hint_no_handler view f). rewrite (machine_low view Machine Valid). exact H.
Qed.

Theorem no_handler_iff : legal raw -> (missing <-> omitted_word raw).
Proof.
 move=>Legal. split; last exact omitted_unhandled.
 move=>N. have [Ord|Omitted]:=legal_cases _ Legal; last exact Omitted.
 exfalso. exact (ordinary_handled Ord N).
Qed.
Theorem default_iff : legal raw -> (default_event view=true <-> omitted_word raw).
Proof.
 move=>Legal. rewrite -(no_handler_iff Legal) -(active_default view Valid).
 unfold default_event,enabled. by case:(is_zero (Store.acc 22229%num s)).
Qed.
Theorem omitted_event : omitted_word raw ->
 Store.acc 14810%num s=[::true] /\ Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>[Class|[row [In Src]]].
 - exact (raw_break_row view Machine Valid Class).
 - exact (raw_hint_row view row Machine Valid (omitted_not_5 row In) Src).
Qed.
End Actual.
Print Assumptions no_handler_iff.
Print Assumptions default_iff.
Print Assumptions omitted_event.
End IMCExceptionReferenceOriginScope.
