From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require FrontendIMCLegalInstructionDomain FrontendIMCInstructionDomain
 ReferenceRFSharedTypeCertificates ReferenceRFStandardSourceLeaves RVCInstructionPatterns.
From NutProof Require IMCExceptionReferenceOriginCatalog.

Module IMCExceptionReferenceOriginPartition.
Import IMCExceptionReferenceOriginCatalog.IMCExceptionReferenceOriginCatalogFields.
Import FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.
Local Notation class_guard := RVCInstructionPatterns.RVCInstructionPatterns.class_guard.
Local Notation exclusion := RVCInstructionPatterns.RVCInstructionPatterns.exclusion.
Local Notation normal := FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.imc_word.
Local Notation normal_legal := FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.legal.
Local Notation normal_rows := FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.c_rows.
Local Notation extract_low := ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low.
Local Notation listed := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.

(* Row 5, including its nonzero-immediate C.NOP hints, retains a handler. *)
Definition omitted_word word : Prop :=
 class_guard 28 (encoded word)=true \/
 exists row,List.In row omitted /\ source row word.
Lemma retained_rows : all (fun row => (row==28) || (row \in normal_rows)) c_rows=true.
Proof. vm_compute; reflexivity. Qed.
Lemma retained_fields row insn :
 legal row insn=true -> exclusion row insn=true ->
 ((row==5) || ~~hint row insn)=true -> normal_legal row insn=true.
Proof.
 move=>L E H.
 destruct row as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|row]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; try exact L.
 - change ((extract 11 7 insn != zeros 5) && nzimm insn=true).
   change (~~ ~~nzimm insn=true) in H. rewrite negbK in H. apply/andP. exact (conj E H).
 - change (~~ ~~rd_nonzero insn=true) in H. rewrite negbK in H. exact H.
 - change (~~ ~~rd_nonzero insn=true) in H. rewrite negbK in H.
   apply/andP. split; last exact L. apply/andP. exact (conj H E).
 - change (~~ ~~nzimm insn=true) in H. rewrite negbK in H. exact H.
 - change (~~ ~~nzimm insn=true) in H. rewrite negbK in H. exact H.
 - change (~~((~~rd_nonzero insn)||(~~nzimm insn))=true) in H.
   rewrite negb_or !negbK in H. exact H.
 - change (~~ ~~rd_nonzero insn=true) in H. rewrite negbK in H.
   apply/andP. exact (conj H E).
 - change (~~ ~~rd_nonzero insn=true) in H. rewrite negbK in H.
   apply/andP. exact (conj H E).
Qed.
Lemma normal_low row word : normal_legal row (low 32 word)=normal_legal row (encoded word).
Proof.
 unfold encoded.
 destruct row as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|row]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; try reflexivity;
 cbv beta iota zeta delta[FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.legal
        FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.rd_nonzero
        FrontendIMCInstructionDomain.FrontendIMCInstructionDomain.nzimm];
 rewrite ?(extract_low 11 7 32 word Logic.eq_refl) ?(extract_low 12 5 32 word Logic.eq_refl)
         ?(extract_low 6 2 32 word Logic.eq_refl) ?(extract_low 12 12 32 word Logic.eq_refl)
         ?(extract_low 11 7 32 (low 16 word) Logic.eq_refl) ?(extract_low 12 5 32 (low 16 word) Logic.eq_refl)
         ?(extract_low 6 2 32 (low 16 word) Logic.eq_refl) ?(extract_low 12 12 32 (low 16 word) Logic.eq_refl)
         ?(extract_low 11 7 16 _ Logic.eq_refl) ?(extract_low 12 5 16 _ Logic.eq_refl)
         ?(extract_low 6 2 16 _ Logic.eq_refl) ?(extract_low 12 12 16 _ Logic.eq_refl);
 reflexivity.
Qed.
Theorem legal_cases word : imc_word word -> normal word \/ omitted_word word.
Proof.
 move=>[IM|[row [Member [Class L]]]]; first by left; left.
 have Part:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ retained_rows Member.
 move/orP:Part=>[/eqP Eq|Inside].
 - subst row. by right; left.
 - case Keep:((row==5) || ~~hint row (encoded word)).
   + left. right. exists row. split; first exact (listed _ _ _ Inside).
     split; first by rewrite (class_guard_low16 row word Member).
     rewrite normal_low. exact (retained_fields row _ L (proj2 (andP Class)) Keep).
   + right. right. exists row.
     have N:row<>5 by move=>Eq; subst row; discriminate Keep.
     have H:hint row (encoded word)=true.
     { by case:(row==5) in Keep; case:(hint row (encoded word)) in Keep|-*. }
     have S:source row word:=conj Class (conj L H).
     exact (conj (rows _ _ N S) S).
Qed.
Print Assumptions legal_cases.
End IMCExceptionReferenceOriginPartition.
