From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceIMCSRGuardExclusion ReferenceBitwiseGuardExclusion DUTFrontendPipelineExecution DUTFrontendCaptureAssumeGate DUTFrontendPipelineWitness ParameterizedRFTransitionCone DecoderMaskDisjoint.
Module FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module E:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* 71 actual mask rows denote the 65 required RV64IM instructions, including
   ECALL/EBREAK and all M13; six extra rows are alternate shift decodings.
   No rd/rs1/operand/alignment/result restriction occurs in this input domain. *)
Definition im_word(word:bits):Prop:=exists row,List.In row G.im_rows /\
 andB(low 32 word)(M.mask32 row)=M.literal32 row.
Definition frontend_enabled(store:Store.t):Prop:=
 Store.acc 46226%num store=[::true] /\Store.acc 46225%num store=[::true].
(* This is an explicit phase-one input ISA domain, separate from generated
   assumption100 and from the existing optional C/CSR proof domains. Actual
   valid&&!reset is constrained even while not ready; this is not fire-only. *)
Definition domain choices initial whole:Prop:=forall id store,
 E.reached choices initial whole id store ->frontend_enabled store ->im_word(Store.acc 47213%num store).
Lemma im_word_fit64 word:im_word(C.fit(Fuint 64)word)<->im_word word.
Proof. unfold im_word. rewrite P.fit_uint_low(low_low _ (Logic.eq_refl true:32<=64)). reflexivity. Qed.
Lemma im_word_low32 word:im_word(low 32 word)<->im_word word.
Proof. unfold im_word. rewrite(low_low _ (leqnn 32)). reflexivity. Qed.
Theorem captured_im choices initial whole id store:
 domain choices initial whole ->E.reached choices initial whole id store ->
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id store ->im_word(Store.acc 47213%num store).
Proof.
 move=>Domain Reached Capture. apply(Domain id store Reached).
 exact(DUTFrontendCaptureAssumeGate.DUTFrontendCaptureAssumeGate.actual_capture_gate choices id store Capture).
Qed.
(* Pure IM masks cannot match any software CSR funct3. ECALL/EBREAK stay
   included because their actual full masks have funct3=0, rather than being
   rejected merely for sharing opcode0x73. *)
Theorem software_csr_mask_false word r:
 im_word word ->List.In r G.csr_rows ->
 (M.literal32 r==andB(low 32 word)(M.mask32 r))=false.
Proof.
 move=>[selected[IM Match]]CSR.
 have SelectedMember:=proj1(List.Forall_forall _ _)G.members selected IM.
 have Member:=proj1(List.Forall_forall _ _)G.csr_members r CSR.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ G.disjoint IM.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table CSR.
 have[W1 _]:=proj1(List.Forall_forall _ _)M.padded selected SelectedMember.
 have[W2 _]:=proj1(List.Forall_forall _ _)M.padded r Member.
 case Compare:(M.literal32 r==andB(low 32 word)(M.mask32 r));last reflexivity.
 move/eqP:Compare=>Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(M.mask32 selected)(M.mask32 r)(size_low _ _)W1 W2.
 rewrite Match -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Print Assumptions software_csr_mask_false.
End FrontendIMInstructionDomain.
