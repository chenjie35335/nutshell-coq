From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require Import NutCoreModel.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemoryMisalignmentRaises ReferenceMemoryAlignmentExact ReferenceMemoryForwardValidAddress ReferenceMemoryForwardValidRows IMCLegalNoExceptionExecutionDomain.
Module IMCLegalNoExceptionMemoryAlignment.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma selected_32041:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 32041%num store)=false ->
 extract 0 0(Store.acc 38405%num store)=zeros 1.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 32143%num store)=false.
 { case Failure:(is_zero(Store.acc 32143%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_32041 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_32143 view Flag).
Qed.
Lemma selected_31682:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 31682%num store)=false ->
 extract 1 0(Store.acc 38596%num store)=zeros 2.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 31784%num store)=false.
 { case Failure:(is_zero(Store.acc 31784%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_31682 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_31784 view Flag).
Qed.
Lemma selected_31021:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 31021%num store)=false ->
 extract 0 0(Store.acc 38964%num store)=zeros 1.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 31123%num store)=false.
 { case Failure:(is_zero(Store.acc 31123%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_31021 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_31123 view Flag).
Qed.
Lemma selected_28704:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 28704%num store)=false ->
 extract 1 0(Store.acc 39155%num store)=zeros 2.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 28806%num store)=false.
 { case Failure:(is_zero(Store.acc 28806%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_28704 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_28806 view Flag).
Qed.
Lemma selected_28347:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 28347%num store)=false ->
 extract 2 0(Store.acc 39346%num store)=zeros 3.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 28449%num store)=false.
 { case Failure:(is_zero(Store.acc 28449%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_28347 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_28449 view Flag).
Qed.
Lemma selected_30547:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 30547%num store)=false ->
 extract 0 0(Store.acc 36890%num store)=zeros 1.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 30587%num store)=false.
 { case Failure:(is_zero(Store.acc 30587%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_30547 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_30587 view Flag).
Qed.
Lemma selected_30298:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 30298%num store)=false ->
 extract 1 0(Store.acc 37081%num store)=zeros 2.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 30338%num store)=false.
 { case Failure:(is_zero(Store.acc 30338%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_30298 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_30338 view Flag).
Qed.
Lemma selected_28098:
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->is_zero(Store.acc 8902%num store)=true ->
 is_zero(Store.acc 9772%num store)=false ->is_zero(Store.acc 28098%num store)=false ->
 extract 2 0(Store.acc 37272%num store)=zeros 3.
Proof.
 move=>Clear Reset Valid Active.
 have Flag:is_zero(Store.acc 28138%num store)=false.
 { case Failure:(is_zero(Store.acc 28138%num store));last reflexivity.
   have Raised:=ReferenceMemoryMisalignmentRaises.ReferenceMemoryMisalignmentRaises.raises_28098 view Valid Active Failure.
   have Quiet:=Clear Reset Valid. rewrite Raised in Quiet. discriminate Quiet. }
 exact(ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.aligned_from_flag_28138 view Flag).
Qed.
Theorem selected_alignment r:
 List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors ->IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.reference_clear store ->
 is_zero(Store.acc 8902%num store)=true ->is_zero(Store.acc 9772%num store)=false ->
 is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)store)=false ->
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment r)store.
Proof.
 move=>Member Clear Reset Valid Active.
 unfold ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors in Member.
 destruct Member as [Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|[Equal|Empty]]]]]]]]]]]]]]]]]]];try contradiction;subst r;cbn[ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard]in Active;cbn[ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment].
 - exact I.
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;right;right;right;right;left;split;first reflexivity. exact(selected_30547 Clear Reset Valid Active).
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;right;right;right;right;right;left;split;first reflexivity. exact(selected_30298 Clear Reset Valid Active).
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;right;right;right;right;right;right;split;first reflexivity. exact(selected_28098 Clear Reset Valid Active).
 - exact I.
 - exact I.
 - exact I.
 - exact I.
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. left;reflexivity.
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;left;split;first reflexivity. exact(selected_32041 Clear Reset Valid Active).
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;left;split;first reflexivity. exact(selected_31682 Clear Reset Valid Active).
 - exact I.
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;right;left;split;first reflexivity. exact(selected_31021 Clear Reset Valid Active).
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;right;right;left;split;first reflexivity. exact(selected_28704 Clear Reset Valid Active).
 - unfold ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.address_alignment. right;right;right;right;right;left;split;first reflexivity. exact(selected_28347 Clear Reset Valid Active).
 - exact I.
 - exact I.
 - exact I.
 - exact I.
Qed.
End Actual.
End IMCLegalNoExceptionMemoryAlignment.
