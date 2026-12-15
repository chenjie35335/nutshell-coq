From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceMemoryStoreNoWriteBindings MemoryZeroStoreInstruction ReferenceMemoryInstructionView DecoderMaskDisjoint DecoderMaskMismatchProjection MscratchWriteOwnerZero ParameterizedRFTransitionCone BooleanNodeZero.
Module ReferenceMemoryStoreNoWriteGuards.



Definition padded_mask e:=zext(32-NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_width e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_bits e).
Definition padded_literal e:=zext(32-NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_width e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_bits e).
Lemma padded_mask_size e:NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.facts e ->size(padded_mask e)=32.
Proof. move=>F. by rewrite /padded_mask size_zext (@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_size e F)(subnKC(@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_bound e F)). Qed.
Lemma padded_mask_low e:NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.facts e ->low 32(padded_mask e)=padded_mask e.
Proof. move=>F. rewrite -(padded_mask_size e F). exact(low_size _). Qed.
Lemma padded_literal_size e:NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.facts e ->size(padded_literal e)=32.
Proof. move=>F. by rewrite /padded_literal size_zext (@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_size e F)(subnKC(@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_bound e F)). Qed.
Lemma padded_literal_low e:NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.facts e ->low 32(padded_literal e)=padded_literal e.
Proof. move=>F. rewrite -(padded_literal_size e F). exact(low_size _). Qed.
Definition disjoint_check size e:=andB(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal size)(padded_mask e)!=andB(padded_literal e)MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask.
Lemma disjoint_table:all(fun size=>all(disjoint_check size)NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entries)(iota 0 4)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma disjoint size e:size<4 ->List.In e NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entries ->disjoint_check size e=true.
Proof. move=>/ltP Bound M. have Row:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ size disjoint_table ltac:(apply List.in_seq;split;lia). exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ e Row M). Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Definition source_word:=low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Lemma mask_equation e:List.In e NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entries ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_id e)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 14936%num)(@Econst VarOrder.T(Fuint(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_width e))(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_bits e))).
Proof. move=>M. apply NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entry_member e);first exact M. unfold NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entry_nodes. apply List.in_or_app. left. left;reflexivity. Qed.
Lemma compare_equation e:List.In e NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entries ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.compare_id e)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_width e))(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_bits e))(@Eref VarOrder.T(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_id e))).
Proof. move=>M. apply NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entry_member e);first exact M. unfold NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entry_nodes. apply List.in_or_app. left. right. left;reflexivity. Qed.
Lemma band_left_zero sink lhs rhs:
 is_zero(Store.acc lhs(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->is_zero(Store.acc sink(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Zero Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite Value. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_left _ _ _ _ Zero).
Qed.
Theorem entry_zero sz e:sz<4 ->MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern sz(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->List.In e NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entries ->is_zero(Store.acc(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.guard_id e)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Bound Pattern Member.
 have RF:=(proj1(List.Forall_forall _ _) NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.all_facts)e Member.
 have DMaskSize:size(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask)=32 by reflexivity.
 have DLiteralSize:size(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal sz)=32 by rewrite /MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal size_from_nat.
 have Match:andB source_word(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask)=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal sz:=Pattern.
 have Different:=disjoint sz e Bound Member.
 have RMaskSize:size(padded_mask e)=32 by exact(padded_mask_size e RF).
 have DLiteralLow:=low_size(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal sz). rewrite DLiteralSize in DLiteralLow.
 have Projected:=f_equal(low 32) Match. rewrite DLiteralLow in Projected.
 have Selected:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal sz == low 32(andB source_word(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask)).
 { apply/eqP. symmetry. exact Projected. }
 have Disjoint:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 source_word (MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_mask)(padded_mask e)(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_literal sz)(padded_literal e)
 DMaskSize RMaskSize Different Selected.
 have ProductSize:size(andB source_word(padded_mask e))=32.
 { by rewrite size_andB /source_word size_low RMaskSize maxnn. }
 have ProductLow:=low_size(andB source_word(padded_mask e)). rewrite ProductSize in ProductLow.
 rewrite ProductLow in Disjoint.
 have Bad:low 32(padded_literal e) != andB source_word(low 32(padded_mask e)).
 { rewrite(padded_literal_low e RF)(padded_mask_low e RF). exact Disjoint. }
 have SourceType:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view.
 have Known:low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=source_word by reflexivity.
 have FalseCompare:=DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.actual_masked_mismatch_low choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_id e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.compare_id e)14936%num 32 32 (NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_width e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_bits e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_width e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_bits e) source_word
 Logic.eq_refl (@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_bound e RF)(@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.mask_size e RF)(@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_bound e RF)(@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.literal_size e RF) SourceType (mask_equation e Member)(compare_equation e Member) Known Bad.
 destruct(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.partner e)as[other|]eqn:Partner.
 - have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.guard_id e)(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.compare_id e))(@Eref VarOrder.T other))ltac:(apply(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entry_member e);first exact Member;unfold NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.entry_nodes;rewrite Partner;apply List.in_or_app;right;left;reflexivity).
   exact(band_left_zero(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.guard_id e)(NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.compare_id e)other ltac:(rewrite FalseCompare;reflexivity)N).
 - have Shape:=@NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.shape e RF. rewrite Partner in Shape. rewrite Shape FalseCompare. reflexivity.
Qed.
Theorem disabled_zero:is_zero(Store.acc 26816%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 have Left:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39865%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 14) [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true]) (@Eref VarOrder.T (39866%num))) ltac:(apply NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.pending_member;unfold NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.statements;apply List.in_or_app;right;cbn[List.In];tauto).
 have Node:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 26816%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (39865%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(apply NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.pending_member;unfold NutProof.ReferenceMemoryStoreNoWriteBindings.ReferenceMemoryStoreNoWriteBindings.statements;apply List.in_or_app;right;cbn[List.In];tauto).
 have Typ:=proj1 Left. change(TE.vtyp 39865%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in Typ.
 have False:=BooleanNodeZero.BooleanNodeZero.and_false_literal choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)26816%num 39865%num Typ Node.
 by rewrite False.
Qed.
End Actual.
Print Assumptions entry_zero.
Print Assumptions disabled_zero.
End ReferenceMemoryStoreNoWriteGuards.
