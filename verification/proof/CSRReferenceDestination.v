From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceBitwiseDestination ReferenceRFStandardSources ReferenceRFStandardSourceLeaves CSRReferenceSourceGuards CSRRegisterSourceKindDecode ReferenceInstructionNormalization.
Module CSRReferenceDestination.


Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma leaf_34690 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34690%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34690%num 15272%num 11 7 (235,90) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 15272%num 15273%num 11 0 (235,89) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 15273%num 34913%num 14 0 (235,88) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34913%num 14936%num 19 0 (185,108) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34692 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34692%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34692%num 16203%num 11 7 (235,93) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 16203%num 16204%num 11 0 (235,92) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 16204%num 34912%num 14 0 (235,91) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34912%num 14936%num 19 0 (185,112) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34694 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34694%num 17129%num 11 7 (235,96) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 17129%num 17130%num 11 0 (235,95) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 17130%num 34911%num 14 0 (235,94) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34911%num 14936%num 19 0 (185,116) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34696 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34696%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34696%num 18062%num 11 7 (235,99) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18062%num 18063%num 11 0 (235,98) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18063%num 34910%num 14 0 (235,97) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34910%num 14936%num 19 0 (185,120) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34698 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34698%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34698%num 18988%num 11 7 (235,102) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18988%num 18989%num 11 0 (235,101) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18989%num 34909%num 14 0 (235,100) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34909%num 14936%num 19 0 (185,124) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34700 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34700%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34700%num 19914%num 11 7 (235,105) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 19914%num 19915%num 11 0 (235,104) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 19915%num 34908%num 14 0 (235,103) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34908%num 14936%num 19 0 (186,0) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34702 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34702%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34702%num 20852%num 11 7 (235,108) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20852%num 20853%num 11 0 (235,107) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20853%num 34907%num 14 0 (235,106) Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34907%num 14936%num 19 0 (186,4) Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma invalid_patterns op:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 ~CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(zeros 32) /\
 ~CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(from_nat 32 19).
Proof.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In].
 move=>[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op;split;vm_compute;discriminate.
Qed.
Theorem active_instruction {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=false /\
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Class Pattern. have[Zero Nop]:=invalid_patterns op Class.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view. cbn zeta in Decode.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Pattern. exfalso;exact(Zero Pattern).
 - case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
   + rewrite Decode in Pattern. exfalso;exact(Nop Pattern).
   + exact(conj Valid(conj Blocked Decode)).
Qed.
Theorem tree_field {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern.
 have Fit:=ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 change(LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Fit.
 have E0:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34688%num 15269%num 34690%num(Some 34689%num)11 7(237,126)) ltac:(left;reflexivity).
 change(Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34690%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E0.
 rewrite(leaf_34690 view)in E0.
 have E1:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34689%num 15276%num 34692%num(Some 34691%num)11 7(237,125)) ltac:(do 1 right;left;reflexivity).
 change(Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34692%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E1.
 rewrite(leaf_34692 view)in E1.
 have E2:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34691%num 16207%num 34694%num(Some 34693%num)11 7(237,124)) ltac:(do 2 right;left;reflexivity).
 change(Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34694%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E2.
 rewrite(leaf_34694 view)in E2.
 have E3:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34693%num 17133%num 34696%num(Some 34695%num)11 7(237,123)) ltac:(do 3 right;left;reflexivity).
 change(Store.acc 34693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 17133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34696%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E3.
 rewrite(leaf_34696 view)in E3.
 have E4:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34695%num 18066%num 34698%num(Some 34697%num)11 7(237,122)) ltac:(do 4 right;left;reflexivity).
 change(Store.acc 34695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 18066%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34698%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E4.
 rewrite(leaf_34698 view)in E4.
 have E5:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34697%num 18992%num 34700%num(Some 34699%num)11 7(237,121)) ltac:(do 5 right;left;reflexivity).
 change(Store.acc 34697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 18992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34699%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34700%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E5.
 rewrite(leaf_34700 view)in E5.
 have E6:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.row_value view (ReferenceRFStandardSources.ReferenceRFStandardSources.Branch 34699%num 19917%num 34702%num(Some 34701%num)11 7(237,120)) ltac:(do 6 right;left;reflexivity).
 change(Store.acc 34699%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc 19917%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then Store.acc 34701%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)else Store.acc 34702%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in E6.
 rewrite(leaf_34702 view)in E6.
 cbn[CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In]in Class.
 destruct Class as[Same|[Same|[Same|[Same|[Same|[Same|False]]]]]];try contradiction;subst op.
 - have Active:=CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_1 view Pattern.
   have P6:Store.acc 34699%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E6 Active. exact Fit. }
   have P5:Store.acc 34697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E5 P6;case:(is_zero(Store.acc 18992%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P4:Store.acc 34695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E4 P5;case:(is_zero(Store.acc 18066%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P3:Store.acc 34693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E3 P4;case:(is_zero(Store.acc 17133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P2:Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E2 P3;case:(is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P1:Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E1 P2;case:(is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P0:Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E0 P1;case:(is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   exact P0.
 - have Active:=CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_2 view Pattern.
   have P5:Store.acc 34697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E5 Active. exact Fit. }
   have P4:Store.acc 34695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E4 P5;case:(is_zero(Store.acc 18066%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P3:Store.acc 34693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E3 P4;case:(is_zero(Store.acc 17133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P2:Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E2 P3;case:(is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P1:Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E1 P2;case:(is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P0:Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E0 P1;case:(is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   exact P0.
 - have Active:=CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_3 view Pattern.
   have P4:Store.acc 34695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E4 Active. exact Fit. }
   have P3:Store.acc 34693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E3 P4;case:(is_zero(Store.acc 17133%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P2:Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E2 P3;case:(is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P1:Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E1 P2;case:(is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P0:Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E0 P1;case:(is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   exact P0.
 - have Active:=CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_5 view Pattern.
   have P3:Store.acc 34693%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E3 Active. exact Fit. }
   have P2:Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E2 P3;case:(is_zero(Store.acc 16207%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P1:Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E1 P2;case:(is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P0:Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E0 P1;case:(is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   exact P0.
 - have Active:=CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_6 view Pattern.
   have P2:Store.acc 34691%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E2 Active. exact Fit. }
   have P1:Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E1 P2;case:(is_zero(Store.acc 15276%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   have P0:Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E0 P1;case:(is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   exact P0.
 - have Active:=CSRReferenceSourceGuards.CSRReferenceSourceGuards.guard_7 view Pattern.
   have P1:Store.acc 34689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E1 Active. exact Fit. }
   have P0:Store.acc 34688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { rewrite E0 P1;case:(is_zero(Store.acc 15269%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Fit. }
   exact P0.
Qed.
Theorem actual_field {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 15936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Class Pattern. have[Valid[Unblocked Instruction]]:=active_instruction view op Class Pattern.
 have Tree:=tree_field view op Class Pattern.
 have RootType:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view (34688%num)(or_introl Logic.eq_refl).
 have EnableType:=ReferenceBitwiseDestination.ReferenceBitwiseDestination.source_type view (34687%num)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (237,127) Logic.eq_refl)).
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType in Gate.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Valid in Gate.
 change(Store.acc(34687%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(zext 0(Store.acc(34688%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Gate.
 rewrite zext0 Tree in Gate.
 have Fit:forall word,LoCircuit.LoCircuit.fit(Fuint 5)(extract 11 7 word)=extract 11 7 word.
 { intro word. exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 11 7 word). }
 rewrite Fit in Gate.
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (238,0) Logic.eq_refl)).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate Fit Instruction in Output.
 by rewrite Output.
Qed.
Print Assumptions actual_field.
End CSRReferenceDestination.
