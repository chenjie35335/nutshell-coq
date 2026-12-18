From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutProof Require Import DecoderMaskSemantics DecoderMaskLift32 DecoderMaskProjection.
From NutFixed Require Import FixedCSRForeignWidths CSRPortData.
Module CSRPortCompactBreak.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 DecoderMaskSemantics.DecoderMaskSemantics DecoderMaskLift32.DecoderMaskLift32 CSRPortData.CSRPortData.
Definition positions:=[::28416;28417;37153;37154;37155;37156;37157].
Definition ss:=[::lo_module_0_stmt_28416;lo_module_0_stmt_28417;lo_module_0_stmt_37153;lo_module_0_stmt_37154;lo_module_0_stmt_37155;lo_module_0_stmt_37156;lo_module_0_stmt_37157].
Lemma locations : CheckerWiring.select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma masked32 word mask:size word= 32 ->size mask= 16 ->
 andB word(mask++zeros 16)=andB(low 16 word)mask++zeros 16.
Proof.
 move=>Word Mask.
 have Split:word=low 16 word++high 16 word.
 { symmetry. apply cat_low_high. exact(esym Word). }
 have Same:size(low 16 word)=size mask by rewrite size_low Mask.
 rewrite {1}Split(@and_cat_same (low 16 word)(high 16 word)mask(zeros 16)Same).
 have High:andB(high 16 word)(zeros 16)=zeros 16.
 { have Zero:=andB0(high 16 word). rewrite size_high in Zero. exact Zero. }
 by rewrite High.
Qed.
Definition code:=from_nat 12 2 ++ from_nat 4 9.
Lemma masked word:low 16 word=code ->
 low 32 (andB word (ones 16 ++ zeros 16))=code++zeros 16.
Proof.
 move=> H. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have M:low 32 (ones 16 ++ zeros 16)=ones 16 ++ zeros 16 by vm_compute.
 rewrite M (masked32 (low 32 word) (ones 16) (size_low _ _) Logic.eq_refl) (low_low _ (Logic.eq_refl true:16<=32)) H.
 reflexivity.
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma matches:low 16 (Store.acc 19145%num s)=code -> Store.acc 53958%num s=[::true].
Proof.
 move=> H.
 have T:=FixedCSRForeignWidths.FixedCSRForeignWidths.widths snap 19145%num 32 Logic.eq_refl.
 have D:=S.nodes snap _ _ (member lo_module_0_stmt_28416 ltac:(by left)).
 have K:=S.nodes snap _ _ (member lo_module_0_stmt_28417 ltac:(right;by left)).
 have [Ty V]:=band_literal_node _ _ _ _ _ _ _ _ _ (ones 16) (Logic.eq_refl true:16<=32) Logic.eq_refl T D.
 have Size:size (Store.acc 74011%num s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ code (Logic.eq_refl true:16<=32) Logic.eq_refl Size Ty K.
 rewrite V fit_uint_low in Eq.
 change (Store.acc 53958%num s=[::(code++zeros 16)==low 32 (andB (Store.acc 19145%num s) (ones 16++zeros 16))]) in Eq.
 by rewrite (masked _ H) eqxx in Eq.
Qed.
Theorem active_break:active s 11610%num=true -> low 16 (Store.acc 19145%num s)=code ->
 active s 65822%num=true.
Proof.
 move=> Live Word. have Hit:=matches Word.
 have [T0 E0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37153 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T1 E1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37154 ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T2 E2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37155 ltac:(do 4 right;by left))) Logic.eq_refl.
 have [T3 E3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37156 ltac:(do 5 right;by left))) Logic.eq_refl.
 have [T4 E4]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_37157 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux value_literal value_ref in E2. rewrite value_mux !value_ref in E3.
 rewrite value_ref in E4. cbn [L.type_of_fexpr] in T0,T1,T2,T3,E2,E3,E4.
 rewrite T0 in T1. rewrite T1 in T2. rewrite T1 in E2. rewrite T2 T0 in T3. rewrite T2 T0 in E3. rewrite T3 in E4.
 unfold active in Live |- *. by rewrite E4 E3 Live E2 Hit.
Qed.
End Snapshot.
Print Assumptions active_break.
End CSRPortCompactBreak.
