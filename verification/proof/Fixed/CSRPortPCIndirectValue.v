From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointImmWidths ForwardNodes.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointImmExtend CSRPortOwnerFlow.
From NutFixed Require Import RFPortJointFormatRef RFPortJointImmValue RFPortJointBits
 CSRPortPCIndirectMatch CSRPortPCIndirectHit.
Module CSRPortPCIndirectValue.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFJointImmediate.
Lemma immediate: hit 75612%num (RFJointImmValue.ext 31 20 19145%num).
Proof. vm_compute;reflexivity. Qed.
Lemma last_gate:hit 75610%num (gate (ref 65038%num) (ref 75612%num) (num 12 (zeros 12))).
Proof. vm_compute;reflexivity. Qed.
Lemma checked:RFJointImmValue.pair_ok 74966%num (75013%num,75012%num,75011%num).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table X.required.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma tail x rows:route 12 x rows ->selected s rows=None ->
 low 12 (Store.acc x s)=low 12 (Store.acc (RFJointFormatRef.sink x rows) s).
Proof.
 elim:rows x=>[|a later IH] x;first by [].
 cbn [route]. move/andP=> [/andP [/eqP -> Check] Rest].
 rewrite (branch_value snap _ _ Check). cbn [RFJointFormatRef.sink selected].
 case:(enabled s (test a));first discriminate.
 exact (IH _ Rest).
Qed.
Theorem actual:enabled s 11610%num=true -> enabled s 65038%num=true ->
 Store.acc 52564%num s=RFJointImmValue.immediate (Store.acc 19145%num s).
Proof.
 move=> Live Active.
 have Sel:=CSRPortPCIndirectMatch.CSRPortPCIndirectMatch.skipped snap Active.
 have Narrow:=tail _ _ narrow_ok Sel.
 change (low 12 (Store.acc 75543%num s)=low 12 (Store.acc 75610%num s)) in Narrow.
 have [A1 [A2 _]]:=RFJointImmValue.lens.
 have [L M]:=andP link1.
 have [Ty V]:=read snap _ _ L Logic.eq_refl.
 have [_ U]:=read snap _ _ M Logic.eq_refl.
 rewrite /gate /ref /num T.value_mux !T.value_ref in U.
 rewrite /ref T.value_ref in V.
 cbn [E.type_of_fexpr] in V,U.
 rewrite (X.widths snap _ _ A1) in V.
 rewrite (X.widths snap _ _ A2) in U.
 change (Store.acc 75542%num s=C.fit (Fuint 12) (if enabled s 11610%num then zext 0 (Store.acc 75543%num s) else zext 0 (zeros 12))) in U.
 have [W [Slice _]]:=RFJointBits.raw snap 75612%num 19145%num 31 20 immediate.
 have [_ Last]:=read snap _ _ last_gate Logic.eq_refl.
 rewrite /gate /ref /num T.value_mux !T.value_ref in Last.
 cbn [E.type_of_fexpr] in Last. rewrite W in Last.
 change (Store.acc 75610%num s=C.fit (Fuint 12) (if enabled s 65038%num then zext 0 (Store.acc 75612%num s) else zext 0 (zeros 12))) in Last.
 have First:Store.acc 75010%num s=extract 31 20 (Store.acc 19145%num s).
 { rewrite V U Live zext0 !T.fit_uint_low (low_low _ (leqnn 12)) Narrow Last Active zext0 T.fit_uint_low (low_low _ (leqnn 12)) Slice.
   rewrite -T.fit_uint_low. exact (T.fit_at_width 12 _ (size_extract 31 20 (Store.acc 19145%num s))). }
 have Second:=RFJointFormatRef.chosen snap 74966%num
   (CSRPortPCIndirectMatch.CSRPortPCIndirectMatch.chosen snap Active Live).
 have Len:size (Store.acc 75010%num s) = 12 by rewrite First size_extract.
 unfold ref in Ty. cbn [E.type_of_fexpr] in Ty. rewrite (X.widths snap _ _ A1) in Ty.
 have /andP [/andP [/andP [C1 C2] C3] C4]:=checked.
 have [_ Calc]:=RFImmediateExtension.value choices phase [::] te s 75010%num 75013%num 75012%num 75011%num 74966%num Ty Len
    (S.nodes snap _ _ (find_member _ C1)) (S.nodes snap _ _ (find_member _ C2))
    (S.nodes snap _ _ (find_member _ C3)) (S.nodes snap _ _ (find_member _ C4)).
 by rewrite Second Calc RFImmediateExtension.low64 /RFImmediateExtension.calculate (CSRPortOwnerFlow.CSRPortOwnerFlow.fitted _ Len) First.
Qed.
End Snapshot.
Print Assumptions actual.
End CSRPortPCIndirectValue.
