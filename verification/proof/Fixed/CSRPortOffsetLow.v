From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData PCPortTypes RFPortJointImmWidths RFPortJointImmValue.
From NutFixed Require Import CSRPortOffsetTypes RFPortJointFormatRef.
Module CSRPortOffsetLow.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortOffsetTypes.CSRPortOffsetTypes.
Definition loc:=[::26828;26824;26848;26844;26877;26873;26905;26901;27234;27230;27229;27242;27238;27237;27250;27246;27245;27258;27254;27253;27266;27262;27261;27274;27270;27269;27299;27295;27294].
Definition ops:=[::lo_module_0_stmt_26828;lo_module_0_stmt_26824;lo_module_0_stmt_26848;lo_module_0_stmt_26844;lo_module_0_stmt_26877;lo_module_0_stmt_26873;lo_module_0_stmt_26905;lo_module_0_stmt_26901;lo_module_0_stmt_27234;lo_module_0_stmt_27230;lo_module_0_stmt_27229;lo_module_0_stmt_27242;lo_module_0_stmt_27238;lo_module_0_stmt_27237;lo_module_0_stmt_27250;lo_module_0_stmt_27246;lo_module_0_stmt_27245;lo_module_0_stmt_27258;lo_module_0_stmt_27254;lo_module_0_stmt_27253;lo_module_0_stmt_27266;lo_module_0_stmt_27262;lo_module_0_stmt_27261;lo_module_0_stmt_27274;lo_module_0_stmt_27270;lo_module_0_stmt_27269;lo_module_0_stmt_27299;lo_module_0_stmt_27295;lo_module_0_stmt_27294].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Definition even (x:bits):=exists t,x=false::t.
Lemma append (n:nat) a b: even b -> even (C.fit (Fuint n.+1) (b++a)).
Proof. move=> [z ->]. rewrite fit_uint_low /= low_cons. eexists;reflexivity. Qed.
Definition selected s:=exists v,List.In v [::74884%num;74886%num;74888%num;74890%num;74954%num;74956%num;74958%num;74960%num;74962%num;74964%num;74968%num] /\ RFJointFormatRef.arm_at s 64 v.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma n74992:even (Store.acc 74992%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27294 ltac:(do 28 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t74994 snap) in V.
 change (Store.acc 74992%num s=C.fit (Fuint 11) (false::Store.acc 74994%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n74988:even (Store.acc 74988%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27295 ltac:(do 27 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t74993 snap) (t74992 snap) in V.
 change (Store.acc 74988%num s=C.fit (Fuint 21) (Store.acc 74992%num s ++ Store.acc 74993%num s)) in V.
 rewrite V. exact (append 20 _ _ n74992).
Qed.
Lemma n74968:even (Store.acc 74968%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27299 ltac:(do 26 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t74989 snap) (t74988 snap) in V.
 change (Store.acc 74968%num s=C.fit (Fuint 64) (Store.acc 74988%num s ++ Store.acc 74989%num s)) in V.
 rewrite V. exact (append 63 _ _ n74988).
Qed.
Lemma n75018:even (Store.acc 75018%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27269 ltac:(do 25 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75020 snap) in V.
 change (Store.acc 75018%num s=C.fit (Fuint 5) (false::Store.acc 75020%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n75014:even (Store.acc 75014%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27270 ltac:(do 24 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75019 snap) (t75018 snap) in V.
 change (Store.acc 75014%num s=C.fit (Fuint 13) (Store.acc 75018%num s ++ Store.acc 75019%num s)) in V.
 rewrite V. exact (append 12 _ _ n75018).
Qed.
Lemma n74964:even (Store.acc 74964%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27274 ltac:(do 23 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75015 snap) (t75014 snap) in V.
 change (Store.acc 74964%num s=C.fit (Fuint 64) (Store.acc 75014%num s ++ Store.acc 75015%num s)) in V.
 rewrite V. exact (append 63 _ _ n75014).
Qed.
Lemma n75028:even (Store.acc 75028%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27261 ltac:(do 22 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75020 snap) in V.
 change (Store.acc 75028%num s=C.fit (Fuint 5) (false::Store.acc 75020%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n75024:even (Store.acc 75024%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27262 ltac:(do 21 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75029 snap) (t75028 snap) in V.
 change (Store.acc 75024%num s=C.fit (Fuint 13) (Store.acc 75028%num s ++ Store.acc 75029%num s)) in V.
 rewrite V. exact (append 12 _ _ n75028).
Qed.
Lemma n74962:even (Store.acc 74962%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27266 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75025 snap) (t75024 snap) in V.
 change (Store.acc 74962%num s=C.fit (Fuint 64) (Store.acc 75024%num s ++ Store.acc 75025%num s)) in V.
 rewrite V. exact (append 63 _ _ n75024).
Qed.
Lemma n75035:even (Store.acc 75035%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27253 ltac:(do 19 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75020 snap) in V.
 change (Store.acc 75035%num s=C.fit (Fuint 5) (false::Store.acc 75020%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n75031:even (Store.acc 75031%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27254 ltac:(do 18 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75036 snap) (t75035 snap) in V.
 change (Store.acc 75031%num s=C.fit (Fuint 13) (Store.acc 75035%num s ++ Store.acc 75036%num s)) in V.
 rewrite V. exact (append 12 _ _ n75035).
Qed.
Lemma n74960:even (Store.acc 74960%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27258 ltac:(do 17 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75032 snap) (t75031 snap) in V.
 change (Store.acc 74960%num s=C.fit (Fuint 64) (Store.acc 75031%num s ++ Store.acc 75032%num s)) in V.
 rewrite V. exact (append 63 _ _ n75031).
Qed.
Lemma n75042:even (Store.acc 75042%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27245 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75020 snap) in V.
 change (Store.acc 75042%num s=C.fit (Fuint 5) (false::Store.acc 75020%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n75038:even (Store.acc 75038%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27246 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75043 snap) (t75042 snap) in V.
 change (Store.acc 75038%num s=C.fit (Fuint 13) (Store.acc 75042%num s ++ Store.acc 75043%num s)) in V.
 rewrite V. exact (append 12 _ _ n75042).
Qed.
Lemma n74958:even (Store.acc 74958%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27250 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75039 snap) (t75038 snap) in V.
 change (Store.acc 74958%num s=C.fit (Fuint 64) (Store.acc 75038%num s ++ Store.acc 75039%num s)) in V.
 rewrite V. exact (append 63 _ _ n75038).
Qed.
Lemma n75049:even (Store.acc 75049%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27237 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75020 snap) in V.
 change (Store.acc 75049%num s=C.fit (Fuint 5) (false::Store.acc 75020%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n75045:even (Store.acc 75045%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27238 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75050 snap) (t75049 snap) in V.
 change (Store.acc 75045%num s=C.fit (Fuint 13) (Store.acc 75049%num s ++ Store.acc 75050%num s)) in V.
 rewrite V. exact (append 12 _ _ n75049).
Qed.
Lemma n74956:even (Store.acc 74956%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27242 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75046 snap) (t75045 snap) in V.
 change (Store.acc 74956%num s=C.fit (Fuint 64) (Store.acc 75045%num s ++ Store.acc 75046%num s)) in V.
 rewrite V. exact (append 63 _ _ n75045).
Qed.
Lemma n75056:even (Store.acc 75056%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27229 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75020 snap) in V.
 change (Store.acc 75056%num s=C.fit (Fuint 5) (false::Store.acc 75020%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n75052:even (Store.acc 75052%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27230 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75057 snap) (t75056 snap) in V.
 change (Store.acc 75052%num s=C.fit (Fuint 13) (Store.acc 75056%num s ++ Store.acc 75057%num s)) in V.
 rewrite V. exact (append 12 _ _ n75056).
Qed.
Lemma n74954:even (Store.acc 74954%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_27234 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75053 snap) (t75052 snap) in V.
 change (Store.acc 74954%num s=C.fit (Fuint 64) (Store.acc 75052%num s ++ Store.acc 75053%num s)) in V.
 rewrite V. exact (append 63 _ _ n75052).
Qed.
Lemma n75290:even (Store.acc 75290%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26901 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75294 snap) in V.
 change (Store.acc 75290%num s=C.fit (Fuint 12) (false::Store.acc 75294%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n74890:even (Store.acc 74890%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26905 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75291 snap) (t75290 snap) in V.
 change (Store.acc 74890%num s=C.fit (Fuint 64) (Store.acc 75290%num s ++ Store.acc 75291%num s)) in V.
 rewrite V. exact (append 63 _ _ n75290).
Qed.
Lemma n75316:even (Store.acc 75316%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26873 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75320 snap) in V.
 change (Store.acc 75316%num s=C.fit (Fuint 12) (false::Store.acc 75320%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n74888:even (Store.acc 74888%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26877 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75317 snap) (t75316 snap) in V.
 change (Store.acc 74888%num s=C.fit (Fuint 64) (Store.acc 75316%num s ++ Store.acc 75317%num s)) in V.
 rewrite V. exact (append 63 _ _ n75316).
Qed.
Lemma n75343:even (Store.acc 75343%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26844 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75347 snap) in V.
 change (Store.acc 75343%num s=C.fit (Fuint 9) (false::Store.acc 75347%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n74886:even (Store.acc 74886%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26848 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75344 snap) (t75343 snap) in V.
 change (Store.acc 74886%num s=C.fit (Fuint 64) (Store.acc 75343%num s ++ Store.acc 75344%num s)) in V.
 rewrite V. exact (append 63 _ _ n75343).
Qed.
Lemma n75362:even (Store.acc 75362%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26824 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75366 snap) in V.
 change (Store.acc 75362%num s=C.fit (Fuint 9) (false::Store.acc 75366%num s)) in V.
 rewrite V. eexists;reflexivity.
Qed.
Lemma n74884:even (Store.acc 74884%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_26828 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite (t75363 snap) (t75362 snap) in V.
 change (Store.acc 74884%num s=C.fit (Fuint 64) (Store.acc 75362%num s ++ Store.acc 75363%num s)) in V.
 rewrite V. exact (append 63 _ _ n75362).
Qed.
Theorem aligned:selected s -> lsb (Store.acc 52564%num s)=false.
Proof.
 move=> [v [In Arm]]. rewrite (RFJointFormatRef.chosen snap _ Arm).
 have [z ->]:even (Store.acc v s).
 { cbn [List.In] in In.
   destruct In as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]];subst v.
   - exact n74884.
   - exact n74886.
   - exact n74888.
   - exact n74890.
   - exact n74954.
   - exact n74956.
   - exact n74958.
   - exact n74960.
   - exact n74962.
   - exact n74964.
   - exact n74968.
 }
 by rewrite low_cons.
Qed.
End Snap.
Print Assumptions aligned.
End CSRPortOffsetLow.
