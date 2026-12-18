From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
Module FixedCSRSelect.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation table := CheckerSnapshot.CheckerSnapshot.table.
Local Notation lookup := CheckerSnapshot.CheckerSnapshot.lookup.
Local Notation base := CheckerSnapshot.CheckerSnapshot.base.
Definition ref := @Eref VarOrder.T.
Definition lit w n := @Econst VarOrder.T (Fuint w) (from_nat w n).
Definition f3 f := match f with RW=>1|RS=>2|RC=>3|RWI=>5|RSI=>6|RCI=>7 end.
(* Same mask and literal convention as CSRRegisterSourceKindDecode.
   The projection below adapts CSRReadOnlyReferenceDecodeMath to all six forms. *)
Definition literal32 f := from_nat 32 (115+4096*f3 f).
Definition op f := match f with | RW=>(30588%num) | RS=>(28418%num) | RC=>(26247%num) | RWI=>(24051%num) | RSI=>(21887%num) | RCI=>(19553%num) end.
Definition test f := match f with | RW=>(75641%num) | RS=>(75642%num) | RC=>(75643%num) | RWI=>(75644%num) | RSI=>(75645%num) | RCI=>(75646%num) end.
Definition bitsize f := match f with | RW=>13 | RS=>14 | RC=>14 | RWI=>15 | RSI=>15 | RCI=>15 end.
Definition key f := from_nat (bitsize f) (115+4096*f3 f).
Definition gates f :=
 [:: @Snode VarOrder.T (op f) (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Econst VarOrder.T (Fuint (bitsize f)) (key f)) (ref (test f)));
     @Snode VarOrder.T (test f) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit 15 28799));
     @Snode VarOrder.T 19145%num (ref 75728%num);
     @Snode VarOrder.T 75728%num (@Emux VarOrder.T (ref 11610%num) (ref 75729%num) (lit 1 0));
     @Snode VarOrder.T 75729%num (@Emux VarOrder.T (ref 75730%num) (ref 11611%num) (lit 5 19))].
Definition positions f := match f with | RW=>[::26499;26498;26309;26308;26307] | RS=>[::26496;26495;26309;26308;26307] | RC=>[::26493;26492;26309;26308;26307] | RWI=>[::26490;26489;26309;26308;26307] | RSI=>[::26487;26486;26309;26308;26307] | RCI=>[::26484;26483;26309;26308;26307] end.
Lemma locations f : select (positions f) = gates f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma input : lookup 11611%num table=None /\ TE.vtyp 11611%num base=Fuint 32.
Proof. vm_compute. by split. Qed.
Lemma narrow f : bitsize f <= 32.
Proof. by destruct f. Qed.
Lemma padded f : zext (32-bitsize f) (key f)=literal32 f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp positions CheckerSnapshot.CheckerSnapshot.table.
Lemma member f st : List.In st (gates f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i X. exact (N.all_list_member _ _ _ _ (bounds f) X).
Qed.
Definition opcode s := run_binop Band 32 15 (Store.acc 19145%num s) (literal 15 (from_nat 15 28799)).
Definition active s f := literal32 f == opcode s.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual f : Store.acc (op f) s=[::active s f].
Proof.
 have T:TE.vtyp 11611%num te=Fuint 32 by rewrite (CheckerSnapshot.CheckerSnapshot.frame snap _ (proj1 input)) (proj2 input).
 have E0:=nodes snap _ _ (member f (@Snode VarOrder.T (op f) (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Econst VarOrder.T (Fuint (bitsize f)) (key f)) (ref (test f)))) ltac:(by left)).
 have E1:=nodes snap _ _ (member f (@Snode VarOrder.T (test f) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit 15 28799))) ltac:(do 1 right;by left)).
 have E2:=nodes snap _ _ (member f (@Snode VarOrder.T 19145%num (ref 75728%num)) ltac:(do 2 right;by left)).
 have E3:=nodes snap _ _ (member f (@Snode VarOrder.T 75728%num (@Emux VarOrder.T (ref 11610%num) (ref 75729%num) (lit 1 0))) ltac:(do 3 right;by left)).
 have E4:=nodes snap _ _ (member f (@Snode VarOrder.T 75729%num (@Emux VarOrder.T (ref 75730%num) (ref 11611%num) (lit 5 19))) ltac:(do 4 right;by left)).
 have F4:=proj1 E4. cbn [L.type_of_fexpr ref lit] in F4.
 have T4:TE.vtyp 75729%num te=Fuint 32 by rewrite F4 T.
 have F3:=proj1 E3. cbn [L.type_of_fexpr ref lit] in F3.
 have T3:TE.vtyp 75728%num te=Fuint 32 by rewrite F3 T4.
 have T2:TE.vtyp 19145%num te=Fuint 32 by rewrite (proj1 E2);exact T3.
 have F1:=proj1 E1. cbn [L.type_of_fexpr ref lit] in F1.
 have T1:TE.vtyp (test f) te=Fuint 32 by rewrite F1 T2.
 have V1:=rhs _ _ _ _ _ _ _ _ _ _ E1 T2.
 have Size:size (Store.acc (test f) s) = 32.
 { have [word [_ W]]:=proj2 E1. by rewrite W -(proj1 E1) T1 fit_uint_low size_low. }
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (narrow f) (size_from_nat _ _) Size T1 E0.
 change (Store.acc (op f) s=[::zext (32-bitsize f) (key f)==Store.acc (test f) s]) in Eq.
 by rewrite Eq padded V1.
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRSelect.
