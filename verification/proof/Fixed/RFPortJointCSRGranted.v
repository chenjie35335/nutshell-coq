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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRPermit FixedCSRImplemented.
From NutFixed Require Import CSRPortIFURefDenial.
From NutFixed Require FixedCSRPresence.
Module RFJointCSRGranted.
Import FixedCSRPermit.FixedCSRPermit CSRPortIFURefDenial.CSRPortIFURefDenial.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem granted f:is_zero (Store.acc (legal f) s)=false ->
 Store.acc (error f) s=[::false] /\ Store.acc (I.port (I.writer f)) s=[::true].
Proof.
 move=> Denied.
 have J0:=nodes snap _ _ (member f (@Snode VarOrder.T (legal f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (denied f)) zero)) ltac:(by left)).
 have J1:=nodes snap _ _ (member f (@Snode VarOrder.T (denied f) (@Eprim_binop VarOrder.T Bor (ref (illegal f)) (ref (missing f)))) ltac:(right;by left)).
 have J3:=nodes snap _ _ (member f (@Snode VarOrder.T (missing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (I.port (I.gate f))) zero)) ltac:(do 3 right;by left)).
 have E1:=nodes snap _ _ (extra_member f (@Snode VarOrder.T (error f) (@Eprim_binop VarOrder.T Bor (ref (illegal f)) (ref (absent f)))) ltac:(by left)).
 have E2:=nodes snap _ _ (member f (@Snode VarOrder.T (illegal f) (@Eprim_binop VarOrder.T Bor (ref (privilege f)) (ref (readonly f)))) ltac:(do 2 right;by left)).
 have E3:=nodes snap _ _ (extra_member f (@Snode VarOrder.T (absent f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (I.port (I.gate f))) zero)) ltac:(do 1 right;by left)).
 have E4:=nodes snap _ _ (member f (@Snode VarOrder.T (privilege f) (@Eprim_binop VarOrder.T (Bcomp Blt) (ref 19164%num) (ref (minimum f)))) ltac:(do 4 right;by left)).
 have E5:=nodes snap _ _ (member f (@Snode VarOrder.T (minimum f) (@Eprim_unop VarOrder.T (Uextr 9 8) (ref 19671%num))) ltac:(do 5 right;by left)).
 have E6:=nodes snap _ _ (member f (@Snode VarOrder.T (readonly f) (@Eprim_binop VarOrder.T Band (ref (highbit f)) (ref (writing f)))) ltac:(do 6 right;by left)).
 have E7:=nodes snap _ _ (member f (@Snode VarOrder.T (upper f) (@Eprim_unop VarOrder.T (Uextr 11 10) (ref 19671%num))) ltac:(do 7 right;by left)).
 have E8:=nodes snap _ _ (member f (@Snode VarOrder.T (highbit f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (upper f)) three)) ltac:(do 8 right;by left)).
 have E9:=nodes snap _ _ (member f (@Snode VarOrder.T (writing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (check f) zero)) ltac:(do 9 right;by left)).
 have U:TE.vtyp (upper f) te = Fuint 2 := proj1 E7.
 have H:TE.vtyp (highbit f) te = Fuint 1 := proj1 E8.
 have W:TE.vtyp (writing f) te = Fuint 1 := proj1 E9.
 have R:TE.vtyp (readonly f) te = Fuint 1.
 { have Ty:=proj1 E6. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty H W. }
 have M:TE.vtyp (minimum f) te = Fuint 2 := proj1 E5.
 have P:TE.vtyp (privilege f) te = Fuint 1 := proj1 E4.
 have A:TE.vtyp (illegal f) te = Fuint 1.
 { have Ty:=proj1 E2. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty P R. }
 have B:TE.vtyp (absent f) te = Fuint 1 := proj1 E3.
 have D:TE.vtyp (error f) te = Fuint 1.
 { have Ty:=proj1 E1. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty A B. }
 have Miss:TE.vtyp (missing f) te=Fuint 1:=proj1 J3.
 have JD:TE.vtyp (denied f) te=Fuint 1.
 { have Ty:=proj1 J1. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty A Miss. }
 have Same:Store.acc (absent f) s=Store.acc (missing f) s.
 { exact (Logic.eq_trans (proj2 (node_legacy _ _ _ _ _ _ _ E3 Logic.eq_refl))
      (Logic.eq_sym (proj2 (node_legacy _ _ _ _ _ _ _ J3 Logic.eq_refl)))). }
 have Alias:Store.acc (error f) s=Store.acc (denied f) s.
 { rewrite (pair _ _ _ _ _ _ _ _ _ E1 A B) (pair _ _ _ _ _ _ _ _ _ J1 A Miss) Same. reflexivity. }
 have [_ V]:=node_legacy _ _ _ _ _ _ _ J0 Logic.eq_refl.
 unfold zero in V. rewrite value_binary value_ref value_literal in V.
 cbn [L.type_of_fexpr ref] in V. rewrite JD in V. rewrite V in Denied.
 have Len:=width _ _ J1 JD.
 have Z:Store.acc (denied f) s=[::false].
 { move:Len Denied. by case:(Store.acc (denied f) s)=>[|[] [|h t]]. }
 split;first exact (Logic.eq_trans Alias Z).
 have Ty:=I.flag_type (nodes snap) (proj1 (FixedCSRGuards.FixedCSRGuards.address snap)) (I.gate f).
 have [_ V3]:=node_legacy _ _ _ _ _ _ _ J3 Logic.eq_refl.
 unfold zero in V3. rewrite value_binary value_ref value_literal in V3.
 cbn [L.type_of_fexpr ref] in V3. rewrite Ty (FixedCSRPresence.FixedCSRPresence.actual snap (I.gate f)) in V3.
 have Eq:=pair _ _ _ _ _ _ _ _ _ J1 A Miss.
 rewrite (FixedCSRPresence.FixedCSRPresence.actual snap (I.writer f)).
 rewrite Z V3 in Eq. have LenA:=width _ _ E2 A.
 case B0:(Store.acc 19671%num s \in FixedCSRPresence.FixedCSRPresence.keys);first reflexivity.
 rewrite B0 in Eq. move:LenA Eq. by case:(Store.acc (illegal f) s)=>[|[] [|h t]].
Qed.
End Runtime.
Print Assumptions granted.
End RFJointCSRGranted.
