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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRPermit FixedCSRImplemented
 FixedCSRPresence FixedCSRRequested.
From NutFixed Require Import FixedCSRAllowed.
Module CSRPortFaultGate.
Import FixedCSRAllowed.FixedCSRAllowed.
Import FixedCSRPermit.FixedCSRPermit.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Definition fault f := match f with | RW=>(50277%num) | RS=>(50272%num) | RC=>(50266%num) | RWI=>(50260%num) | RSI=>(50255%num) | RCI=>(50249%num) end.
Definition not_found f := match f with | RW=>(65883%num) | RS=>(66592%num) | RC=>(67302%num) | RWI=>(68012%num) | RSI=>(68721%num) | RCI=>(69431%num) end.
Definition at_fault f :VarOrder.T := match f with | RW=>(37093%num) | RS=>(36381%num) | RC=>(35667%num) | RWI=>(34953%num) | RSI=>(34241%num) | RCI=>(33527%num) end.
Definition at_missing f :VarOrder.T := match f with | RW=>(37092%num) | RS=>(36380%num) | RC=>(35666%num) | RWI=>(34952%num) | RSI=>(34240%num) | RCI=>(33526%num) end.
Definition positions f:=[::nat_of_bin (at_fault f);nat_of_bin (at_missing f)].
Definition port f:=@Snode VarOrder.T (fault f) (@Eprim_binop VarOrder.T Bor (ref (illegal f)) (ref (not_found f))).
Definition missed f:=@Snode VarOrder.T (not_found f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (I.port (I.gate f))) zero).
Lemma locations f:select (positions f)=[::port f; missed f].
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f:let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma here f st:List.In st [::port f;missed f] -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i H. exact (N.all_list_member _ _ _ _ (bounds f) H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual f : Store.acc (fault f) s=[::invalid s f].
Proof.
 have [Mode Size]:=FixedCSRGuards.FixedCSRGuards.mode snap.
 have [Width _]:=FixedCSRGuards.FixedCSRGuards.address snap.
 have E0:=nodes snap _ _ (member f (@Snode VarOrder.T (legal f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (denied f)) zero)) ltac:(by left)).
 have E1:=nodes snap _ _ (here f (port f) ltac:(by left)).
 have E2:=nodes snap _ _ (member f (@Snode VarOrder.T (illegal f) (@Eprim_binop VarOrder.T Bor (ref (privilege f)) (ref (readonly f)))) ltac:(do 2 right;by left)).
 have E3:=nodes snap _ _ (here f (missed f) ltac:(right;by left)).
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
 have B:TE.vtyp (not_found f) te = Fuint 1 := proj1 E3.
 have D:TE.vtyp (fault f) te = Fuint 1.
 { have Ty:=proj1 E1. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty A B. }
 have G:=I.flag_type (nodes snap) Width (I.gate f).
 have Gv:=FixedCSRPresence.FixedCSRPresence.actual snap (I.gate f).
 have Z:=rhs _ _ _ _ _ _ _ _ _ _ E3 G. rewrite Gv invert_flag in Z.
 have X:=slice _ _ _ _ _ _ _ _ E7.
 have Y:=rhs _ _ _ _ _ _ _ _ _ _ E8 U. rewrite X (hi2 (extract 11 10 (Store.acc 19671%num s)) ltac:(by rewrite size_extract)) in Y.
 have Cmd:=FixedCSRRequested.FixedCSRRequested.actual snap f.
 have Rv:=pair _ _ _ _ _ _ _ _ _ E6 H W. rewrite Y Cmd both in Rv.
 have Mn:=slice _ _ _ _ _ _ _ _ E5.
 have Pv:=pair _ _ _ _ _ _ _ _ _ E4 Mode M.
 rewrite Mn (minimum_check _ (extract 9 8 (Store.acc 19671%num s)) Size ltac:(by rewrite size_extract)) in Pv.
 have Av:=pair _ _ _ _ _ _ _ _ _ E2 P R.
 have Dv:=pair _ _ _ _ _ _ _ _ _ E1 A B.

 by rewrite Dv Av Pv Rv Z !either.
Qed.
Theorem controls f: invalid s f=false -> Store.acc (fault f) s=[::false] /\ Store.acc (I.port (I.writer f)) s=[::true].
Proof.
 move=> Good. split;first by rewrite actual Good.
 rewrite (FixedCSRPresence.FixedCSRPresence.actual snap).
 have N:=proj2 (proj1 (Bool.orb_false_iff _ _) Good).
 rewrite /absent in N. by rewrite (negbFE N).
Qed.
End Runtime.
Print Assumptions controls.
End CSRPortFaultGate.
