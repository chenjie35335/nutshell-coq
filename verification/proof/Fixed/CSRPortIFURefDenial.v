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
Module CSRPortIFURefDenial.
Import FixedCSRPermit.FixedCSRPermit.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Definition error f:=match f with |RW=>(50277%num) |RS=>(50272%num) |RC=>(50266%num) |RWI=>(50260%num) |RSI=>(50255%num) |RCI=>(50249%num) end.
Definition absent f:=match f with |RW=>(65883%num) |RS=>(66592%num) |RC=>(67302%num) |RWI=>(68012%num) |RSI=>(68721%num) |RCI=>(69431%num) end.
Definition pair_nodes f:= [::(@Snode VarOrder.T (error f) (@Eprim_binop VarOrder.T Bor (ref (illegal f)) (ref (absent f))));
 (@Snode VarOrder.T (absent f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (I.port (I.gate f))) zero))].
Definition pair_pos f:=match f with |RW=>[::37093;37092] |RS=>[::36381;36380] |RC=>[::35667;35666] |RWI=>[::34953;34952] |RSI=>[::34241;34240] |RCI=>[::33527;33526] end.
Lemma extra_locations f : select (pair_pos f) = pair_nodes f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma extra_bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (pair_pos f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma extra_member f st : List.In st (pair_nodes f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(extra_locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (pair_pos f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (extra_bounds f) M).
Qed.
Lemma assert_flag x : size x = 1 -> run_binop Bor 1 1 [::true] x = [::true].
Proof. destruct x as [|a [|b t]];try discriminate. by destruct a. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma width v e : N.final_node_equation choices phase [::] te s v e ->
 TE.vtyp v te = Fuint 1 -> size (Store.acc v s) = 1.
Proof. move=> [T [b [_ V]]] W. by rewrite V -T W fit_uint_low size_low. Qed.
Theorem blocked f : @insufficient s=true -> Store.acc (error f) s=[::true].
Proof.
 move=> Denied. have [Mode Size]:=FixedCSRGuards.FixedCSRGuards.mode snap.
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
 have Mn:=slice _ _ _ _ _ _ _ _ E5.
 have Pv:=pair _ _ _ _ _ _ _ _ _ E4 Mode M.
 rewrite Mn (minimum_check _ (extract 9 8 (Store.acc 19671%num s)) Size ltac:(by rewrite size_extract)) in Pv.
 have Av:=pair _ _ _ _ _ _ _ _ _ E2 P R.
 have Dv:=pair _ _ _ _ _ _ _ _ _ E1 A B.
 change (Store.acc (privilege f) s=[::@insufficient s]) in Pv.
 rewrite Denied in Pv.
 rewrite Dv Av Pv (assert_flag _ (width _ _ E6 R)) (assert_flag _ (width _ _ E3 B)).
 reflexivity.
Qed.
End Runtime.
Print Assumptions blocked.
End CSRPortIFURefDenial.
