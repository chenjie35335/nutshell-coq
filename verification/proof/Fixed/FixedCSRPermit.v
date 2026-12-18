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
From NutFixed Require Import FixedCSRImplemented.
Module FixedCSRPermit.
Module I := FixedCSRImplemented.FixedCSRImplemented.
Definition legal f := match f with | RW=>(30666%num) | RS=>(28500%num) | RC=>(26329%num) | RWI=>(24129%num) | RSI=>(21965%num) | RCI=>(19631%num) end.
Definition denied f := match f with | RW=>(66235%num) | RS=>(66944%num) | RC=>(67654%num) | RWI=>(68364%num) | RSI=>(69073%num) | RCI=>(69783%num) end.
Definition illegal f := match f with | RW=>(65884%num) | RS=>(66593%num) | RC=>(67303%num) | RWI=>(68013%num) | RSI=>(68722%num) | RCI=>(69432%num) end.
Definition missing f := match f with | RW=>(66236%num) | RS=>(66945%num) | RC=>(67655%num) | RWI=>(68365%num) | RSI=>(69074%num) | RCI=>(69784%num) end.
Definition privilege f := match f with | RW=>(66587%num) | RS=>(67296%num) | RC=>(68006%num) | RWI=>(68716%num) | RSI=>(69425%num) | RCI=>(70135%num) end.
Definition minimum f := match f with | RW=>(66591%num) | RS=>(67301%num) | RC=>(68011%num) | RWI=>(68720%num) | RSI=>(69430%num) | RCI=>(70140%num) end.
Definition readonly f := match f with | RW=>(66586%num) | RS=>(67295%num) | RC=>(68005%num) | RWI=>(68715%num) | RSI=>(69424%num) | RCI=>(70134%num) end.
Definition upper f := match f with | RW=>(66590%num) | RS=>(67300%num) | RC=>(68010%num) | RWI=>(68719%num) | RSI=>(69429%num) | RCI=>(70139%num) end.
Definition highbit f := match f with | RW=>(66589%num) | RS=>(67298%num) | RC=>(68008%num) | RWI=>(68718%num) | RSI=>(69427%num) | RCI=>(70137%num) end.
Definition writing f := match f with | RW=>(66588%num) | RS=>(67297%num) | RC=>(68007%num) | RWI=>(68717%num) | RSI=>(69426%num) | RCI=>(70136%num) end.
Definition nonzero f := match f with | RW=>(28538%num) | RS=>(28538%num) | RC=>(26368%num) | RWI=>(28538%num) | RSI=>(22003%num) | RCI=>(19670%num) end.
Definition zero_source f := match f with | RW=>(0%num) | RS=>(67299%num) | RC=>(68009%num) | RWI=>(0%num) | RSI=>(69428%num) | RCI=>(70138%num) end.
Definition ref i := @Eref VarOrder.T i.
Definition zero := @Econst VarOrder.T (Fuint 1) [::false].
Definition three := @Econst VarOrder.T (Fuint 2) [::true;true].
Definition check f := match f with RW|RWI=>zero | _=>ref (zero_source f) end.
Definition statements f :=
 [::@Snode VarOrder.T (legal f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (denied f)) zero);
 @Snode VarOrder.T (denied f) (@Eprim_binop VarOrder.T Bor (ref (illegal f)) (ref (missing f)));
 @Snode VarOrder.T (illegal f) (@Eprim_binop VarOrder.T Bor (ref (privilege f)) (ref (readonly f)));
 @Snode VarOrder.T (missing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (I.port (I.gate f))) zero);
 @Snode VarOrder.T (privilege f) (@Eprim_binop VarOrder.T (Bcomp Blt) (ref 19164%num) (ref (minimum f)));
 @Snode VarOrder.T (minimum f) (@Eprim_unop VarOrder.T (Uextr 9 8) (ref 19671%num));
 @Snode VarOrder.T (readonly f) (@Eprim_binop VarOrder.T Band (ref (highbit f)) (ref (writing f)));
 @Snode VarOrder.T (upper f) (@Eprim_unop VarOrder.T (Uextr 11 10) (ref 19671%num));
 @Snode VarOrder.T (highbit f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (upper f)) three);
 @Snode VarOrder.T (writing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (check f) zero);
 @Snode VarOrder.T (nonzero f) (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref 26367%num) zero)].
Definition positions f := match f with | RW=>[::36741;36740;36388;36739;36383;36382;36387;36384;36385;36386;36029] | RS=>[::36028;36027;35675;36026;35669;35668;35674;35670;35671;35673;36029] | RC=>[::35314;35313;34961;35312;34955;34954;34960;34956;34957;34959;35315] | RWI=>[::34601;34600;34248;34599;34243;34242;34247;34244;34245;34246;36029] | RSI=>[::33888;33887;33535;33886;33529;33528;33534;33530;33531;33533;33889] | RCI=>[::33174;33173;32821;33172;32815;32814;32820;32816;32817;32819;33175] end.
Lemma locations f : select (positions f) = statements f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma member f st : List.In st (statements f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds f) M).
Qed.
Lemma zero_gate x : size x = 1 -> run_binop Band 1 1 [::false] x = [::false].
Proof. destruct x as [|a [|b t]];try discriminate. by destruct a. Qed.
Lemma unequal x : size x = 5 -> run_binop (Bcomp Bneq) 5 1 x [::false] = [::x != zeros 5].
Proof.
 destruct x as [|a [|b [|c [|d [|e [|u t]]]]]];try discriminate.
 by destruct a,b,c,d,e.
Qed.
Lemma minimum_check x y : size x = 2 -> size y = 2 ->
 run_binop (Bcomp Blt) 2 2 x y = [::ltB x y].
Proof.
 move=> X Y. change (C.fit (Fuint 1)
 [::ltB (zext (maxn (size x) (size y)-size x) x) (zext (maxn (size x) (size y)-size y) y)] = [::ltB x y]).
 rewrite X Y maxnn subnn !zext0. by case:(ltB _ _).
Qed.
Lemma upper_zero n : List.In n I.plain -> extract 11 10 (from_nat 12 n) = zeros 2.
Proof.
 move=> Member. repeat (destruct Member as [<-|Member];first by vm_compute).
 destruct Member.
Qed.
Section Runtime.
Context {choices phase te} {s:Store.t} (nodes:forall v e,List.In (@Snode VarOrder.T v e) lo_module_0_stmts ->
 N.final_node_equation choices phase [::] te s v e).
Context (Width:TE.vtyp 19671%num te = Fuint 12).
Context (Mode:TE.vtyp 19164%num te = Fuint 2).
Definition insufficient := ltB (Store.acc 19164%num s) (extract 9 8 (Store.acc 19671%num s)).
Lemma writable f n : List.In n I.plain -> Store.acc 19671%num s = from_nat 12 n ->
 size (Store.acc 19164%num s) = 2 ->
 Store.acc (legal f) s = [::~~insufficient].
Proof.
 move=> Plain Addr Size.
 have E0:=nodes _ _ (member f (@Snode VarOrder.T (legal f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (denied f)) zero)) ltac:(by left)).
 have E1:=nodes _ _ (member f (@Snode VarOrder.T (denied f) (@Eprim_binop VarOrder.T Bor (ref (illegal f)) (ref (missing f)))) ltac:(do 1 right;by left)).
 have E2:=nodes _ _ (member f (@Snode VarOrder.T (illegal f) (@Eprim_binop VarOrder.T Bor (ref (privilege f)) (ref (readonly f)))) ltac:(do 2 right;by left)).
 have E3:=nodes _ _ (member f (@Snode VarOrder.T (missing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (I.port (I.gate f))) zero)) ltac:(do 3 right;by left)).
 have E4:=nodes _ _ (member f (@Snode VarOrder.T (privilege f) (@Eprim_binop VarOrder.T (Bcomp Blt) (ref 19164%num) (ref (minimum f)))) ltac:(do 4 right;by left)).
 have E5:=nodes _ _ (member f (@Snode VarOrder.T (minimum f) (@Eprim_unop VarOrder.T (Uextr 9 8) (ref 19671%num))) ltac:(do 5 right;by left)).
 have E6:=nodes _ _ (member f (@Snode VarOrder.T (readonly f) (@Eprim_binop VarOrder.T Band (ref (highbit f)) (ref (writing f)))) ltac:(do 6 right;by left)).
 have E7:=nodes _ _ (member f (@Snode VarOrder.T (upper f) (@Eprim_unop VarOrder.T (Uextr 11 10) (ref 19671%num))) ltac:(do 7 right;by left)).
 have E8:=nodes _ _ (member f (@Snode VarOrder.T (highbit f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (upper f)) three)) ltac:(do 8 right;by left)).
 have E9:=nodes _ _ (member f (@Snode VarOrder.T (writing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (check f) zero)) ltac:(do 9 right;by left)).
 have U:TE.vtyp (upper f) te = Fuint 2 := proj1 E7.
 have H:TE.vtyp (highbit f) te = Fuint 1 := proj1 E8.
 have W:TE.vtyp (writing f) te = Fuint 1 := proj1 E9.
 have R:TE.vtyp (readonly f) te = Fuint 1.
 { have Ty:=proj1 E6. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty H W. }
 have M:TE.vtyp (minimum f) te = Fuint 2 := proj1 E5.
 have P:TE.vtyp (privilege f) te = Fuint 1 := proj1 E4.
 have A:TE.vtyp (illegal f) te = Fuint 1.
 { have Ty:=proj1 E2. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty P R. }
 have B:TE.vtyp (missing f) te = Fuint 1 := proj1 E3.
 have D:TE.vtyp (denied f) te = Fuint 1.
 { have Ty:=proj1 E1. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty A B. }
 have G:=I.flag_type nodes Width (I.gate f).
 have Gv:=I.present nodes Width (I.gate f) n Plain Addr.
 have Z:=rhs _ _ _ _ _ _ _ _ _ _ E3 G. rewrite Gv in Z.
 have X:=slice _ _ _ _ _ _ _ _ E7.
 have Y:=rhs _ _ _ _ _ _ _ _ _ _ E8 U. rewrite X Addr (upper_zero n Plain) in Y.
 change (Store.acc (highbit f) s = [::false]) in Y.
 have Len:size (Store.acc (writing f) s) = 1.
 { have [word [_ V]]:=proj2 E9. rewrite V. change (size (C.fit (Fuint 1) word) = 1). by rewrite fit_uint_low size_low. }
 have Rv:=pair _ _ _ _ _ _ _ _ _ E6 H W. rewrite Y (zero_gate _ Len) in Rv.
 have Mn:=slice _ _ _ _ _ _ _ _ E5.
 have Pv:=pair _ _ _ _ _ _ _ _ _ E4 Mode M.
 rewrite Mn (minimum_check _ (extract 9 8 (Store.acc 19671%num s)) Size ltac:(by rewrite size_extract)) in Pv.
 have Av:=pair _ _ _ _ _ _ _ _ _ E2 P R.
 have Dv:=pair _ _ _ _ _ _ _ _ _ E1 A B.
 have Lg:=rhs _ _ _ _ _ _ _ _ _ _ E0 D.
 rewrite Lg Dv Av Pv Rv Z /insufficient. by case:(ltB _ _).
Qed.
Lemma suppress f : TE.vtyp 26367%num te = Fuint 5 -> size (Store.acc 26367%num s) = 5 ->
 Store.acc (nonzero f) s = [::Store.acc 26367%num s != zeros 5].
Proof.
 move=> T Len.
 have E:=nodes _ _ (member f (@Snode VarOrder.T (nonzero f) (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref 26367%num) zero)) ltac:(do 10 right;by left)).
 rewrite (rhs _ _ _ _ _ _ _ _ _ _ E T). exact (unequal _ Len).
Qed.
End Runtime.
Print Assumptions writable.
Print Assumptions suppress.
End FixedCSRPermit.
