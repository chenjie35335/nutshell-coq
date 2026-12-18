From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortOpcode CSRPortOwnerFlow CSRPortUImm.
Module CSRPortReferencePermit.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode.
Definition legal f := match f with | RW=>(30666%num) | RS=>(28500%num) | RC=>(26329%num) | RWI=>(24129%num) | RSI=>(21965%num) | RCI=>(19631%num) end.
Definition denied f := match f with | RW=>(66235%num) | RS=>(66942%num) | RC=>(67650%num) | RWI=>(68358%num) | RSI=>(69065%num) | RCI=>(69773%num) end.
Definition readonly f := match f with | RW=>(66588%num) | RS=>(67295%num) | RC=>(68003%num) | RWI=>(68711%num) | RSI=>(69418%num) | RCI=>(70126%num) end.
Definition writing f := match f with | RW=>(66587%num) | RS=>(67294%num) | RC=>(68002%num) | RWI=>(68710%num) | RSI=>(69417%num) | RCI=>(70125%num) end.
Definition upper f := match f with | RW=>(66589%num) | RS=>(67297%num) | RC=>(68005%num) | RWI=>(68712%num) | RSI=>(69420%num) | RCI=>(70128%num) end.
Definition zero_source f := match f with | RW=>(0%num) | RS=>(67296%num) | RC=>(68004%num) | RWI=>(0%num) | RSI=>(69419%num) | RCI=>(70127%num) end.
Definition nonzero f := match f with | RW=>(28538%num) | RS=>(28538%num) | RC=>(26368%num) | RWI=>(28538%num) | RSI=>(22003%num) | RCI=>(19670%num) end.
Definition ref i := @Eref VarOrder.T i.
Definition zero := @Econst VarOrder.T (Fuint 1) [::false].
Definition three := @Econst VarOrder.T (Fuint 2) [::true;true].
Definition check f := match f with RW|RWI=>zero | _=>ref (zero_source f) end.
Definition statements f :=
 [::@Snode VarOrder.T (legal f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (denied f)) zero);
 @Snode VarOrder.T (denied f) (@Eprim_binop VarOrder.T Band (ref (readonly f)) (ref (writing f)));
 @Snode VarOrder.T (readonly f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (upper f)) three);
 @Snode VarOrder.T (writing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (check f) zero);
 @Snode VarOrder.T (upper f) (@Eprim_unop VarOrder.T (Uextr 11 10) (ref 19671%num));
 @Snode VarOrder.T (nonzero f) (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref 26367%num) zero)].
Definition positions f := match f with | RW=>[::36370;36369;36367;36368;36366;35660] | RS=>[::35659;35658;35655;35657;35654;35660] | RC=>[::34947;34946;34943;34945;34942;34948] | RWI=>[::34236;34235;34233;34234;34232;35660] | RSI=>[::33525;33524;33521;33523;33520;33526] | RCI=>[::32813;32812;32809;32811;32808;32814] end.
Lemma locations f : CheckerWiring.select (positions f) = statements f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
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
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma writable f : extract 11 10 (Store.acc 19671%num s) = zeros 2 ->
 Store.acc (legal f) s = [::true].
Proof.
 move=> Addr.
 have E0 := S.nodes snap _ _ (member f (@Snode VarOrder.T (legal f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (denied f)) zero)) ltac:(by left)).
 have E1 := S.nodes snap _ _ (member f (@Snode VarOrder.T (denied f) (@Eprim_binop VarOrder.T Band (ref (readonly f)) (ref (writing f)))) ltac:(do 1 right;by left)).
 have E2 := S.nodes snap _ _ (member f (@Snode VarOrder.T (readonly f) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (upper f)) three)) ltac:(do 2 right;by left)).
 have E3 := S.nodes snap _ _ (member f (@Snode VarOrder.T (writing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (check f) zero)) ltac:(do 3 right;by left)).
 have E4 := S.nodes snap _ _ (member f (@Snode VarOrder.T (upper f) (@Eprim_unop VarOrder.T (Uextr 11 10) (ref 19671%num))) ltac:(do 4 right;by left)).
 have X:=CSRPortOwnerFlow.CSRPortOwnerFlow.slice _ _ _ _ _ _ _ _ E4.
 have U : TE.vtyp (upper f) te = Fuint 2 := proj1 E4.
 have R:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ E2 U.
 rewrite X Addr in R.
 have T: TE.vtyp (readonly f) te = Fuint 1 := proj1 E2.
 have W: TE.vtyp (writing f) te = Fuint 1 := proj1 E3.
 have [word [_ V]]:=proj2 E3.
 have Len:size (Store.acc (writing f) s) = 1.
 { rewrite V. change (size (C.fit (Fuint 1) word) = 1). by rewrite fit_uint_low size_low. }
 have G:=gate _ _ _ _ _ _ _ E1 T W.
 change (Store.acc (readonly f) s = [::false]) in R.
 rewrite R (zero_gate _ Len) in G.
 have D:TE.vtyp (denied f) te = Fuint 1.
 { have Ty:=proj1 E1. cbn [L.type_of_fexpr ref] in Ty. by rewrite Ty T W. }
 have Lg:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ E0 D. by rewrite Lg G.
Qed.
Lemma suppress f : size (Store.acc 26367%num s) = 5 ->
 Store.acc (nonzero f) s = [::Store.acc 26367%num s != zeros 5].
Proof.
 move=> Len.
 have E5 := S.nodes snap _ _ (member f (@Snode VarOrder.T (nonzero f) (@Eprim_binop VarOrder.T (Bcomp Bneq) (ref 26367%num) zero)) ltac:(do 5 right;by left)).
 have Node:=S.nodes snap _ _ (CSRPortUImm.CSRPortUImm.member lo_module_0_stmt_28720 ltac:(by left)).
 have T:TE.vtyp 26367%num te = Fuint 5.
 { have Eq:=proj1 Node. change (TE.vtyp 26367%num te = TE.vtyp 73763%num te) in Eq.
   rewrite Eq. exact (CSRPortUImm.CSRPortUImmTypes.widths snap 73763%num 5 Logic.eq_refl). }
 have E:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ E5 T.
 rewrite E. exact (unequal _ Len).
Qed.
End Runtime.
Print Assumptions writable.
Print Assumptions suppress.
End CSRPortReferencePermit.
