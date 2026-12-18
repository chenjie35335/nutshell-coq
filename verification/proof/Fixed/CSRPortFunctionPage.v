From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortQueueRead CSRPortQueuePush CSRPortOpcode CSRPortDecoderPaths CSRPortDecoderTable
 DUTAdd64Cone.
From NutFixed Require Import CSRPortDecoderFault CSRPortDecoderOverride.
From NutFixed Require Import CSRPortAccessOrigin CSRPortEventClear.
Module CSRPortFunctionPage.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortOpcode.CSRPortOpcode CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable.

Import CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Import CSRPortDecoderOverride.CSRPortDecoderOverride.
Lemma operating p f : pattern f (Store.acc (word p) s) ->
 C.fit (Fuint 7) (decoded Op p s) <> zeros 7 ->
 is_zero (Store.acc (fflag p) s)=true.
Proof.
 move=> H Nonzero. have [K [U F]] := bases snap p f H.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0,E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E0,E1,E2,E3,E4.
 rewrite TU in T1,E1. rewrite TF in T2,E2. rewrite TK in E0.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Unit:Store.acc (unit p) s = from_nat 3 3.
 { rewrite E1 U. by case:(is_zero (Store.acc (uctl p) s)). }
 rewrite Unit in E3. change (Store.acc (alu p) s = [::false]) in E3.

 have Normal:is_zero (Store.acc (fctl p) s) = true.
 { case Flag:(is_zero (Store.acc (fctl p) s)); first reflexivity.
   exfalso. apply Nonzero. by rewrite (function_value snap) E4 E3 E2 Flag. }
 exact Normal.
Qed.
Import CSRPortDecoderFault.CSRPortDecoderFault.
Lemma single_bit (x:bits):size x = 1 -> exists b,x=[::b].
Proof. case:x=>[|b [|c cs]];try discriminate. by exists b. Qed.
Lemma combine p i j k (a b:bool) : List.In (or_node i j k) (statements p) ->
 TE.vtyp j te = Fuint 1 -> TE.vtyp k te = Fuint 1 ->
 Store.acc j s = [::a] -> Store.acc k s = [::b] ->
 TE.vtyp i te = Fuint 1 /\ Store.acc i s = [::a || b].
Proof.
 move=> M J K A B. unfold or_node,CSRPortDecoderFault.CSRPortDecoderFault.ref in M.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p _ M)) Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn [L.type_of_fexpr] in T,V. rewrite J K in T,V.
 split;first exact T. by rewrite V A B;destruct a,b.
Qed.
Theorem page_clear p f : pattern f (Store.acc (word p) s) ->
 C.fit (Fuint 7) (decoded Op p s) <> zeros 7 ->
 ~~is_zero (C.fit (Fuint 1) (Store.acc (page p) s))=false.
Proof.
 move=> Match Nonzero. have Off:=operating p f Match Nonzero.
 have /andP[/andP[X Y] Z]:=paths p.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (vec p) (ref (intr p))) ltac:(by left))) Logic.eq_refl.
 unfold ref in V. rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite (wire snap _ _ X) in V.
 have [U W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (any_bit p) (@Eprim_unop VarOrder.T Uorr (ref (vec p)))) ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc (any_bit p) s = C.fit (Fuint 1) [::foldr orb false (Store.acc (vec p) s)]) in W.
 rewrite V in W.
 have [R Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (irq p) (ref (any_bit p))) ltac:(do 2 right;by left))) Logic.eq_refl.
 unfold ref in Q. rewrite value_ref in Q. cbn [L.type_of_fexpr ref] in R,Q. rewrite U in R,Q. rewrite W in Q.
 have R1:TE.vtyp (irq p) te = Fuint 1 := R.
 have [i I]:=single_bit (Store.acc (irq p) s) ltac:(by rewrite Q).
 have [P0 _]:=CSRPortAccessOrigin.CSRPortAccessOrigin.routes p.
 have [a A]:=single_bit (Store.acc (access p) s) ltac:(by rewrite (path_value snap _ _ _ _ P0) fit_uint_low size_low).
 have [b B]:=single_bit (Store.acc (page p) s) ltac:(by rewrite (path_value snap _ _ _ _ (CSRPortEventClear.CSRPortEventClear.pages p)) fit_uint_low size_low).
 have [T3 E3]:=combine p (fpre p) (irq p) (page p) i b ltac:(do 5 right;by left) R1 (wire snap _ _ Y) I B.
 have [_ E4]:=combine p (fflag p) (fpre p) (access p) (i || b) a ltac:(do 6 right;by left) T3 (wire snap _ _ Z) E3 A.
 rewrite E4 in Off. rewrite B. by destruct i,b,a.
Qed.
End Runtime.
Print Assumptions page_clear.
End CSRPortFunctionPage.
