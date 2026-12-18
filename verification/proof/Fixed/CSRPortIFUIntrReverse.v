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
From NutFixed Require Import CSRPortDecoderFault CSRPortAccessOrigin CSRPortEventClear ActualEdgeSnapshot.
Module CSRPortIFUIntrReverse.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma empty_bits (word:bits):foldr orb false word=false ->word=zeros (size word).
Proof.
 elim:word=>[|[|] bs IH] //=. move=> E.
 change (false::bs=false::zeros (size bs)). by rewrite - (IH E).
Qed.
Lemma three r b a:is_zero [::r || b || a]=true -> r=false /\ b=false /\ a=false.
Proof. by destruct r,b,a. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma parts p i j k a b : List.In (or_node i j k) (statements p) ->
 TE.vtyp j te = Fuint 1 -> TE.vtyp k te = Fuint 1 ->
 Store.acc j s = [::a] -> Store.acc k s = [::b] ->
 TE.vtyp i te = Fuint 1 /\ Store.acc i s = [::a || b].
Proof.
 move=> M J K A B. unfold or_node,ref in M.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p _ M)) Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn [L.type_of_fexpr] in T,V. rewrite J K in T,V.
 split;first exact T. by rewrite V A B;destruct a,b.
Qed.
Lemma clear_flags p :is_zero (Store.acc (fflag p) s)=true ->
 Store.acc (vec p) s=zeros 12 /\ Store.acc (page p) s=[::false] /\ Store.acc (access p) s=[::false].
Proof.
 move=> Off. have /andP[/andP[X Y] Z]:=paths p.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (vec p) (ref (intr p))) ltac:(by left))) Logic.eq_refl.
 unfold ref in V. rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite (wire snap _ _ X) in V.
 have [U W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (any_bit p) (@Eprim_unop VarOrder.T Uorr (ref (vec p)))) ltac:(right;by left))) Logic.eq_refl.
 change (Store.acc (any_bit p) s = C.fit (Fuint 1) [::foldr orb false (Store.acc (vec p) s)]) in W.

 have [R Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (irq p) (ref (any_bit p))) ltac:(do 2 right;by left))) Logic.eq_refl.
 unfold ref in Q. rewrite value_ref in Q. cbn [L.type_of_fexpr ref] in R,Q. rewrite U in R,Q. rewrite W in Q.
 have R1:TE.vtyp (irq p) te = Fuint 1 := R.
 pose r:=foldr orb false (Store.acc (vec p) s).
 have Q1:Store.acc (irq p) s=[::r] by rewrite Q;unfold r;case:(foldr _ _ _).
 have [L _]:=CSRPortAccessOrigin.CSRPortAccessOrigin.routes p.
 have [a A]:=ActualEdgeSnapshot.fit_bit (Store.acc (CSRPortAccessOrigin.CSRPortAccessOrigin.blocked p) s).
 have [b B]:=ActualEdgeSnapshot.fit_bit (Store.acc (if p then 81680%num else 81640%num) s).
 have EA:Store.acc (access p) s=[::a] by rewrite (path_value snap _ _ _ _ L).
 have EB:Store.acc (page p) s=[::b] by rewrite (path_value snap _ _ _ _ (CSRPortEventClear.CSRPortEventClear.pages p)).
 have [T3 E3]:=parts p (fpre p) (irq p) (page p) r b ltac:(do 5 right;by left) R1 (wire snap _ _ Y) Q1 EB.
 have [_ E4]:=parts p (fflag p) (fpre p) (access p) (r || b) a ltac:(do 6 right;by left) T3 (wire snap _ _ Z) E3 EA.
 rewrite E4 in Off. rewrite EA EB.
 have R0:r=false /\ b=false /\ a=false.
 { exact (three _ _ _ Off). }
 destruct R0 as [OffR [OffB OffA]].
 rewrite OffB OffA. split;last by split.
 have Eq:=empty_bits _ OffR. by rewrite V fit_uint_low size_low in Eq;rewrite V fit_uint_low.
Qed.
End Runtime.
Print Assumptions clear_flags.
End CSRPortIFUIntrReverse.
