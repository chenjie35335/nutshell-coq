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
From NutFixed Require Import CSRPortDecoderFault CSRPortEventClear CSRPortEventPacket
 CSRPortEventQueueRead RFPortJointKindTable RFPortJointWBPins.
Module RFJointPageSuppress.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket
 CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma squeezed a b :
 is_zero (C.fit (Fuint 1) (LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1) a b))=true ->
 is_zero (C.fit (Fuint 1) a)=true /\ is_zero (C.fit (Fuint 1) b)=true.
Proof.
 change (is_zero (C.fit (Fuint 1) (orB (zext 0 a) (zext 0 b)))=true ->
 is_zero (C.fit (Fuint 1) a)=true /\ is_zero (C.fit (Fuint 1) b)=true).
 rewrite !zext0 !fit_uint_low.
 case:a=>[|[] a];case:b=>[|[] b];rewrite /orB /lift0 ?liftE ?low_cons ?low0 ?low_nil;
   move=> H;try discriminate H;by split.
Qed.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma cut p i j k : List.In (or_node i j k) (statements p) ->
 TE.vtyp j te = Fuint 1 -> TE.vtyp k te = Fuint 1 ->
 TE.vtyp i te = Fuint 1 /\
 (is_zero (C.fit (Fuint 1) (Store.acc i s))=true ->
  is_zero (C.fit (Fuint 1) (Store.acc j s))=true /\
  is_zero (C.fit (Fuint 1) (Store.acc k s))=true).
Proof.
 move=> M J K. unfold or_node,ref in M.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p _ M)) Logic.eq_refl.
 rewrite value_binary !value_ref in V. cbn [L.type_of_fexpr] in T,V. rewrite J K in T,V.
 split;first exact T.
 change (Store.acc i s=C.fit (Fuint 1) (LoFirrtl.ebinop_op Bor (Fuint 1) (Fuint 1) (Store.acc j s) (Store.acc k s))) in V.
 rewrite V fit_idempotent. exact (squeezed _ _).
Qed.
Lemma off b:is_zero b=true -> is_zero (C.fit (Fuint 1) b)=true.
Proof.
 move=> H. by rewrite fit_uint_low (@is_zero_zeros b H) low_zeros.
Qed.
Lemma page_off p : is_zero (Store.acc (kflag p) s)=true ->
 is_zero (C.fit (Fuint 1) (Store.acc (page p) s))=true.
Proof.
 move=> Low. have /andP[/andP[X Y] Z]:=paths p.
 have [U W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (any_bit p) (@Eprim_unop VarOrder.T Uorr (ref (vec p)))) ltac:(right;by left))) Logic.eq_refl.
 have [R Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p
   (@Snode VarOrder.T (irq p) (ref (any_bit p))) ltac:(do 2 right;by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr ref] in R. rewrite U in R.
 have R1:TE.vtyp (irq p) te = Fuint 1 := R.
 have [T1 E1]:=cut p (kpre p) (irq p) (page p) ltac:(do 3 right;by left) R1 (wire snap _ _ Y).
 have [_ E2]:=cut p (kflag p) (kpre p) (access p) ltac:(do 4 right;by left) T1 (wire snap _ _ Z).
 exact (proj2 (E1 (proj1 (E2 (off _ Low))))).
Qed.
Theorem writes:~~is_zero (RFJointWBPins.writes s) -> value Flag15 (Some(s,true))=false.
Proof.
 move=> Wr. have [_ Low]:=RFJointKindTable.raw snap true Wr.
 have H:=page_off true Low.
 change (~~is_zero (C.fit (Fuint 1) (Store.acc (page true) s))=false).
 by rewrite H.
Qed.
End Run.
Print Assumptions writes.
End RFJointPageSuppress.
