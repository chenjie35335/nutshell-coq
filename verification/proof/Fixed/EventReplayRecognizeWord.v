From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutFixed Require Import RFPortJointWriterDefined EventReplayCatalog EventReplayRecognized.
From NutFixed Require Import EventReplayCompressed MemoryLaneDecode MemoryPayloadOpcode
 RFPortJointSignature RFPortJointSignatureMask.
Module EventReplayRecognizeWord.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFJointWriterDefined
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Local Notation book:=MemoryLaneDecode.MemoryLaneDecode.book.
Definition qualify word k:=match RFJointSignature.extra k with
 |RFJointSignature.Direct=>true
 |RFJointSignature.Boolean b=>b
 |RFJointSignature.Other f=>EventReplayCompressed.field f word end.
Definition matches word k:=RFJointSignatureMask.pattern k word && qualify word k.
Definition recognized word:=has (matches word) book.
Lemma coverage:all (fun k=>RFJointSignature.gate k \in map snd stages) book.
Proof. vm_compute;reflexivity. Qed.
Lemma some (p:VarOrder.T*VarOrder.T->bool) xs:
 has p xs=true <->exists k,List.In k xs /\ p k=true.
Proof.
 elim:xs=>[|k rest IH].
 - split;first discriminate. by move=> [q [[] _]].
 cbn [has]. split.
 - move/orP=>[Now|Later];first by exists k;split;first left.
   have [q [In On]]:=proj1 IH Later. exists q. split;[by right|exact On].
 move=> [q [[<-|In] On]];first by rewrite On.
 by rewrite (proj2 IH (ex_intro _ q (conj In On))) orbT.
Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Lemma same xs:(forall p,List.In p xs -> List.In p stages) ->
 has (fun p=>enabled s p.2) xs=has (fun p=>EventReplayCatalog.decoded s word p.2) xs.
Proof.
 elim:xs=>[|p more IH] All;first reflexivity.
 cbn [has]. rewrite (EventReplayCatalog.actual snap _ (All p (or_introl Logic.eq_refl))).
 rewrite (IH (fun q M=>All q (or_intror M))). reflexivity.
Qed.
Lemma rule k:List.In k book ->EventReplayCatalog.rule s word k=matches word k.
Proof.
 move=> In. have /andP[_ H]:=N.all_list_member _ _ _ _ (proj1 EventReplayCatalog.table) In.
 rewrite /EventReplayCatalog.wrapper_ok in H.
 rewrite /EventReplayCatalog.rule /EventReplayCatalog.guards /matches /qualify.
 case E:(RFJointSignature.extra k)=>[|b|f] in H |- *;try reflexivity.
 have /andP[/orP[InF|/eqP Eq] _]:=H.
 - rewrite (EventReplayCompressed.actual snap f (or_intror (N.mem_to_list_in _ _ InF))). reflexivity.
 rewrite (EventReplayCompressed.actual snap f (or_introl (Logic.eq_sym Eq))). reflexivity.
Qed.
Lemma result:has (fun p=>EventReplayCatalog.decoded s word p.2) stages=recognized word.
Proof.
 unfold recognized,EventReplayCatalog.decoded. apply/idP/idP.
 - move=> Yes. have [p [_ Gate]]:=proj1 (some _ _) Yes.
   have [k [In /andP[_ Fire]]]:=proj1 (MemoryPayloadOpcode.some _ _) Gate.
   apply (proj2 (MemoryPayloadOpcode.some _ _)). exists k. rewrite -(rule k In). exact (conj In Fire).
 move=> Yes. have [k [In Fire]]:=proj1 (MemoryPayloadOpcode.some _ _) Yes.
 have G:=N.all_list_member _ _ _ _ coverage In.
 have [p [Eq I]]:=proj1 (List.in_map_iff snd stages _) (N.mem_to_list_in _ _ G).
 apply (proj2 (some _ _)). exists p. split;first exact I.
 apply (proj2 (MemoryPayloadOpcode.some _ _)). exists k. split;first exact In.
 rewrite Eq eqxx (rule k In) Fire. reflexivity.
Qed.
Theorem actual:enabled s 11610%num=true -> enabled s 50243%num= ~~recognized word.
Proof.
 move=> Live. rewrite (EventReplayRecognized.actual snap) Live /EventReplayRecognized.recognized (same _ (fun p M=>M)) result.
 reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplayRecognizeWord.
