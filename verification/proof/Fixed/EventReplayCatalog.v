From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot
 RFPortJointSignature RFPortJointNonwriter RFPortJointImmOther
 RFPortJointSignatureMask RFPortJointNonwriterMask RFPortJointImmOtherMask RFPortJointWriterDefined.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import MemoryLaneDecode ForwardNodes RFPortJointBits RFPortJointStackGate.
From NutFixed Require Import MemoryPayloadOpcode RFPortJointSignatureTypes.
From NutProof Require Import DecoderMaskProjection.
Module EventReplayCatalog.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 RFJointSignature RFJointSignatureMask MemoryLaneDecode.MemoryLaneDecode.
Local Notation hit:=ForwardNodes.CSRRead.hit.
Definition wrapper_ok k:=match extra k with
 |Direct=>gate k==cmp k
 |Boolean b=>hit (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (lit [::b]))
 |Other f=>((f \in RFJointSignature.flags) || (f==73975%num)) &&
  hit (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref f)) end.
Definition test k:=hit (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k))) && wrapper_ok k.
Definition guards s k:=match extra k with
 |Direct=>true|Boolean b=>b|Other f=>lsb (Store.acc f s) end.
Definition rule s word k:=pattern k word && guards s k.
Definition decoded s word g:=has (fun k=>(gate k==g) && rule s word k) book.
Lemma table:all test book /\ all (fun p=>p.2 \in map gate book) RFJointWriterDefined.stages.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Lemma value k:List.In k book -> Store.acc (gate k) s=[::rule s word k].
Proof.
 move=> K.
 have Eq:Store.acc (cmp k) s=[::pattern k word].
 { move:K. rewrite /book. move=> Member.
   case:(List.in_app_or _ _ _ Member)=>[A|B];first exact (RFJointSignatureMask.compare snap _ A).
   case:(List.in_app_or _ _ _ B)=>[D|E];first exact (RFJointNonwriterMask.compare snap _ D).
   exact (RFJointImmOtherMask.compare snap _ E). }
 have /andP[Cmp Link]:=N.all_list_member _ _ _ _ (proj1 table) K.
 have [TC _]:=ForwardNodes.CSRRead.read snap _ _ Cmp Logic.eq_refl.
 change (TE.vtyp (cmp k) te=Fuint 1) in TC.
 rewrite /rule /guards. rewrite /wrapper_ok in Link.
 case E:(extra k)=>[|b|flag] in Link |- *.
 - by rewrite (eqP Link) Eq andbT.
 - have [_ V]:=ForwardNodes.CSRRead.read snap _ _ Link Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [LoFirrtl.type_of_fexpr ref lit] in V. rewrite TC in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 [::b]))) in V.
   rewrite V Eq. by case:(pattern k word);destruct b.
 have /andP[/orP[Typed|/eqP Same] Gate]:=Link.
 - have T:=RFJointSignatureTypes.typed snap _ (N.mem_to_list_in _ _ Typed).
   have [_ V]:=ForwardNodes.CSRRead.read snap _ _ Gate Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [LoFirrtl.type_of_fexpr ref] in V. rewrite TC T in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
   rewrite V Eq !zext0 fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
   by case:(pattern k word);case:(Store.acc flag s)=>[|[] [|q qs]].
 have T:TE.vtyp flag te=Fuint 1.
 { rewrite Same. exact (proj1 (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointNonwriterMask.key))). }
 have [_ V]:=ForwardNodes.CSRRead.read snap _ _ Gate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V.
 cbn [LoFirrtl.type_of_fexpr ref] in V. rewrite TC T in V.
 change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
 rewrite V Eq !zext0 fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 by case:(pattern k word);case:(Store.acc flag s)=>[|[] [|q qs]].
Qed.
Theorem actual p:List.In p RFJointWriterDefined.stages ->ForwardNodes.CSRRead.enabled s p.2=decoded s word p.2.
Proof.
 move=> In. have Cover:=N.all_list_member _ _ _ _ (proj2 table) In.
 have [k [Key K]]:=MemoryPayloadOpcode.coverage _ _ Cover.
 unfold decoded. apply/idP/idP.
 - move=> On. apply (proj2 (MemoryPayloadOpcode.some _ _)). exists k. split;first exact K.
   rewrite Key eqxx /=. rewrite /ForwardNodes.CSRRead.enabled -Key (value k K) in On.
   by case:(rule s word k) in On |- *.
 move=> Seen. have [q [Member /andP[/eqP G Yes]]]:=proj1 (MemoryPayloadOpcode.some _ _) Seen.
 rewrite /ForwardNodes.CSRRead.enabled -G (value q Member) Yes. reflexivity.
Qed.
End Current.
Print Assumptions actual.
End EventReplayCatalog.
