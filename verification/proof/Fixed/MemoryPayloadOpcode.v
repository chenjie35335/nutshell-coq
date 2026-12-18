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
Module MemoryPayloadOpcode.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 RFJointSignature RFJointSignatureMask MemoryLaneDecode.MemoryLaneDecode.
Local Notation hit:=ForwardNodes.CSRRead.hit.
Definition data:=filter (fun k=>gate k \in access) book.
Definition legal k:=if gate k==cmp k then true else
 match extra k with
 |Other f=>[&& RFJointStackGate.test f,
 hit (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k))) &
 hit (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref f))]
 |_=>false end.
Lemma table:all legal data /\ all (fun g=>g \in map gate data) access.
Proof. vm_compute;split;reflexivity. Qed.
Definition measure k inst:=
 pattern k inst && ((gate k==cmp k) || (extract 11 7 inst!=zeros 5)).
Definition selected g inst:=has (fun k=>(gate k==g) && measure k inst) data.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp access.
Lemma included k:List.In k data ->List.In k book.
Proof.
 unfold data. generalize book.
 elim=>[|q rest IH];first by [].
 cbn [filter]. case:(gate q \in access).
 - by move=> [Here|There];[left|right;apply IH].
 by move=> There;right;apply IH.
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation inst:=(Store.acc 19145%num s).
Lemma guard f:RFJointStackGate.test f ->
 TE.vtyp f te=Fuint 1 /\ Store.acc f s=[::extract 11 7 inst!=zeros 5].
Proof.
 move=> H.
 case E:(extract 11 7 inst==zeros 5).
 - have /andP[Raw Flag]:=H.
   have [T [Val _]]:=RFJointBits.raw snap _ _ _ _ Raw.
   have [Ty V]:=ForwardNodes.CSRRead.read snap _ _ Flag Logic.eq_refl.
   split;first exact Ty.
   rewrite LoExpressionFacts.value_binary !value_ref value_literal in V.
   cbn [LoFirrtl.type_of_fexpr ref lit] in V.
   by rewrite V T Val (eqP E).
 have NZ:extract 11 7 inst<>zeros 5 by move=> Bad;rewrite Bad eqxx in E.
 exact (RFJointStackGate.test_nonzero snap _ H NZ).
Qed.
Lemma value k:List.In k data ->Store.acc (gate k) s=[::measure k inst].
Proof.
 move=> In.
 have Eq:Store.acc (cmp k) s=[::pattern k inst].
 { have Member:=included k In. unfold book in Member.
   case:(List.in_app_or _ _ _ Member)=>[A|B];first exact (RFJointSignatureMask.compare snap _ A).
   case:(List.in_app_or _ _ _ B)=>[D|E];first exact (RFJointNonwriterMask.compare snap _ D).
   exact (RFJointImmOtherMask.compare snap _ E). }
 have Check:=N.all_list_member _ _ _ _ (proj1 table) In.
 rewrite /measure. unfold legal in Check.
 case Direct:(gate k==cmp k) in Check |- *.
 - by rewrite (eqP Direct) Eq /= andbT.
 case:(extra k)=>[|b|f] in Check;try discriminate Check.
 have /andP[Guard /andP[Cmp Gate]]:=Check.
 have [TF VF]:=guard f Guard.
 have [TC _]:=ForwardNodes.CSRRead.read snap _ _ Cmp Logic.eq_refl.
 change (TE.vtyp (cmp k) te=Fuint 1) in TC.
 have [_ V]:=ForwardNodes.CSRRead.read snap _ _ Gate Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr ref] in V. rewrite TC TF in V.
 change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc f s)))) in V.
 by rewrite V Eq VF.
Qed.
Lemma some (p:column->bool) xs:
 has p xs=true <-> exists k,List.In k xs /\ p k=true.
Proof.
 elim:xs=>[|k rest IH].
 - split;first discriminate. by move=> [q [[] _]].
 cbn [has]. split.
 - move/orP=>[Now|Later];first by exists k;split;first left.
   have [q [In On]]:=proj1 IH Later. exists q. by split;first right.
 move=> [q [[Eq|In] On]].
 - subst q. by rewrite On.
 by rewrite (proj2 IH (ex_intro _ q (conj In On))) orbT.
Qed.
Local Opaque data.
Lemma coverage g xs:g \in map gate xs ->exists k,gate k=g /\ List.In k xs.
Proof.
 elim:xs=>[|q qs IH];first by [].
 cbn [map]. rewrite in_cons. move/orP=>[/eqP Eq|Rest].
 - exists q. split;first exact (Logic.eq_sym Eq). by left.
 have [k [E In]]:=IH Rest. exists k. split;first exact E. by right.
Qed.
Theorem actual g:g \in access ->ForwardNodes.CSRRead.enabled s g=selected g inst.
Proof.
 move=> M. have Cover:=elimT allP (proj2 table) g M.
 have [k [Key K]]:=coverage _ _ Cover.
 unfold selected. apply/idP/idP.
 - move=> On. apply (proj2 (some _ _)). exists k. split;first exact K.
   rewrite Key eqxx /=. rewrite /ForwardNodes.CSRRead.enabled -Key (value k K) in On.
   by case:(measure k inst) in On |- *.
 move=> Seen. have [q [In /andP[/eqP G Yes]]]:=proj1 (some _ _) Seen. rewrite /ForwardNodes.CSRRead.enabled -G
   (value q In) Yes. reflexivity.
Qed.
End Snapshot.
Print Assumptions actual.
End MemoryPayloadOpcode.
