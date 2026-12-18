From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 MemoryDataAddressReference MemoryPayloadAddress ForwardNodes RFPortJointReportBit RFPortJointReportRows
 MemoryLaneReports MemoryLaneDecode MemoryPayloadOpcode MemoryPayloadBlend MemoryPayloadDestination EventReplayAlignment.
Module EventReplayLane.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference MemoryLaneReports.MemoryLaneReports.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation lanes:=MemoryPayloadAddress.rows.
Local Notation va:=MemoryPayloadAddress.operands.
Local Notation permit:=MemoryPayloadDestination.success.
Local Notation matches:=MemoryPayloadOpcode.selected.
Definition pair (p:RFJointReportRows.row*lane):=
 let a:=p.1 in let r:=p.2 in
 [&& RFJointReportRows.decode a==decode r,decode r \in MemoryLaneDecode.MemoryLaneDecode.access,
 RFJointReportRows.vm a==translation r,
 RFJointReportRows.translated a==MemoryPayloadBlend.off r 14%num &
 ForwardNodes.CSRRead.hit (RFJointReportRows.trip a) (RFJointReportBit.neg (EventReplayAlignment.flag r))].
Definition pairs load:=zip (bank load) (lanes load).
Lemma table load:all pair (pairs load) /\ map fst (pairs load)=bank load /\ map snd (pairs load)=lanes load.
Proof. destruct load;vm_compute;repeat split;reflexivity. Qed.
Definition unaligned s word r:=matches (decode r) word &&
 ~~EventReplayAlignment.aligned (EventReplayAlignment.size_of r) (va r s).
Definition refused s word r:=matches (decode r) word && (active s (translation r) && ~~permit r s).
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num s).
Lemma row load a r:List.In (a,r) (pairs load) ->
 mis s a=unaligned s word r /\ page s a=refused s word r.
Proof.
 move=> In. have [T [_ L]]:=table load.
 have K:=N.all_list_member _ _ _ _ T In.
 cbn [pair fst snd] in K.
 have /andP[/eqP Key /andP[Member /andP[/eqP VM /andP[/eqP Route Gate]]]]:=K.
 have R:List.In r (st++ld).
 { have H:List.In r (map snd (pairs load)):=List.in_map (@snd RFJointReportRows.row lane) _ _ In.
   rewrite L in H. apply (List.in_or_app st ld r). destruct load;[right|left];exact H. }
 have Align:=EventReplayAlignment.actual snap _ R.
 have Bad:=proj2 (RFJointReportBit.invert snap _ _ _ Gate Align).
 rewrite /mis /unaligned /page /refused Key VM Route (MemoryPayloadOpcode.actual snap _ Member)
   (MemoryPayloadDestination.selected snap _ R).
 split;last reflexivity. rewrite /ForwardNodes.CSRRead.enabled Bad onebit. reflexivity.
Qed.
Theorem actual load:
 active s (mis_node load)=(active s 11610%num && has (unaligned s word) (lanes load)) /\
 active s (page_node load)=(active s 11610%num && has (refused s word) (lanes load)).
Proof.
 have [A [B _]]:=projection snap load. have [_ [Left Right]]:=table load.
 rewrite A B -Left -Right.
 have G:forall xs, (forall p,List.In p xs ->List.In p (pairs load)) ->
   has (mis s) (map fst xs)=has (unaligned s word) (map snd xs) /\
   has (page s) (map fst xs)=has (refused s word) (map snd xs).
 { elim=>[|[a r] xs IH] All;first by split.
   have [D E]:=row load a r (All _ (or_introl Logic.eq_refl)).
   have [U V]:=IH (fun p I=>All p (or_intror I)).
   cbn [has map fst snd]. by rewrite D E U V. }
 have [D E]:=G (pairs load) (fun p I=>I). by rewrite D E.
Qed.
End Current.
Print Assumptions actual.
End EventReplayLane.
