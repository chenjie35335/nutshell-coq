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
From NutFixed Require Import EventReplayVM EventReplayLane MemoryLaneSystem EventPortVector EventPortSources.
Module EventReplayPriorPages.
Import CheckerRows.CheckerRows MemoryDataAddressReference.MemoryDataAddressReference
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation lanes:=MemoryPayloadAddress.rows.
Local Notation access:=MemoryLaneDecode.MemoryLaneDecode.access.
Local Notation flag:=EventReplayAlignment.flag.
Local Notation pick:=MemoryPayloadOpcode.selected.
Local Notation mis:=EventReplayLane.unaligned.
Local Notation bad:=EventReplayLane.refused.
Lemma membership:all (fun r=>MemoryDataAddressReference.MemoryDataAddressReference.decode r \in access) (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp
 MemoryPayloadOpcode.selected MemoryLaneDecode.MemoryLaneDecode.access st ld.
Lemma present (f:lane->bool) rs:has f rs=true ->exists r,List.In r rs /\ f r=true.
Proof.
 elim:rs=>[|a rs IH];first by [].
 cbn [has]. move=> /orP [A|B].
 - exact (ex_intro _ a (conj (or_introl Logic.eq_refl) A)).
 have [b [In Hit]]:=IH B. exact (ex_intro _ b (conj (or_intror In) Hit)).
Qed.
Lemma included k r:List.In r (lanes k) ->List.In r (st++ld).
Proof.
 move=> In. apply (List.in_or_app st ld r). unfold MemoryPayloadAddress.rows in In.
 destruct k;[by right|by left].
Qed.
Section Snapshot.
Context {choices ph states state te} (snap:S.snapshot choices ph states state te).
Local Notation y:=(C.current_values state).
Local Notation word:=(Store.acc 19145%num y).
Lemma exclusive i j:
 has (mis y word) (lanes i)=true ->has (bad y word) (lanes j)=false.
Proof.
 move=> On. case Pending:(has (bad y word) (lanes j));last reflexivity.
 have [r [In /andP[Key Unaligned]]]:=present _ _ On.
 have [t [Other /andP[Selected /andP[VM _]]]]:=present _ _ Pending.
 have R:=included _ _ In. have T:=included _ _ Other.
 have A:=N.all_list_member _ _ _ _ membership R.
 have B:=N.all_list_member _ _ _ _ membership T.
 have E:active y (MemoryDataAddressReference.MemoryDataAddressReference.decode r)=true by rewrite (MemoryPayloadOpcode.actual snap _ A).
 have F:active y (MemoryDataAddressReference.MemoryDataAddressReference.decode t)=true by rewrite (MemoryPayloadOpcode.actual snap _ B).
 have [_ [Only _]]:=MemoryLaneDecode.MemoryLaneDecode.unique snap _ A (negbTE E).
 have Same:flag r=flag t by rewrite /flag (Only _ B (negbTE F)).
 rewrite (EventReplayVM.actual snap _ T) in VM.
 have /andP[Aligned _]:=VM.
 have Low:=proj2 (EventReplayAlignment.actual snap _ R).
 have High:=proj2 (EventReplayAlignment.actual snap _ T).
 rewrite Same High (negbTE Unaligned) Aligned in Low. discriminate.
Qed.
Lemma separate:active y 11610%num=true ->
 (active y 70649%num || active y 70629%num)=true ->
 (active y 72336%num || active y 70675%num)=false.
Proof.
 move=> Live.
 have [A B]:=EventReplayLane.actual snap true.
 have [D E]:=EventReplayLane.actual snap false.
 cbn [MemoryLaneReports.MemoryLaneReports.mis_node MemoryLaneReports.MemoryLaneReports.page_node] in A,B,D,E.
 rewrite A B D E Live !andTb.
 by move=> /orP [L|S0];[rewrite (exclusive _ true L) (exclusive _ false L)|
    rewrite (exclusive _ true S0) (exclusive _ false S0)].
Qed.
Definition memory_mask (a b c d:bool):=Mask false false false false a false b false
 false false false false false c false d.
Lemma shape g:g \in access ->active y g=true ->active y 11610%num=true ->
 physical y=memory_mask (active y 70649%num) (active y 70629%num) (active y 72336%num) (active y 70675%num).
Proof.
 move=> K G Live.
 have [A [B [D [E [U [V W]]]]]]:=MemoryLaneSystem.MemoryLaneSystem.other_causes snap _ K (negbTE G) Live.
 unfold ForwardNodes.CSRRead.enabled in A,B,D,E,U,V,W.
 by rewrite /physical A B D E U V W.
Qed.
End Snapshot.
Definition page m:=b13 m || b15 m.
Definition alignment m:=b4 m || b6 m.
Definition selected n:=(n==13)||(n==15).
Lemma selected_page m:selected (cause m)=true ->page m=true.
Proof.
 rewrite /cause /page.
 case:(b3 m);first by []. case:(b12 m);first by []. case:(b1 m);first by [].
 case:(b2 m);first by []. case:(b0 m);first by []. case:(b11 m);first by [].
 case:(b9 m);first by []. case:(b8 m);first by []. case:(b6 m);first by [].
 case:(b4 m);first by []. case:(b15 m);first by rewrite orbT.
 case:(b13 m);first by []. case:(b7 m);first by []. by case:(b5 m).
Qed.
Lemma phase m a b c d:
 raised m=raised (memory_mask a b c d) ->cause m=cause (memory_mask a b c d) ->
 (a||b=true -> c||d=false) ->(page m=true ->alignment m=false) ->
 page m=c||d.
Proof.
 move=> Raised Cause Separate Clean.
 case P:(page m).
 - have R:raised m=true.
   { rewrite /raised /vector. move: P. rewrite /page.
     move=> /orP [L|S0];[rewrite L|rewrite S0]; by rewrite /= !orbT. }
   have Al:=Clean P.
   have Neither:(cause m==4)||(cause m==6)=false.
   { have [L S0]:=proj1 (Bool.orb_false_iff (b4 m) (b6 m)) Al.
     rewrite /cause L S0.
     case:(b3 m);first reflexivity. case:(b12 m);first reflexivity.
     case:(b1 m);first reflexivity. case:(b2 m);first reflexivity.
     case:(b0 m);first reflexivity. case:(b11 m);first reflexivity.
     case:(b9 m);first reflexivity. case:(b8 m);first reflexivity.
     case:(b15 m);first reflexivity. case:(b13 m);first reflexivity.
     case:(b7 m);first reflexivity. by case:(b5 m). }
   rewrite Raised in R. rewrite Cause in Neither.
   by destruct a,b,c,d.
 case Q:(c||d);last reflexivity.
 have Off:a||b=false.
 { case A:(a||b);last reflexivity. by rewrite (Separate A) in Q. }
 have Hit:selected (cause m)=true by rewrite Cause;destruct a,b,c,d.
 by rewrite (selected_page m Hit) in P.
Qed.
Theorem observed {choices ph states state te} (snap:S.snapshot choices ph states state te) g m:
 let y:=C.current_values state in
 g \in access ->active y g=true ->active y 11610%num=true ->
 raised m=raised (physical y) ->cause m=cause (physical y) ->
 (page m=true ->alignment m=false) ->page m=page (physical y).
Proof.
 move=> y K G Live Raised Cause Clean.
 have Shape:=shape snap _ K G Live. rewrite Shape in Raised Cause |- *.
 exact (phase _ _ _ _ _ Raised Cause (separate snap Live) Clean).
Qed.
Print Assumptions observed.
End EventReplayPriorPages.
