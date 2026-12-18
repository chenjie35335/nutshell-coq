From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit
 LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot ForwardNodes
 RFPortJointReportRows MemoryLaneReports MemoryLaneDecode MemoryLaneReference
 EventPortVector EventPortSources EventReplayPriorPages.
Module EventReplayPriorLines.
Import CheckerRows.CheckerRows RFPortJointReportRows.RFJointReportRows
 EventPortVector.EventPortVector EventPortSources.EventPortSources.
Local Notation active:=ForwardNodes.CSRRead.enabled.
Local Notation access:=MemoryLaneDecode.MemoryLaneDecode.access.
Local Notation bank:=MemoryLaneReports.MemoryLaneReports.bank.
Local Notation page:=MemoryLaneReports.MemoryLaneReports.page.
Local Notation faults:=EventReplayPriorPages.page.
Local Notation mis:=EventReplayPriorPages.alignment.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp
 MemoryLaneReports.MemoryLaneReports.bank MemoryLaneDecode.MemoryLaneDecode.access.
Definition row_hit y r:=active y (RFPortJointReportRows.RFJointReportRows.decode r).
Definition memory y:=has (row_hit y) (bank true) || has (row_hit y) (bank false).
Lemma unused y rs:has (row_hit y) rs=false ->has (page y) rs=false.
Proof.
 elim:rs=>[|r rs IH];first reflexivity.
 cbn [has]. move=> /Bool.orb_false_iff [Off Tail].
 rewrite (IH Tail) /page. unfold row_hit in Off. by rewrite Off.
Qed.
Lemma used y load:has (row_hit y) (bank load)=true ->
 exists g,g \in access /\ active y g=true.
Proof.
 have H:=MemoryLaneReference.MemoryLaneReference.membership load.
 move: H. elim:(bank load)=>[|r rs IH];first by [].
 cbn [all has]. move=> /andP [A B] /orP [Hit|Any];last exact (IH B Any).
 exact (ex_intro _ (RFPortJointReportRows.RFJointReportRows.decode r) (conj A Hit)).
Qed.
Section Snapshot.
Context {choices ph states state te} (snap:S.snapshot choices ph states state te).
Local Notation y:=(C.current_values state).
Lemma current:active y 11610%num=true ->
 faults (physical y)=(has (page y) (bank true)||has (page y) (bank false)).
Proof.
 move=> Live.
 have [_ [L _]]:=MemoryLaneReports.MemoryLaneReports.projection snap true.
 have [_ [D _]]:=MemoryLaneReports.MemoryLaneReports.projection snap false.
 cbn [MemoryLaneReports.MemoryLaneReports.page_node] in L,D.
 change (active y 72336%num || active y 70675%num=(has (page y) (bank true)||has (page y) (bank false))).
 by rewrite L D Live !andTb.
Qed.
Theorem transport m:active y 11610%num=true ->
 raised m=raised (physical y) ->cause m=cause (physical y) ->
 (faults m=true ->mis m=false) ->
 (memory y && faults m)=(has (page y) (bank true)||has (page y) (bank false)).
Proof.
 move=> Live Raised Cause Separate.
 case Seen:(memory y);last first.
 { rewrite /memory in Seen. have [L D]:=proj1 (Bool.orb_false_iff _ _) Seen.
   by rewrite (unused _ _ L) (unused _ _ D). }
 have Found:exists g,g \in access /\ active y g=true.
 { rewrite /memory in Seen. move/orP:Seen=>[L|D];[exact (used _ _ L)|exact (used _ _ D)]. }
 have [g [K G]]:=Found.
 rewrite andTb -(current Live).
 exact (EventReplayPriorPages.observed snap g m K G Live Raised Cause Separate).
Qed.
End Snapshot.
Print Assumptions transport.
End EventReplayPriorLines.
