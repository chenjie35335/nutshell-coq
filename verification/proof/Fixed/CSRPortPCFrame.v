From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortPCFIFO CSRPortPCResolved CSRPortPCAdjacency CSRPortPCPulse
 CSRPortPCEntry CSRPortPCSpan CSRPortPCXGate.
Module CSRPortPCFrame.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCAdjacency.CSRPortPCAdjacency CSRPortPCPulse.CSRPortPCPulse
 CSRPortPCSpan.CSRPortPCSpan CSRPortPCXGate.CSRPortPCXGate.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition bus x y past :=
 pop x=true -> exists p, walk past=Some(p,true)::behead (walk past) /\
   pc (C.fit (Fuint 39) (Store.acc 8977%num x))=front p /\ pc (Store.acc 8406%num y)=predicted p.
Definition gates x y (past:seq Store.t) :=
 occupied y=arriving x /\
 fires y=(~~ cold x && ~~clear x && launched x) /\
 (launched x=true -> occupied x=true) /\
 (pop x=true -> occupied x=true -> launched x=true) /\
 (cold x=true -> past=[::] /\ fires x=false) /\
 (cold x=false -> clear x=true -> fires x=true) /\
 (pop x=false -> pc (Store.acc 8406%num y)=pc (Store.acc 8406%num x)).
Lemma cleared x y past :
 gates x y past -> (cold x=true \/ clear x=true) -> CSRPortPCSpan.CSRPortPCSpan.valid y (x::past).
Proof.
 move=> [Arrive [Out [_ [_ [Reset [Redirect _]]]]]] Cancel Clean.
 unfold arriving in Arrive.
 unfold base. rewrite Arrive.
 change ((cold x=true \/ clear x=true)) in Cancel.
 case R:(cold x) in Arrive Out |- *.
 - have [Empty Off]:=Reset R. subst past.
   change (span (pending (y::x::[::])) (walk (x::[::])) (tip (x::[::]))).
   cbn [walk tip pending]. by rewrite R Out Off.
 have C0:clear x=true by case:Cancel=> [Bad|Yes];first by rewrite R in Bad.
 have On:=Redirect R C0. rewrite C0 in Out |- *.
 change (span (pending (y::x::past)) (walk (x::past)) (tip (x::past))).
 cbn [walk tip pending]. rewrite Out R C0 On /next.
 have J:is_zero (Store.acc 8559%num x)=false:=negbTE C0. by rewrite J.
Qed.
Lemma hold x y past:
 gates x y past -> cold x=false -> clear x=false -> clear y=false -> pop x=false ->
 base y (x::past)=base x past.
Proof.
 move=> [Arrive [Out [Active [_ [_ [_ Keep]]]]]] Warm No NoY Hold.
 rewrite /arriving Warm No Hold in Arrive. rewrite Warm No in Out.
 unfold base. rewrite Arrive.
 change ((if ~~launched x && occupied x then pc (Store.acc 8406%num y)
   else if fires y then next y (x::past) else pending (x::past))=
   (if occupied x then pc (Store.acc 8406%num x) else pending (x::past))).
 rewrite Out (Keep Hold).
 case L:(launched x).
 - rewrite (Active L) /next (negbFE NoY). reflexivity.
 by case:(occupied x).
Qed.
Theorem preserve x y past:
 CSRPortPCSpan.CSRPortPCSpan.valid x past -> gates x y past -> bus x y past ->
 (cold x=false -> clear x=false -> push x=true -> tip past=front x) ->
 CSRPortPCSpan.CSRPortPCSpan.valid y (x::past).
Proof.
 move=> Old G Read In.
 case R:(cold x);first exact (cleared _ _ _ G (or_introl R)).
 case F0:(clear x);first exact (cleared _ _ _ G (or_intror F0)).
 move=> Next. apply (propagate _ _ _ Old Next R F0);last exact (In R F0).
 unfold relay. case P:(pop x);last exact (hold _ _ _ G R F0 Next P).
 have [p [Q [_ Target]]]:=Read P.
 exists p. split;first exact Q. unfold base.
 by rewrite (proj1 G) /arriving R F0 P Target.
Qed.
Theorem dispatch x y past:
 CSRPortPCSpan.CSRPortPCSpan.valid x past -> gates x y past -> bus x y past ->
 CSRPortPCEntry.CSRPortPCEntry.demand x y past.
Proof.
 move=> Old [Arrive [Fire [Active [Issue _]]]] Read [Enabled _] Hit.
 have On:occupied y=true by rewrite /occupied Enabled.
 have P:pop x=true by rewrite /pop Hit.
 rewrite Arrive /arriving in On. have /andP[/andP[N C0] _]:=On.
 have Warm:=negbTE N. have No:=negbTE C0.
 have [p [Q [PC _]]]:=Read P.
 have [Entry _]:=consume _ _ _ Old No Q.
 rewrite PC -Entry /base Fire Warm No.
 case L:(launched x);first by rewrite (Active L).
 case O:(occupied x);last reflexivity.
 by rewrite (Issue P O) in L.
Qed.
Print Assumptions dispatch.
Print Assumptions preserve.
End CSRPortPCFrame.
