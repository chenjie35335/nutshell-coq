From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoVerification LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot ForwardNodes
 X0Logic MemoryLane MemoryCertificate MemoryObservation MemoryAssertion MemoryExceptionRunScope
 RFPortJointReportRows MemoryLaneDecode MemoryLaneReports MemoryLaneSystem.
Module MemoryLaneReference.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead RFJointReportRows MemoryLaneReports MemoryExceptionRunScope.
Definition request (load:bool):=if load then 10112%num else 10103%num.
Definition guard (load:bool):=if load then 10116%num else 10109%num.
Definition agree a b:=(decode a != decode b) || (permit a==permit b).
Lemma membership load:all (fun a=>decode a \in MemoryLaneDecode.access) (bank load).
Proof. destruct load;vm_compute;reflexivity. Qed.
Lemma keys left right:all (fun a=>all (agree a) (bank right)) (bank left).
Proof. destruct left,right;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp ForwardNodes.ForwardNodes.dictionary bank.
Lemma witness s rs:approved s rs=true ->
 exists a,List.In a rs /\ enabled s (decode a)=true /\ enabled s (permit a)=true.
Proof.
 elim:rs=>[|a r IH];first by [].
 cbn [approved]. case A:(enabled s (decode a)).
 - move=> P. exists a. exact (conj (or_introl Logic.eq_refl) (conj A P)).
 move/IH=>[b [B Good]]. exists b. exact (conj (or_intror B) Good).
Qed.
Lemma absent s rs:
 (forall b,List.In b rs -> enabled s (decode b)=true -> clean s b /\ enabled s (permit b)=true) ->
 has (mis s) rs=false /\ has (page s) rs=false.
Proof.
 elim:rs=>[|a r IH];first by split.
 move=> H. have [M P]:=IH (fun b B=>H b (or_intror B)).
 cbn [has].
 rewrite M P /mis /page. case E:(enabled s (decode a));last by split.
 have [T V]:=H a (or_introl Logic.eq_refl) E.
 have [U Y]:=T V. by rewrite U Y.
Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma off load : Store.acc (valid_node load) s=[::false] -> Store.acc (request load) s=[::false].
Proof.
 move=> Val.
 have Z:X0Logic.X0Logic.at_zero s (valid_node load).
 { exists 1. exact Val. }
 destruct load.
 - have B:=X0Logic.X0Logic.alias choices phase te s 13841%num 19044%num
    (MemoryObservation.MemoryObservation.endpoint snap _ _ ltac:(do 20 right;by left)) Z.
   have D:=MemoryObservation.MemoryObservation.wire_zero snap 12955%num 13841%num ltac:(do 21 right;by left) B.
   exact (proj2 (MemoryObservation.MemoryObservation.wire_false snap 10112%num 12955%num
    ltac:(do 22 right;by left) ltac:(do 3 right;by left) D)).
 have B:=X0Logic.X0Logic.alias choices phase te s 13838%num 19042%num
    (MemoryObservation.MemoryObservation.endpoint snap _ _ ltac:(do 16 right;by left)) Z.
 have D:=MemoryObservation.MemoryObservation.wire_zero snap 12952%num 13838%num ltac:(do 17 right;by left) B.
 exact (proj2 (MemoryObservation.MemoryObservation.wire_false snap 10103%num 12952%num
   ltac:(do 18 right;by left) ltac:(do 2 right;by left) D)).
Qed.
Theorem access load n reset:
 P.expr_true choices phase [::] (F.PropertyEnable n) lo_module_0_ports lo_module_0_stmts
 (MemoryAssertion.MemoryAssertion.enable (request load) reset) state ->
 enabled s 11610%num=true /\ approved s (bank load)=true.
Proof.
 move=> [_ V]. have [_ [_ [Bit _]]]:=projection snap load.
 apply/andP. case E:(enabled s 11610%num && approved s (bank load));first reflexivity.
 rewrite E in Bit. have Req:=off load Bit.
 have Wire:List.In (request load) MemoryCertificate.MemoryCertificate.wires.
 { destruct load;[do 3 right;by left|do 2 right;by left]. }
 rewrite (F.invalid_free_value (MemoryAssertion.MemoryAssertion.enable (request load) reset)
   choices phase [::] (F.PropertyEnable n) s S.canonical Logic.eq_refl) in V.
 exfalso. exact (MemoryAssertion.MemoryAssertion.inactive _ _ _ _
    (MemoryAssertion.MemoryAssertion.canonical_wire _ Wire) Req (Some_inj V)).
Qed.
Theorem accepted load: checking load choices phase state ->
 enabled s 11610%num=true /\ approved s (bank load)=true.
Proof.
 move=> On. apply (access load (MemoryExceptionRunScope.id load) (guard load)).
 by destruct load.
Qed.
Lemma no_fault source a:
 List.In a (bank source) -> enabled s (decode a)=true -> enabled s (permit a)=true ->
 forall target,enabled s (mis_node target)=false /\ enabled s (page_node target)=false.
Proof.
 move=> A On Good target.
 have K:=N.all_list_member _ _ _ _ (membership source) A.
 have [_ [Only _]]:=MemoryLaneDecode.unique snap _ K (negbTE On).
 have [M [P [_ Clean]]]:=projection snap target.
 have Rule b (B:List.In b (bank target)) (D:enabled s (decode b)=true):
    clean s b /\ enabled s (permit b)=true.
 { split;first exact (Clean _ B).
   have Eq:=Only _ (N.all_list_member _ _ _ _ (membership target) B) (negbTE D).
   have T:=N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ (keys source target) A) B.
   rewrite /agree Eq eqxx /= in T.
   by rewrite -(eqP T). }
 have [U V]:=absent _ _ Rule.
 by rewrite M P U V andbF.
Qed.
Theorem clear load : checking load choices phase state ->
 enabled s 11610%num=true /\ enabled s 19315%num=false.
Proof.
 move/(accepted load)=>[Live E].
 have [a [A [On Good]]]:=witness _ _ E.
 have [LM LP]:=no_fault _ _ A On Good true.
 have [SM SP]:=no_fault _ _ A On Good false.
 split;first exact Live.
 exact (MemoryLaneSystem.clear snap _ (N.all_list_member _ _ _ _ (membership load) A)
    (negbTE On) Live LM LP SM SP).
Qed.
End Actual.
Print Assumptions accepted.
Print Assumptions clear.
End MemoryLaneReference.
