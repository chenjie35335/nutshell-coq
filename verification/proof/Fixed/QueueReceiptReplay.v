From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutFixed Require Import QueueReceiptCore.
Module QueueReceiptReplay.
Local Notation bits:=(seq bool).
Definition event:=QueueReceiptCore.QueueReceiptCore.event bits.
Definition Event:=@QueueReceiptCore.QueueReceiptCore.Event bits.
Definition normal:=@QueueReceiptCore.QueueReceiptCore.normal bits.
Definition enqueue:=@QueueReceiptCore.QueueReceiptCore.enqueue bits.
Definition dequeue:=@QueueReceiptCore.QueueReceiptCore.dequeue bits.
Definition payload:=@QueueReceiptCore.QueueReceiptCore.payload bits.
Definition captured (filled valid ready:bool):=valid && (if filled then ready else ~~ready).
Definition drained (filled ready:bool):=filled && ready.
Definition occupied (filled v r:bool):=if r then filled && v else filled || v.

Section Receipt.
Variable Entry:Type.
Variables response release:Entry->bool.
Variable word:Entry->bits.
Definition label:Type:=(Entry * seq Entry)%type.
Definition record:Type:=(label * bits)%type.
Definition erase:=@QueueReceiptCore.QueueReceiptCore.erase label bits.
Definition data:=@QueueReceiptCore.QueueReceiptCore.data label bits.
Definition advance:=@QueueReceiptCore.QueueReceiptCore.record_advance bits label bits.
Definition erase_advance:=@QueueReceiptCore.QueueReceiptCore.erase_advance bits label bits.
Definition data_advance:=@QueueReceiptCore.QueueReceiptCore.data_advance bits label bits.
Definition advance_guarded_forall (pred:record->Prop) ev (entry:label) (value:bits) records :=
  @QueueReceiptCore.QueueReceiptCore.advance_guarded_forall bits record pred ev (entry,value) records.

Fixpoint buffered (stores:seq Entry) :=
 match stores with
 | [::] => false
 | x::past => if size past==0 then false
              else occupied (buffered past) (response x) (release x)
 end.
Definition balance s past:=buffered past=release s.
Definition accepted packet older :=
 older<>[::] /\ response packet=true /\
 (buffered older=true -> release packet=true) /\
 (release packet=true -> buffered older=true).
Definition quiet (newer:seq Entry):=List.Forall (fun z=>release z=false) newer.
Lemma space (a b:bool) : (a=true -> b=true) -> (b=true -> a=true) ->
 captured a true b=true /\ occupied a true b=true.
Proof. destruct a,b;move=> P Q;try (split;reflexivity).
 - have X:=P Logic.eq_refl. discriminate.
 - have X:=Q Logic.eq_refl. discriminate.
Qed.
Lemma started (xs:seq Entry):xs<>[::] -> (size xs==0)=false.
Proof. by case:xs=>[|x xs]. Qed.
Lemma wait_step s older : buffered older=true -> release s=false ->
 buffered (s::older)=true.
Proof.
 move=> Full Idle. have Non:(size older==0)=false.
 { by case:older Full=>[|a xs]. }
 cbn [buffered]. by rewrite Non Full Idle.
Qed.
Definition sampled d past:=Event (size past!=0)
 (captured (buffered past) (response d) (release d))
 (drained (buffered past) (release d)) [::word d].
Fixpoint receipts (stores:seq Entry) : seq record :=
 match stores with
 | [::]=>[::]
 | d::older=>advance (sampled d older) (d,older) (word d) (receipts older)
 end.
Definition born stores (item:record):=
 exists newer, stores=newer++item.1.1::item.1.2 /\
 normal (sampled item.1.1 item.1.2)=true /\
 enqueue (sampled item.1.1 item.1.2)=true /\ item.2=word item.1.1.
Lemma birth_extend stores s item:born stores item ->born (s::stores) item.
Proof.
 move=> [newer [Pair Facts]]. exists (s::newer). split;last exact Facts. by rewrite Pair.
Qed.
Theorem numbered_births stores:List.Forall (born stores) (receipts stores).
Proof.
 elim:stores=>[|s stores IH];first constructor.
 apply advance_guarded_forall.
 - eapply List.Forall_impl;last exact IH.
   move=> item. exact (birth_extend stores s item).
 - move=> Normal Accepted. exists [::]. exact (conj erefl (conj Normal (conj Accepted erefl))).
Qed.
(* A depth-one implementation has no second slot. Empty bypass and a
   blocked full queue both leave the current response out of the RAM. *)
Definition present stores :=
 exists newer packet older, stores=newer++packet::older /\
 accepted packet older /\ quiet newer /\
 receipts stores=[::((packet,older),word packet)].
Definition exact_state stores :=
 if buffered stores then present stores else receipts stores=[::].
Lemma arrived packet older : accepted packet older ->
 (buffered older=true -> present older) -> (buffered older=false -> receipts older=[::]) ->
 present (packet::older).
Proof.
 move=> [Non [V [A B]]] Big Small.
 exists [::],packet,older. split;first reflexivity. split;first exact (conj Non (conj V (conj A B))).
 split;first constructor.
 have Eq:(size older!=0) by rewrite (started _ Non).
 cbn [receipts].
 unfold sampled. rewrite Eq V. case Full:(buffered older).
 - have [_ [q [tail [_ [_ [_ One]]]]]]:=Big Full. by rewrite (A Full) One.
 - have R:release packet=false.
   { case E:(release packet);last reflexivity. have X:=B E. by rewrite Full in X. }
   by rewrite R (Small Full).
Qed.
Lemma retained s past : past<>[::] -> buffered past=true -> release s=false ->
 present past -> present (s::past).
Proof.
 move=> Non Full Wait [newer [packet [older [Split [Owner [Quiet Body]]]]]].
 exists (s::newer),packet,older. split;first by rewrite Split.
 split;first exact Owner. split;first by constructor.
 cbn [receipts]. unfold sampled. rewrite (started _ Non) Full Wait Body. by case:(response s).
Qed.
Lemma drained_empty s past : past<>[::] -> buffered past=true -> release s=true ->
 response s=false -> present past -> receipts (s::past)=[::].
Proof.
 move=> Non Full Read Gone [_ [packet [older [_ [_ [_ Body]]]]]].
 cbn [receipts]. unfold sampled. by rewrite (started _ Non) Full Read Gone Body.
Qed.
Lemma bypass s past : past<>[::] -> buffered past=false -> receipts past=[::] ->
 (response s=false \/ release s=true) -> receipts (s::past)=[::].
Proof.
 move=> Non Free Empty.
 cbn [receipts]. unfold sampled. rewrite (started _ Non) Free Empty.
 case=>[V|R];first by rewrite V. rewrite R. by case:(response s).
Qed.
Theorem exact_history stores : exact_state stores.
Proof.
 elim:stores=>[|s past H];first reflexivity.
 have Cases:past=[::] \/ past<>[::] by case:past H=>[|a ys] _;[by left|right;discriminate].
 case:Cases=>[->|Non];first reflexivity.
 have Big:buffered past=true -> present past by move=> R;rewrite /exact_state R in H.
 have Small:buffered past=false -> receipts past=[::] by move=> R;rewrite /exact_state R in H.
 unfold exact_state. cbn [buffered]. rewrite (started _ Non) /occupied.
 case F:(buffered past);case R:(release s).
 - case V:(response s).
   + refine (arrived s past _ Big Small). split;first exact Non. split;first exact V. by rewrite F R.
   + exact (drained_empty _ _ Non F R V (Big F)).
 - exact (retained _ _ Non F R (Big F)).
 - exact (bypass _ _ Non F (Small F) (or_intror R)).
 - case V:(response s).
   + refine (arrived s past _ Big Small). split;first exact Non. split;first exact V. by rewrite F R.
   + exact (bypass _ _ Non F (Small F) (or_introl V)).
Qed.
(* Timestamp projections only mention the prefix carried by a receipt.
   The report payload is never a premise of the ownership adapter. *)
Definition owned stores packet older:=
 List.In (packet,older) (erase (receipts stores)).
Lemma ownership stores packet older : owned stores packet older ->
 balance packet older.
Proof.
 move=> Taken. unfold owned,erase in Taken.
 have [item [Tag Member]]:=proj1 (List.in_map_iff _ _ _) Taken.
 have Born:=proj1 (List.Forall_forall _ _) (numbered_births stores) item Member.
 have [_ [_ [_ [Gate _]]]]:=Born.
 destruct item as [entry value]. cbn in Tag. subst entry.
 change (captured (buffered older) (response packet) (release packet)=true) in Gate.
 unfold balance. unfold captured in Gate.
 by case:(buffered older) Gate; case:(release packet);case:(response packet).
Qed.
(* The same receipt remains at the head at every later blocked edge.
   This includes the edge immediately before the checker, not only EX. *)
Lemma stamped packet older: accepted packet older ->
 receipts (packet::older)=[::((packet,older),word packet)] /\
 buffered (packet::older)=true.
Proof.
 move=> [Non [V [A B]]]. have [Capture Full]:=space _ _ A B.
 have H:=exact_history older. unfold exact_state in H.
 split;last (cbn [buffered]; rewrite (started _ Non) V; exact Full).
 cbn [receipts]. unfold sampled. rewrite (started _ Non) V.
 case E:(buffered older) in H |- *.
 - have [_ [q [tail [_ [_ [_ One]]]]]]:=H. by rewrite (A E) One.
 - have R:release packet=false.
   { case EQ:(release packet);last reflexivity. have X:=B EQ. by rewrite E in X. }
   by rewrite R H.
Qed.
Lemma held_receipt newer packet older: accepted packet older -> quiet newer ->
 receipts (newer++packet::older)=[::((packet,older),word packet)] /\
 buffered (newer++packet::older)=true.
Proof.
 move=> Grant Wait. induction Wait as [|s xs Idle Wait IH];first exact (stamped _ _ Grant).
 have [Body Full]:=IH.
 have Non:(size (xs++packet::older)==0)=false by rewrite size_cat /= addnS.
 split;last exact (wait_step _ _ Full Idle).
 change (receipts (s::(xs++packet::older))=[::((packet,older),word packet)]).
 cbn [receipts]. unfold sampled. rewrite Non Full Idle Body. by case:(response s).
Qed.

End Receipt.
Definition audit:=(@numbered_births,@exact_history,@ownership,@stamped,@held_receipt).
Print Assumptions audit.
End QueueReceiptReplay.
