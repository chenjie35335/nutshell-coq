From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.

(* Model-free queue history. The Boolean controls must later be proved to
   be the actual internal push/pop signals, including bypass behavior. *)
Module QueueReceiptCore.
Record event (Payload:Type) := Event {
 normal:bool; enqueue:bool; dequeue:bool; payload:seq Payload
}.
Arguments Event {Payload} _ _ _ _.
Arguments normal {Payload} _.
Arguments enqueue {Payload} _.
Arguments dequeue {Payload} _.
Arguments payload {Payload} _.
Definition advance {Payload X:Type} (ev:event Payload) (value:X) (items:seq X) :=
 if normal ev then
  (if dequeue ev then behead items else items) ++
  (if enqueue ev then [::value] else [::])
 else [::].
Lemma map_advance {Payload X Y:Type} (f:X->Y) (ev:event Payload) value items:
 map f (advance ev value items) = advance ev (f value) (map f items).
Proof.
 unfold advance. case:(normal ev);last reflexivity. rewrite map_cat.
 have Tail:map f(behead items)=behead(map f items) by case:items.
 case:(dequeue ev);case:(enqueue ev);by rewrite /= ?Tail ?cats0.
Qed.
Lemma advance_forall {Payload X:Type} (P:X->Prop) (ev:event Payload) value items:
 List.Forall P items -> P value -> List.Forall P (advance ev value items).
Proof.
 move=>Old New. unfold advance. case:(normal ev);last constructor.
 apply List.Forall_app. split.
 - case:(dequeue ev);last exact Old. destruct items;first constructor. inversion Old;assumption.
 - case:(enqueue ev);last constructor. constructor;[exact New|constructor].
Qed.
Lemma advance_guarded_forall {Payload X:Type} (P:X->Prop) (ev:event Payload) value items:
 List.Forall P items ->
 (normal ev=true ->enqueue ev=true ->P value) ->
 List.Forall P (advance ev value items).
Proof.
 move=>Old New. unfold advance.
 case Normal:(normal ev);last constructor.
 apply List.Forall_app. split.
 - case:(dequeue ev);last exact Old. destruct items;first constructor. inversion Old;assumption.
 - case Enqueue:(enqueue ev);last constructor.
   constructor;[exact(New Normal Enqueue)|constructor].
Qed.
Definition erase {Label Data:Type} (records:seq (Label*Data)) := map fst records.
Definition data {Label Data:Type} (records:seq (Label*Data)) := map snd records.
Definition record_advance {Payload Label Data:Type} (ev:event Payload)
 (label:Label) (value:Data) (records:seq (Label*Data)) := advance ev (label,value) records.
Lemma erase_advance {Payload Label Data:Type} (ev:event Payload) label value (records:seq (Label*Data)):
 erase(record_advance ev label value records)=advance ev label(erase records).
Proof. unfold erase,record_advance. exact(map_advance fst ev(label,value)records). Qed.
Lemma data_advance {Payload Label Data:Type} (ev:event Payload) label value (records:seq (Label*Data)):
 data(record_advance ev label value records)=advance ev value(data records).
Proof. unfold data,record_advance. exact(map_advance snd ev(label,value)records). Qed.
Print Assumptions map_advance.
Print Assumptions advance_forall.
Print Assumptions advance_guarded_forall.
Print Assumptions erase_advance.
Print Assumptions data_advance.
End QueueReceiptCore.
