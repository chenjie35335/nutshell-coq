From Coq Require Import List.
Import ListNotations.

(* Build field facts without reducing or inverting concrete payload values. *)
Section FieldValues.
Context {Id Ty Word : Type} (read : Id -> Word).
Definition field_value (field : Id * (Ty * Word)) : Prop :=
 read (fst field) = snd (snd field).
Lemma field_values_cons id ty word fields :
 read id = word -> Forall field_value fields ->
 Forall field_value ((id,(ty,word)) :: fields).
Proof. intros Value Rest. constructor; assumption. Qed.
Lemma field_values_lookup fields id ty word :
 Forall field_value fields -> In (id,(ty,word)) fields -> read id = word.
Proof.
 intros Values Member.
 exact ((proj1 (Forall_forall field_value fields) Values) (id,(ty,word)) Member).
Qed.
End FieldValues.
Print Assumptions field_values_lookup.
