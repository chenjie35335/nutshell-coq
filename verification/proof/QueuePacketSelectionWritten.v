From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import QueuePacketWriteSemantics QueueRingSelectionAlgebra.
Module QueuePacketSelectionWritten.
Definition flag old which := match which with
 | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Keep=>old | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Zero=>false | QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input0|QueuePacketWriteSemantics.QueuePacketWriteSemantics.Input1=>true end.
Lemma test_word te store index position value :
 position < 4 -> value < 4 -> TE.vtyp index te=Fuint 2 -> Store.acc index store=from_nat 2 value ->
 LoCircuit.LoCircuit.value (QueuePacketMux.QueuePacketMux.test index position) store te=[::position == value].
Proof.
 move=> Position Value Typ Encoding.
 have Eval:=QueuePacketMux.QueuePacketMux.test_value (fun _ _ _ _=>[::]) LoFormalExpr.LoFormalExpr.Initial [::] (LoFormalExpr.LoFormalExpr.NodeBody index) [::]
 te store index position value Position Value Typ Encoding.
 change (LoFormalExpr.LoFormalExpr.formal_value (fun _ _ _ _=>[::]) LoFormalExpr.LoFormalExpr.Initial [::] (LoFormalExpr.LoFormalExpr.NodeBody index) (QueuePacketMux.QueuePacketMux.test index position) store te=Some [::position == value]) in Eval.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (QueuePacketMux.QueuePacketMux.test index position) (fun _ _ _ _=>[::]) LoFormalExpr.LoFormalExpr.Initial [::]
 (LoFormalExpr.LoFormalExpr.NodeBody index) store te Logic.eq_refl) in Eval.
 exact (Some_inj Eval).
Qed.
Theorem selection_flag te store head position v0 v1 wen reset old :
 head < 4 -> position < 4 ->
 TE.vtyp (3223%num) te=Fuint 2 -> TE.vtyp (2890%num) te=Fuint 2 ->
 Store.acc (3223%num) store=from_nat 2 head ->
 Store.acc (2890%num) store=from_nat 2 (Nat.modulo (head+1) 4) ->
 is_zero (Store.acc (2%num) store)=~~reset ->
 Store.acc (2225%num) store=[::wen] ->
 Store.acc (3002%num) store=[::0 < QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount v0 v1] ->
 Store.acc (2450%num) store=[::1 < QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount v0 v1] ->
 flag old (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store)=
 QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.written_next reset head (if wen then QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount v0 v1 else 0) (fun _=>old) position.
Proof.
 move=> Head Position T0 T1 H0 H1 Reset Wen E0 E1.
 have NextBound : Nat.modulo (head+1) 4 < 4.
 { apply/ltP. apply Nat.mod_upper_bound. discriminate. }
 have Test0:=test_word te store (3223%num) position head Position Head T0 H0.
 have Test1:=test_word te store (2890%num) position (Nat.modulo (head+1) 4) Position NextBound T1 H1.
 have Equal : flag old (QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position te store)=QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.selected_written reset head v0 v1 wen old position.
 { unfold QueuePacketWriteSemantics.QueuePacketWriteSemantics.select. rewrite Reset Wen E0 E1 Test0 Test1.
   unfold flag,QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.selected_written,QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.amount.
   destruct reset,wen,v0,v1;
   destruct (position == head); destruct (position == Nat.modulo (head+1) 4);
   destruct (is_zero (Store.acc (3334%num) store)); reflexivity. }
 rewrite Equal. exact (QueueRingSelectionAlgebra.QueueRingSelectionAlgebra.selection_written reset head v0 v1 wen old position Head Position).
Qed.
Print Assumptions test_word.
Print Assumptions selection_flag.
End QueuePacketSelectionWritten.
