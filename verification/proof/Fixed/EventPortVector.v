From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
Module EventPortVector.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
(* Each bit is independent. The OR for valid includes every bit; 10 and
   14 do not participate in either hardware priority encoder. *)
Record mask := Mask {
 b0:bool; b1:bool; b2:bool; b3:bool; b4:bool; b5:bool; b6:bool; b7:bool; b8:bool; b9:bool; b10:bool; b11:bool; b12:bool; b13:bool; b14:bool; b15:bool }.
Definition vector m := [::b0 m;b1 m;b2 m;b3 m;b4 m;b5 m;b6 m;b7 m;b8 m;b9 m;b10 m;b11 m;b12 m;b13 m;b14 m;b15 m].
Definition raised m := foldr orb false (vector m).
Definition cause m :=
 if b3 m then 3 else
 if b12 m then 12 else
 if b1 m then 1 else
 if b2 m then 2 else
 if b0 m then 0 else
 if b11 m then 11 else
 if b9 m then 9 else
 if b8 m then 8 else
 if b6 m then 6 else
 if b4 m then 4 else
 if b15 m then 15 else
 if b13 m then 13 else
 if b7 m then 7 else
 if b5 m then 5 else 0.
Ltac split_priority m :=
 case: (b3 m);first reflexivity;
 case: (b12 m);first reflexivity;
 case: (b1 m);first reflexivity;
 case: (b2 m);first reflexivity;
 case: (b0 m);first reflexivity;
 case: (b11 m);first reflexivity;
 case: (b9 m);first reflexivity;
 case: (b8 m);first reflexivity;
 case: (b6 m);first reflexivity;
 case: (b4 m);first reflexivity;
 case: (b15 m);first reflexivity;
 case: (b13 m);first reflexivity;
 case: (b7 m);first reflexivity;
 case: (b5 m);first reflexivity;reflexivity.
Definition positions := [::20807;
 20808;
 20809;
 20810;
 20811;
 20812;
 20813;
 20814;
 20815;
 20816;
 20817;
 20818;
 20819;
 20820;
 20821;
 20822;
 20823;
 20824;
 20825;
 20826;
 20827;
 20828;
 20829;
 20830;
 20831;
 20832;
 20833;
 20834;
 20835;
 20744;
 21564;
 21565;
 21566;
 21574;
 21575].
Definition all_nodes := [::lo_module_0_stmt_20807;
 lo_module_0_stmt_20808;
 lo_module_0_stmt_20809;
 lo_module_0_stmt_20810;
 lo_module_0_stmt_20811;
 lo_module_0_stmt_20812;
 lo_module_0_stmt_20813;
 lo_module_0_stmt_20814;
 lo_module_0_stmt_20815;
 lo_module_0_stmt_20816;
 lo_module_0_stmt_20817;
 lo_module_0_stmt_20818;
 lo_module_0_stmt_20819;
 lo_module_0_stmt_20820;
 lo_module_0_stmt_20821;
 lo_module_0_stmt_20822;
 lo_module_0_stmt_20823;
 lo_module_0_stmt_20824;
 lo_module_0_stmt_20825;
 lo_module_0_stmt_20826;
 lo_module_0_stmt_20827;
 lo_module_0_stmt_20828;
 lo_module_0_stmt_20829;
 lo_module_0_stmt_20830;
 lo_module_0_stmt_20831;
 lo_module_0_stmt_20832;
 lo_module_0_stmt_20833;
 lo_module_0_stmt_20834;
 lo_module_0_stmt_20835;
 lo_module_0_stmt_20744;
 lo_module_0_stmt_21564;
 lo_module_0_stmt_21565;
 lo_module_0_stmt_21566;
 lo_module_0_stmt_21574;
 lo_module_0_stmt_21575].
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma priority m : Store.acc 78466%num s=vector m ->
 TE.vtyp 77851%num te=Fuint 4 /\ Store.acc 77851%num s=from_nat 4 (cause m).
Proof.
 move=> Bits.
 have [T78479 V78479]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20808 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78479.
 have X5: is_zero (Store.acc 78491%num s)= ~~ b5 m.
 { rewrite V78479. change (is_zero [::b5 m]= ~~ b5 m). exact (is_zero_singleton _). }
 have [T78477 V78477]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20809 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78477. cbn [L.type_of_fexpr] in T78477,V78477.
 change (TE.vtyp 78489%num te=Fuint 3) in T78477.
 have [T78478 V78478]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20810 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78478.
 have X7: is_zero (Store.acc 78490%num s)= ~~ b7 m.
 { rewrite V78478. change (is_zero [::b7 m]= ~~ b7 m). exact (is_zero_singleton _). }
 have [T78475 V78475]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20811 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78475. cbn [L.type_of_fexpr] in T78475,V78475.
 rewrite T78477 in T78475,V78475.
 change (TE.vtyp 78487%num te=Fuint 3) in T78475.
 have [T78476 V78476]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20812 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78476.
 have X13: is_zero (Store.acc 78488%num s)= ~~ b13 m.
 { rewrite V78476. change (is_zero [::b13 m]= ~~ b13 m). exact (is_zero_singleton _). }
 have [T78473 V78473]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20813 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78473. cbn [L.type_of_fexpr] in T78473,V78473.
 rewrite T78475 in T78473,V78473.
 change (TE.vtyp 78485%num te=Fuint 4) in T78473.
 have [T78474 V78474]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20814 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78474.
 have X15: is_zero (Store.acc 78486%num s)= ~~ b15 m.
 { rewrite V78474. change (is_zero [::b15 m]= ~~ b15 m). exact (is_zero_singleton _). }
 have [T78471 V78471]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20815 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78471. cbn [L.type_of_fexpr] in T78471,V78471.
 rewrite T78473 in T78471,V78471.
 change (TE.vtyp 78483%num te=Fuint 4) in T78471.
 have [T78472 V78472]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20816 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78472.
 have X4: is_zero (Store.acc 78484%num s)= ~~ b4 m.
 { rewrite V78472. change (is_zero [::b4 m]= ~~ b4 m). exact (is_zero_singleton _). }
 have [T78469 V78469]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20817 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78469. cbn [L.type_of_fexpr] in T78469,V78469.
 rewrite T78471 in T78469,V78469.
 change (TE.vtyp 78481%num te=Fuint 4) in T78469.
 have [T78470 V78470]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20818 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78470.
 have X6: is_zero (Store.acc 78482%num s)= ~~ b6 m.
 { rewrite V78470. change (is_zero [::b6 m]= ~~ b6 m). exact (is_zero_singleton _). }
 have [T78467 V78467]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20819 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78467. cbn [L.type_of_fexpr] in T78467,V78467.
 rewrite T78469 in T78467,V78467.
 change (TE.vtyp 78479%num te=Fuint 4) in T78467.
 have [T78468 V78468]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20820 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78468.
 have X8: is_zero (Store.acc 78480%num s)= ~~ b8 m.
 { rewrite V78468. change (is_zero [::b8 m]= ~~ b8 m). exact (is_zero_singleton _). }
 have [T78465 V78465]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20821 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78465. cbn [L.type_of_fexpr] in T78465,V78465.
 rewrite T78467 in T78465,V78465.
 change (TE.vtyp 78477%num te=Fuint 4) in T78465.
 have [T78466 V78466]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20822 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78466.
 have X9: is_zero (Store.acc 78478%num s)= ~~ b9 m.
 { rewrite V78466. change (is_zero [::b9 m]= ~~ b9 m). exact (is_zero_singleton _). }
 have [T78463 V78463]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20823 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78463. cbn [L.type_of_fexpr] in T78463,V78463.
 rewrite T78465 in T78463,V78463.
 change (TE.vtyp 78475%num te=Fuint 4) in T78463.
 have [T78464 V78464]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20824 ltac:(do 17 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78464.
 have X11: is_zero (Store.acc 78476%num s)= ~~ b11 m.
 { rewrite V78464. change (is_zero [::b11 m]= ~~ b11 m). exact (is_zero_singleton _). }
 have [T78461 V78461]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20825 ltac:(do 18 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78461. cbn [L.type_of_fexpr] in T78461,V78461.
 rewrite T78463 in T78461,V78461.
 change (TE.vtyp 78473%num te=Fuint 4) in T78461.
 have [T78462 V78462]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20826 ltac:(do 19 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78462.
 have X0: is_zero (Store.acc 78474%num s)= ~~ b0 m.
 { rewrite V78462. change (is_zero [::b0 m]= ~~ b0 m). exact (is_zero_singleton _). }
 have [T78459 V78459]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20827 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78459. cbn [L.type_of_fexpr] in T78459,V78459.
 rewrite T78461 in T78459,V78459.
 change (TE.vtyp 78471%num te=Fuint 4) in T78459.
 have [T78460 V78460]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20828 ltac:(do 21 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78460.
 have X2: is_zero (Store.acc 78472%num s)= ~~ b2 m.
 { rewrite V78460. change (is_zero [::b2 m]= ~~ b2 m). exact (is_zero_singleton _). }
 have [T78457 V78457]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20829 ltac:(do 22 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78457. cbn [L.type_of_fexpr] in T78457,V78457.
 rewrite T78459 in T78457,V78457.
 change (TE.vtyp 78469%num te=Fuint 4) in T78457.
 have [T78458 V78458]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20830 ltac:(do 23 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78458.
 have X1: is_zero (Store.acc 78470%num s)= ~~ b1 m.
 { rewrite V78458. change (is_zero [::b1 m]= ~~ b1 m). exact (is_zero_singleton _). }
 have [T78455 V78455]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20831 ltac:(do 24 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78455. cbn [L.type_of_fexpr] in T78455,V78455.
 rewrite T78457 in T78455,V78455.
 change (TE.vtyp 78467%num te=Fuint 4) in T78455.
 have [T78456 V78456]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20832 ltac:(do 25 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78456.
 have X12: is_zero (Store.acc 78468%num s)= ~~ b12 m.
 { rewrite V78456. change (is_zero [::b12 m]= ~~ b12 m). exact (is_zero_singleton _). }
 have [T78452 V78452]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20833 ltac:(do 26 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78452. cbn [L.type_of_fexpr] in T78452,V78452.
 rewrite T78455 in T78452,V78452.
 change (TE.vtyp 78464%num te=Fuint 4) in T78452.
 have [T78453 V78453]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20834 ltac:(do 27 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V78453.
 have X3: is_zero (Store.acc 78465%num s)= ~~ b3 m.
 { rewrite V78453. change (is_zero [::b3 m]= ~~ b3 m). exact (is_zero_singleton _). }
 have [T77839 V77839]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20835 ltac:(do 28 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V77839. cbn [L.type_of_fexpr] in T77839,V77839.
 rewrite T78452 in T77839,V77839.
 change (TE.vtyp 77851%num te=Fuint 4) in T77839.
 split;first exact T77839.
 rewrite V77839 X3.
 rewrite V78452 X12.
 rewrite V78455 X1.
 rewrite V78457 X2.
 rewrite V78459 X0.
 rewrite V78461 X11.
 rewrite V78463 X9.
 rewrite V78465 X8.
 rewrite V78467 X6.
 rewrite V78469 X4.
 rewrite V78471 X15.
 rewrite V78473 X13.
 rewrite V78475 X7.
 rewrite V78477 X5.
 unfold cause. split_priority m.
Qed.
Lemma decode m :
 Store.acc 78466%num s=vector m -> Store.acc 75994%num s=[::true] -> Store.acc 77856%num s=[::false] ->
 (TE.vtyp 76624%num te=Fuint 1 /\ Store.acc 76624%num s=[::raised m]) /\
 (raised m -> Store.acc 76618%num s=from_nat 4 (cause m)).
Proof.
 move=> Bits Accepted Quiet. have [T77839 Priority]:=priority m Bits.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Wire _]]]]]:=EventPortCommit.EventPortCommit.bits1.
 have T75982:=wire snap _ _ Wire.
 have [T76924 V76924]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20807 ltac:(by left))) Logic.eq_refl.
 change (TE.vtyp 76936%num te=Fuint 1) in T76924.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref Bits in V76924.
 have Active : Store.acc 76936%num s=[::raised m].
 { rewrite V76924. change (C.fit (Fuint 1) [::raised m]=[::raised m]). by case: (raised m). }
 have [T77844 V77844]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20744 ltac:(do 29 right;by left))) Logic.eq_refl.
 change (TE.vtyp 77856%num te=Fuint 1) in T77844.
 have [T77846 V77846]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21564 ltac:(do 30 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V77846. cbn [L.type_of_fexpr] in T77846,V77846.
 rewrite T77844 T75982 in T77846,V77846. change (TE.vtyp 77858%num te=Fuint 1) in T77846.
 have [T77845 V77845]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21565 ltac:(do 31 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V77845. cbn [L.type_of_fexpr] in T77845,V77845.
 rewrite T76924 T75982 in T77845,V77845. change (TE.vtyp 77857%num te=Fuint 1) in T77845.
 have [T76612 V76612]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21566 ltac:(do 32 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V76612. cbn [L.type_of_fexpr] in T76612,V76612.
 rewrite T77846 T77845 in T76612,V76612. change (TE.vtyp 76624%num te=Fuint 1) in T76612.
 have [T77840 V77840]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21574 ltac:(do 33 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V77840. cbn [L.type_of_fexpr] in T77840,V77840.
 rewrite T76924 T75982 in T77840,V77840. change (TE.vtyp 77852%num te=Fuint 1) in T77840.
 have [T76606 V76606]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_21575 ltac:(do 34 right;by left))) Logic.eq_refl.
 rewrite value_mux value_literal !value_ref in V76606. cbn [L.type_of_fexpr] in T76606,V76606.
 rewrite T77839 in T76606,V76606. change (TE.vtyp 76618%num te=Fuint 4) in T76606.
 split.
 - split;first exact T76612. rewrite V76612 V77846 V77845 Active Accepted Quiet. by case:(raised m).
 - move=> R. rewrite V76606 Priority V77840 Accepted Active R.
   unfold cause. split_priority m.
Qed.
End Runtime.
End EventPortVector.
