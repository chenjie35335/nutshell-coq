From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var.
From NutProof Require Import IndexedCheckpoints.
From NutProof.checkpoints Require Import NutCoreSegment002.
Definition projected_todo_002_rest_0 : seq VarOrder.T := view_todo nut_segment_view_002.
Definition projected_todo_002_rest_1 := drop 128 projected_todo_002_rest_0.
Definition projected_todo_002_chunk_0 := Eval lazy in take 128 projected_todo_002_rest_0.
Lemma projected_todo_002_head_0 : take 128 projected_todo_002_rest_0=projected_todo_002_chunk_0.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_0 : projected_todo_002_rest_0=projected_todo_002_chunk_0++projected_todo_002_rest_1.
Proof. rewrite -projected_todo_002_head_0. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_0)). Qed.
Definition projected_todo_002_rest_2 := drop 128 projected_todo_002_rest_1.
Definition projected_todo_002_chunk_1 := Eval lazy in take 128 projected_todo_002_rest_1.
Lemma projected_todo_002_head_1 : take 128 projected_todo_002_rest_1=projected_todo_002_chunk_1.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_1 : projected_todo_002_rest_1=projected_todo_002_chunk_1++projected_todo_002_rest_2.
Proof. rewrite -projected_todo_002_head_1. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_1)). Qed.
Definition projected_todo_002_rest_3 := drop 128 projected_todo_002_rest_2.
Definition projected_todo_002_chunk_2 := Eval lazy in take 128 projected_todo_002_rest_2.
Lemma projected_todo_002_head_2 : take 128 projected_todo_002_rest_2=projected_todo_002_chunk_2.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_2 : projected_todo_002_rest_2=projected_todo_002_chunk_2++projected_todo_002_rest_3.
Proof. rewrite -projected_todo_002_head_2. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_2)). Qed.
Definition projected_todo_002_rest_4 := drop 128 projected_todo_002_rest_3.
Definition projected_todo_002_chunk_3 := Eval lazy in take 128 projected_todo_002_rest_3.
Lemma projected_todo_002_head_3 : take 128 projected_todo_002_rest_3=projected_todo_002_chunk_3.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_3 : projected_todo_002_rest_3=projected_todo_002_chunk_3++projected_todo_002_rest_4.
Proof. rewrite -projected_todo_002_head_3. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_3)). Qed.
Definition projected_todo_002_rest_5 := drop 128 projected_todo_002_rest_4.
Definition projected_todo_002_chunk_4 := Eval lazy in take 128 projected_todo_002_rest_4.
Lemma projected_todo_002_head_4 : take 128 projected_todo_002_rest_4=projected_todo_002_chunk_4.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_4 : projected_todo_002_rest_4=projected_todo_002_chunk_4++projected_todo_002_rest_5.
Proof. rewrite -projected_todo_002_head_4. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_4)). Qed.
Definition projected_todo_002_rest_6 := drop 128 projected_todo_002_rest_5.
Definition projected_todo_002_chunk_5 := Eval lazy in take 128 projected_todo_002_rest_5.
Lemma projected_todo_002_head_5 : take 128 projected_todo_002_rest_5=projected_todo_002_chunk_5.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_5 : projected_todo_002_rest_5=projected_todo_002_chunk_5++projected_todo_002_rest_6.
Proof. rewrite -projected_todo_002_head_5. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_5)). Qed.
Definition projected_todo_002_rest_7 := drop 128 projected_todo_002_rest_6.
Definition projected_todo_002_chunk_6 := Eval lazy in take 128 projected_todo_002_rest_6.
Lemma projected_todo_002_head_6 : take 128 projected_todo_002_rest_6=projected_todo_002_chunk_6.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_6 : projected_todo_002_rest_6=projected_todo_002_chunk_6++projected_todo_002_rest_7.
Proof. rewrite -projected_todo_002_head_6. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_6)). Qed.
Definition projected_todo_002_rest_8 := drop 128 projected_todo_002_rest_7.
Definition projected_todo_002_chunk_7 := Eval lazy in take 128 projected_todo_002_rest_7.
Lemma projected_todo_002_head_7 : take 128 projected_todo_002_rest_7=projected_todo_002_chunk_7.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_7 : projected_todo_002_rest_7=projected_todo_002_chunk_7++projected_todo_002_rest_8.
Proof. rewrite -projected_todo_002_head_7. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_7)). Qed.
Definition projected_todo_002_rest_9 := drop 128 projected_todo_002_rest_8.
Definition projected_todo_002_chunk_8 := Eval lazy in take 128 projected_todo_002_rest_8.
Lemma projected_todo_002_head_8 : take 128 projected_todo_002_rest_8=projected_todo_002_chunk_8.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_8 : projected_todo_002_rest_8=projected_todo_002_chunk_8++projected_todo_002_rest_9.
Proof. rewrite -projected_todo_002_head_8. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_8)). Qed.
Definition projected_todo_002_rest_10 := drop 128 projected_todo_002_rest_9.
Definition projected_todo_002_chunk_9 := Eval lazy in take 128 projected_todo_002_rest_9.
Lemma projected_todo_002_head_9 : take 128 projected_todo_002_rest_9=projected_todo_002_chunk_9.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_9 : projected_todo_002_rest_9=projected_todo_002_chunk_9++projected_todo_002_rest_10.
Proof. rewrite -projected_todo_002_head_9. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_9)). Qed.
Definition projected_todo_002_rest_11 := drop 128 projected_todo_002_rest_10.
Definition projected_todo_002_chunk_10 := Eval lazy in take 128 projected_todo_002_rest_10.
Lemma projected_todo_002_head_10 : take 128 projected_todo_002_rest_10=projected_todo_002_chunk_10.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_10 : projected_todo_002_rest_10=projected_todo_002_chunk_10++projected_todo_002_rest_11.
Proof. rewrite -projected_todo_002_head_10. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_10)). Qed.
Definition projected_todo_002_rest_12 := drop 128 projected_todo_002_rest_11.
Definition projected_todo_002_chunk_11 := Eval lazy in take 128 projected_todo_002_rest_11.
Lemma projected_todo_002_head_11 : take 128 projected_todo_002_rest_11=projected_todo_002_chunk_11.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_11 : projected_todo_002_rest_11=projected_todo_002_chunk_11++projected_todo_002_rest_12.
Proof. rewrite -projected_todo_002_head_11. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_11)). Qed.
Definition projected_todo_002_rest_13 := drop 128 projected_todo_002_rest_12.
Definition projected_todo_002_chunk_12 := Eval lazy in take 128 projected_todo_002_rest_12.
Lemma projected_todo_002_head_12 : take 128 projected_todo_002_rest_12=projected_todo_002_chunk_12.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_12 : projected_todo_002_rest_12=projected_todo_002_chunk_12++projected_todo_002_rest_13.
Proof. rewrite -projected_todo_002_head_12. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_12)). Qed.
Definition projected_todo_002_rest_14 := drop 128 projected_todo_002_rest_13.
Definition projected_todo_002_chunk_13 := Eval lazy in take 128 projected_todo_002_rest_13.
Lemma projected_todo_002_head_13 : take 128 projected_todo_002_rest_13=projected_todo_002_chunk_13.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_13 : projected_todo_002_rest_13=projected_todo_002_chunk_13++projected_todo_002_rest_14.
Proof. rewrite -projected_todo_002_head_13. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_13)). Qed.
Definition projected_todo_002_rest_15 := drop 128 projected_todo_002_rest_14.
Definition projected_todo_002_chunk_14 := Eval lazy in take 128 projected_todo_002_rest_14.
Lemma projected_todo_002_head_14 : take 128 projected_todo_002_rest_14=projected_todo_002_chunk_14.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_14 : projected_todo_002_rest_14=projected_todo_002_chunk_14++projected_todo_002_rest_15.
Proof. rewrite -projected_todo_002_head_14. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_14)). Qed.
Definition projected_todo_002_rest_16 := drop 128 projected_todo_002_rest_15.
Definition projected_todo_002_chunk_15 := Eval lazy in take 128 projected_todo_002_rest_15.
Lemma projected_todo_002_head_15 : take 128 projected_todo_002_rest_15=projected_todo_002_chunk_15.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_15 : projected_todo_002_rest_15=projected_todo_002_chunk_15++projected_todo_002_rest_16.
Proof. rewrite -projected_todo_002_head_15. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_15)). Qed.
Definition projected_todo_002_rest_17 := drop 128 projected_todo_002_rest_16.
Definition projected_todo_002_chunk_16 := Eval lazy in take 128 projected_todo_002_rest_16.
Lemma projected_todo_002_head_16 : take 128 projected_todo_002_rest_16=projected_todo_002_chunk_16.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_16 : projected_todo_002_rest_16=projected_todo_002_chunk_16++projected_todo_002_rest_17.
Proof. rewrite -projected_todo_002_head_16. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_16)). Qed.
Definition projected_todo_002_rest_18 := drop 128 projected_todo_002_rest_17.
Definition projected_todo_002_chunk_17 := Eval lazy in take 128 projected_todo_002_rest_17.
Lemma projected_todo_002_head_17 : take 128 projected_todo_002_rest_17=projected_todo_002_chunk_17.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_17 : projected_todo_002_rest_17=projected_todo_002_chunk_17++projected_todo_002_rest_18.
Proof. rewrite -projected_todo_002_head_17. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_17)). Qed.
Definition projected_todo_002_rest_19 := drop 128 projected_todo_002_rest_18.
Definition projected_todo_002_chunk_18 := Eval lazy in take 128 projected_todo_002_rest_18.
Lemma projected_todo_002_head_18 : take 128 projected_todo_002_rest_18=projected_todo_002_chunk_18.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_18 : projected_todo_002_rest_18=projected_todo_002_chunk_18++projected_todo_002_rest_19.
Proof. rewrite -projected_todo_002_head_18. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_18)). Qed.
Definition projected_todo_002_rest_20 := drop 128 projected_todo_002_rest_19.
Definition projected_todo_002_chunk_19 := Eval lazy in take 128 projected_todo_002_rest_19.
Lemma projected_todo_002_head_19 : take 128 projected_todo_002_rest_19=projected_todo_002_chunk_19.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_19 : projected_todo_002_rest_19=projected_todo_002_chunk_19++projected_todo_002_rest_20.
Proof. rewrite -projected_todo_002_head_19. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_19)). Qed.
Definition projected_todo_002_rest_21 := drop 128 projected_todo_002_rest_20.
Definition projected_todo_002_chunk_20 := Eval lazy in take 128 projected_todo_002_rest_20.
Lemma projected_todo_002_head_20 : take 128 projected_todo_002_rest_20=projected_todo_002_chunk_20.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_20 : projected_todo_002_rest_20=projected_todo_002_chunk_20++projected_todo_002_rest_21.
Proof. rewrite -projected_todo_002_head_20. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_20)). Qed.
Definition projected_todo_002_rest_22 := drop 128 projected_todo_002_rest_21.
Definition projected_todo_002_chunk_21 := Eval lazy in take 128 projected_todo_002_rest_21.
Lemma projected_todo_002_head_21 : take 128 projected_todo_002_rest_21=projected_todo_002_chunk_21.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_21 : projected_todo_002_rest_21=projected_todo_002_chunk_21++projected_todo_002_rest_22.
Proof. rewrite -projected_todo_002_head_21. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_21)). Qed.
Definition projected_todo_002_rest_23 := drop 128 projected_todo_002_rest_22.
Definition projected_todo_002_chunk_22 := Eval lazy in take 128 projected_todo_002_rest_22.
Lemma projected_todo_002_head_22 : take 128 projected_todo_002_rest_22=projected_todo_002_chunk_22.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_22 : projected_todo_002_rest_22=projected_todo_002_chunk_22++projected_todo_002_rest_23.
Proof. rewrite -projected_todo_002_head_22. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_22)). Qed.
Definition projected_todo_002_rest_24 := drop 128 projected_todo_002_rest_23.
Definition projected_todo_002_chunk_23 := Eval lazy in take 128 projected_todo_002_rest_23.
Lemma projected_todo_002_head_23 : take 128 projected_todo_002_rest_23=projected_todo_002_chunk_23.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_23 : projected_todo_002_rest_23=projected_todo_002_chunk_23++projected_todo_002_rest_24.
Proof. rewrite -projected_todo_002_head_23. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_23)). Qed.
Definition projected_todo_002_rest_25 := drop 128 projected_todo_002_rest_24.
Definition projected_todo_002_chunk_24 := Eval lazy in take 128 projected_todo_002_rest_24.
Lemma projected_todo_002_head_24 : take 128 projected_todo_002_rest_24=projected_todo_002_chunk_24.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_24 : projected_todo_002_rest_24=projected_todo_002_chunk_24++projected_todo_002_rest_25.
Proof. rewrite -projected_todo_002_head_24. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_24)). Qed.
Definition projected_todo_002_rest_26 := drop 128 projected_todo_002_rest_25.
Definition projected_todo_002_chunk_25 := Eval lazy in take 128 projected_todo_002_rest_25.
Lemma projected_todo_002_head_25 : take 128 projected_todo_002_rest_25=projected_todo_002_chunk_25.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_25 : projected_todo_002_rest_25=projected_todo_002_chunk_25++projected_todo_002_rest_26.
Proof. rewrite -projected_todo_002_head_25. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_25)). Qed.
Definition projected_todo_002_rest_27 := drop 128 projected_todo_002_rest_26.
Definition projected_todo_002_chunk_26 := Eval lazy in take 128 projected_todo_002_rest_26.
Lemma projected_todo_002_head_26 : take 128 projected_todo_002_rest_26=projected_todo_002_chunk_26.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_26 : projected_todo_002_rest_26=projected_todo_002_chunk_26++projected_todo_002_rest_27.
Proof. rewrite -projected_todo_002_head_26. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_26)). Qed.
Definition projected_todo_002_rest_28 := drop 128 projected_todo_002_rest_27.
Definition projected_todo_002_chunk_27 := Eval lazy in take 128 projected_todo_002_rest_27.
Lemma projected_todo_002_head_27 : take 128 projected_todo_002_rest_27=projected_todo_002_chunk_27.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_27 : projected_todo_002_rest_27=projected_todo_002_chunk_27++projected_todo_002_rest_28.
Proof. rewrite -projected_todo_002_head_27. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_27)). Qed.
Definition projected_todo_002_rest_29 := drop 128 projected_todo_002_rest_28.
Definition projected_todo_002_chunk_28 := Eval lazy in take 128 projected_todo_002_rest_28.
Lemma projected_todo_002_head_28 : take 128 projected_todo_002_rest_28=projected_todo_002_chunk_28.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_28 : projected_todo_002_rest_28=projected_todo_002_chunk_28++projected_todo_002_rest_29.
Proof. rewrite -projected_todo_002_head_28. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_28)). Qed.
Definition projected_todo_002_rest_30 := drop 128 projected_todo_002_rest_29.
Definition projected_todo_002_chunk_29 := Eval lazy in take 128 projected_todo_002_rest_29.
Lemma projected_todo_002_head_29 : take 128 projected_todo_002_rest_29=projected_todo_002_chunk_29.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_29 : projected_todo_002_rest_29=projected_todo_002_chunk_29++projected_todo_002_rest_30.
Proof. rewrite -projected_todo_002_head_29. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_29)). Qed.
Definition projected_todo_002_rest_31 := drop 128 projected_todo_002_rest_30.
Definition projected_todo_002_chunk_30 := Eval lazy in take 128 projected_todo_002_rest_30.
Lemma projected_todo_002_head_30 : take 128 projected_todo_002_rest_30=projected_todo_002_chunk_30.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_30 : projected_todo_002_rest_30=projected_todo_002_chunk_30++projected_todo_002_rest_31.
Proof. rewrite -projected_todo_002_head_30. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_30)). Qed.
Definition projected_todo_002_rest_32 := drop 128 projected_todo_002_rest_31.
Definition projected_todo_002_chunk_31 := Eval lazy in take 128 projected_todo_002_rest_31.
Lemma projected_todo_002_head_31 : take 128 projected_todo_002_rest_31=projected_todo_002_chunk_31.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_31 : projected_todo_002_rest_31=projected_todo_002_chunk_31++projected_todo_002_rest_32.
Proof. rewrite -projected_todo_002_head_31. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_31)). Qed.
Definition projected_todo_002_rest_33 := drop 128 projected_todo_002_rest_32.
Definition projected_todo_002_chunk_32 := Eval lazy in take 128 projected_todo_002_rest_32.
Lemma projected_todo_002_head_32 : take 128 projected_todo_002_rest_32=projected_todo_002_chunk_32.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_32 : projected_todo_002_rest_32=projected_todo_002_chunk_32++projected_todo_002_rest_33.
Proof. rewrite -projected_todo_002_head_32. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_32)). Qed.
Definition projected_todo_002_rest_34 := drop 128 projected_todo_002_rest_33.
Definition projected_todo_002_chunk_33 := Eval lazy in take 128 projected_todo_002_rest_33.
Lemma projected_todo_002_head_33 : take 128 projected_todo_002_rest_33=projected_todo_002_chunk_33.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_33 : projected_todo_002_rest_33=projected_todo_002_chunk_33++projected_todo_002_rest_34.
Proof. rewrite -projected_todo_002_head_33. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_33)). Qed.
Definition projected_todo_002_rest_35 := drop 128 projected_todo_002_rest_34.
Definition projected_todo_002_chunk_34 := Eval lazy in take 128 projected_todo_002_rest_34.
Lemma projected_todo_002_head_34 : take 128 projected_todo_002_rest_34=projected_todo_002_chunk_34.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_34 : projected_todo_002_rest_34=projected_todo_002_chunk_34++projected_todo_002_rest_35.
Proof. rewrite -projected_todo_002_head_34. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_34)). Qed.
Definition projected_todo_002_rest_36 := drop 128 projected_todo_002_rest_35.
Definition projected_todo_002_chunk_35 := Eval lazy in take 128 projected_todo_002_rest_35.
Lemma projected_todo_002_head_35 : take 128 projected_todo_002_rest_35=projected_todo_002_chunk_35.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_35 : projected_todo_002_rest_35=projected_todo_002_chunk_35++projected_todo_002_rest_36.
Proof. rewrite -projected_todo_002_head_35. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_35)). Qed.
Definition projected_todo_002_rest_37 := drop 128 projected_todo_002_rest_36.
Definition projected_todo_002_chunk_36 := Eval lazy in take 128 projected_todo_002_rest_36.
Lemma projected_todo_002_head_36 : take 128 projected_todo_002_rest_36=projected_todo_002_chunk_36.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_36 : projected_todo_002_rest_36=projected_todo_002_chunk_36++projected_todo_002_rest_37.
Proof. rewrite -projected_todo_002_head_36. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_36)). Qed.
Definition projected_todo_002_rest_38 := drop 128 projected_todo_002_rest_37.
Definition projected_todo_002_chunk_37 := Eval lazy in take 128 projected_todo_002_rest_37.
Lemma projected_todo_002_head_37 : take 128 projected_todo_002_rest_37=projected_todo_002_chunk_37.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_37 : projected_todo_002_rest_37=projected_todo_002_chunk_37++projected_todo_002_rest_38.
Proof. rewrite -projected_todo_002_head_37. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_37)). Qed.
Definition projected_todo_002_rest_39 := drop 128 projected_todo_002_rest_38.
Definition projected_todo_002_chunk_38 := Eval lazy in take 128 projected_todo_002_rest_38.
Lemma projected_todo_002_head_38 : take 128 projected_todo_002_rest_38=projected_todo_002_chunk_38.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_38 : projected_todo_002_rest_38=projected_todo_002_chunk_38++projected_todo_002_rest_39.
Proof. rewrite -projected_todo_002_head_38. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_38)). Qed.
Definition projected_todo_002_rest_40 := drop 128 projected_todo_002_rest_39.
Definition projected_todo_002_chunk_39 := Eval lazy in take 128 projected_todo_002_rest_39.
Lemma projected_todo_002_head_39 : take 128 projected_todo_002_rest_39=projected_todo_002_chunk_39.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_39 : projected_todo_002_rest_39=projected_todo_002_chunk_39++projected_todo_002_rest_40.
Proof. rewrite -projected_todo_002_head_39. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_39)). Qed.
Definition projected_todo_002_rest_41 := drop 128 projected_todo_002_rest_40.
Definition projected_todo_002_chunk_40 := Eval lazy in take 128 projected_todo_002_rest_40.
Lemma projected_todo_002_head_40 : take 128 projected_todo_002_rest_40=projected_todo_002_chunk_40.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_40 : projected_todo_002_rest_40=projected_todo_002_chunk_40++projected_todo_002_rest_41.
Proof. rewrite -projected_todo_002_head_40. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_40)). Qed.
Definition projected_todo_002_rest_42 := drop 128 projected_todo_002_rest_41.
Definition projected_todo_002_chunk_41 := Eval lazy in take 128 projected_todo_002_rest_41.
Lemma projected_todo_002_head_41 : take 128 projected_todo_002_rest_41=projected_todo_002_chunk_41.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_41 : projected_todo_002_rest_41=projected_todo_002_chunk_41++projected_todo_002_rest_42.
Proof. rewrite -projected_todo_002_head_41. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_41)). Qed.
Definition projected_todo_002_rest_43 := drop 128 projected_todo_002_rest_42.
Definition projected_todo_002_chunk_42 := Eval lazy in take 128 projected_todo_002_rest_42.
Lemma projected_todo_002_head_42 : take 128 projected_todo_002_rest_42=projected_todo_002_chunk_42.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_42 : projected_todo_002_rest_42=projected_todo_002_chunk_42++projected_todo_002_rest_43.
Proof. rewrite -projected_todo_002_head_42. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_42)). Qed.
Definition projected_todo_002_rest_44 := drop 128 projected_todo_002_rest_43.
Definition projected_todo_002_chunk_43 := Eval lazy in take 128 projected_todo_002_rest_43.
Lemma projected_todo_002_head_43 : take 128 projected_todo_002_rest_43=projected_todo_002_chunk_43.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_43 : projected_todo_002_rest_43=projected_todo_002_chunk_43++projected_todo_002_rest_44.
Proof. rewrite -projected_todo_002_head_43. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_43)). Qed.
Definition projected_todo_002_rest_45 := drop 128 projected_todo_002_rest_44.
Definition projected_todo_002_chunk_44 := Eval lazy in take 128 projected_todo_002_rest_44.
Lemma projected_todo_002_head_44 : take 128 projected_todo_002_rest_44=projected_todo_002_chunk_44.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_44 : projected_todo_002_rest_44=projected_todo_002_chunk_44++projected_todo_002_rest_45.
Proof. rewrite -projected_todo_002_head_44. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_44)). Qed.
Definition projected_todo_002_rest_46 := drop 128 projected_todo_002_rest_45.
Definition projected_todo_002_chunk_45 := Eval lazy in take 128 projected_todo_002_rest_45.
Lemma projected_todo_002_head_45 : take 128 projected_todo_002_rest_45=projected_todo_002_chunk_45.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_45 : projected_todo_002_rest_45=projected_todo_002_chunk_45++projected_todo_002_rest_46.
Proof. rewrite -projected_todo_002_head_45. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_45)). Qed.
Definition projected_todo_002_rest_47 := drop 128 projected_todo_002_rest_46.
Definition projected_todo_002_chunk_46 := Eval lazy in take 128 projected_todo_002_rest_46.
Lemma projected_todo_002_head_46 : take 128 projected_todo_002_rest_46=projected_todo_002_chunk_46.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_46 : projected_todo_002_rest_46=projected_todo_002_chunk_46++projected_todo_002_rest_47.
Proof. rewrite -projected_todo_002_head_46. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_46)). Qed.
Definition projected_todo_002_rest_48 := drop 128 projected_todo_002_rest_47.
Definition projected_todo_002_chunk_47 := Eval lazy in take 128 projected_todo_002_rest_47.
Lemma projected_todo_002_head_47 : take 128 projected_todo_002_rest_47=projected_todo_002_chunk_47.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_47 : projected_todo_002_rest_47=projected_todo_002_chunk_47++projected_todo_002_rest_48.
Proof. rewrite -projected_todo_002_head_47. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_47)). Qed.
Definition projected_todo_002_rest_49 := drop 128 projected_todo_002_rest_48.
Definition projected_todo_002_chunk_48 := Eval lazy in take 128 projected_todo_002_rest_48.
Lemma projected_todo_002_head_48 : take 128 projected_todo_002_rest_48=projected_todo_002_chunk_48.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_48 : projected_todo_002_rest_48=projected_todo_002_chunk_48++projected_todo_002_rest_49.
Proof. rewrite -projected_todo_002_head_48. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_48)). Qed.
Definition projected_todo_002_rest_50 := drop 128 projected_todo_002_rest_49.
Definition projected_todo_002_chunk_49 := Eval lazy in take 128 projected_todo_002_rest_49.
Lemma projected_todo_002_head_49 : take 128 projected_todo_002_rest_49=projected_todo_002_chunk_49.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_49 : projected_todo_002_rest_49=projected_todo_002_chunk_49++projected_todo_002_rest_50.
Proof. rewrite -projected_todo_002_head_49. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_49)). Qed.
Definition projected_todo_002_rest_51 := drop 128 projected_todo_002_rest_50.
Definition projected_todo_002_chunk_50 := Eval lazy in take 128 projected_todo_002_rest_50.
Lemma projected_todo_002_head_50 : take 128 projected_todo_002_rest_50=projected_todo_002_chunk_50.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_50 : projected_todo_002_rest_50=projected_todo_002_chunk_50++projected_todo_002_rest_51.
Proof. rewrite -projected_todo_002_head_50. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_50)). Qed.
Definition projected_todo_002_rest_52 := drop 128 projected_todo_002_rest_51.
Definition projected_todo_002_chunk_51 := Eval lazy in take 128 projected_todo_002_rest_51.
Lemma projected_todo_002_head_51 : take 128 projected_todo_002_rest_51=projected_todo_002_chunk_51.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_51 : projected_todo_002_rest_51=projected_todo_002_chunk_51++projected_todo_002_rest_52.
Proof. rewrite -projected_todo_002_head_51. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_51)). Qed.
Definition projected_todo_002_rest_53 := drop 128 projected_todo_002_rest_52.
Definition projected_todo_002_chunk_52 := Eval lazy in take 128 projected_todo_002_rest_52.
Lemma projected_todo_002_head_52 : take 128 projected_todo_002_rest_52=projected_todo_002_chunk_52.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_52 : projected_todo_002_rest_52=projected_todo_002_chunk_52++projected_todo_002_rest_53.
Proof. rewrite -projected_todo_002_head_52. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_52)). Qed.
Definition projected_todo_002_rest_54 := drop 128 projected_todo_002_rest_53.
Definition projected_todo_002_chunk_53 := Eval lazy in take 128 projected_todo_002_rest_53.
Lemma projected_todo_002_head_53 : take 128 projected_todo_002_rest_53=projected_todo_002_chunk_53.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_53 : projected_todo_002_rest_53=projected_todo_002_chunk_53++projected_todo_002_rest_54.
Proof. rewrite -projected_todo_002_head_53. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_53)). Qed.
Definition projected_todo_002_rest_55 := drop 128 projected_todo_002_rest_54.
Definition projected_todo_002_chunk_54 := Eval lazy in take 128 projected_todo_002_rest_54.
Lemma projected_todo_002_head_54 : take 128 projected_todo_002_rest_54=projected_todo_002_chunk_54.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_54 : projected_todo_002_rest_54=projected_todo_002_chunk_54++projected_todo_002_rest_55.
Proof. rewrite -projected_todo_002_head_54. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_54)). Qed.
Definition projected_todo_002_rest_56 := drop 128 projected_todo_002_rest_55.
Definition projected_todo_002_chunk_55 := Eval lazy in take 128 projected_todo_002_rest_55.
Lemma projected_todo_002_head_55 : take 128 projected_todo_002_rest_55=projected_todo_002_chunk_55.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_55 : projected_todo_002_rest_55=projected_todo_002_chunk_55++projected_todo_002_rest_56.
Proof. rewrite -projected_todo_002_head_55. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_55)). Qed.
Definition projected_todo_002_rest_57 := drop 128 projected_todo_002_rest_56.
Definition projected_todo_002_chunk_56 := Eval lazy in take 128 projected_todo_002_rest_56.
Lemma projected_todo_002_head_56 : take 128 projected_todo_002_rest_56=projected_todo_002_chunk_56.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_56 : projected_todo_002_rest_56=projected_todo_002_chunk_56++projected_todo_002_rest_57.
Proof. rewrite -projected_todo_002_head_56. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_56)). Qed.
Definition projected_todo_002_rest_58 := drop 128 projected_todo_002_rest_57.
Definition projected_todo_002_chunk_57 := Eval lazy in take 128 projected_todo_002_rest_57.
Lemma projected_todo_002_head_57 : take 128 projected_todo_002_rest_57=projected_todo_002_chunk_57.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_57 : projected_todo_002_rest_57=projected_todo_002_chunk_57++projected_todo_002_rest_58.
Proof. rewrite -projected_todo_002_head_57. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_57)). Qed.
Definition projected_todo_002_rest_59 := drop 128 projected_todo_002_rest_58.
Definition projected_todo_002_chunk_58 := Eval lazy in take 128 projected_todo_002_rest_58.
Lemma projected_todo_002_head_58 : take 128 projected_todo_002_rest_58=projected_todo_002_chunk_58.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_58 : projected_todo_002_rest_58=projected_todo_002_chunk_58++projected_todo_002_rest_59.
Proof. rewrite -projected_todo_002_head_58. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_58)). Qed.
Definition projected_todo_002_rest_60 := drop 128 projected_todo_002_rest_59.
Definition projected_todo_002_chunk_59 := Eval lazy in take 128 projected_todo_002_rest_59.
Lemma projected_todo_002_head_59 : take 128 projected_todo_002_rest_59=projected_todo_002_chunk_59.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_59 : projected_todo_002_rest_59=projected_todo_002_chunk_59++projected_todo_002_rest_60.
Proof. rewrite -projected_todo_002_head_59. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_59)). Qed.
Definition projected_todo_002_rest_61 := drop 128 projected_todo_002_rest_60.
Definition projected_todo_002_chunk_60 := Eval lazy in take 128 projected_todo_002_rest_60.
Lemma projected_todo_002_head_60 : take 128 projected_todo_002_rest_60=projected_todo_002_chunk_60.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_60 : projected_todo_002_rest_60=projected_todo_002_chunk_60++projected_todo_002_rest_61.
Proof. rewrite -projected_todo_002_head_60. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_60)). Qed.
Definition projected_todo_002_rest_62 := drop 128 projected_todo_002_rest_61.
Definition projected_todo_002_chunk_61 := Eval lazy in take 128 projected_todo_002_rest_61.
Lemma projected_todo_002_head_61 : take 128 projected_todo_002_rest_61=projected_todo_002_chunk_61.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_61 : projected_todo_002_rest_61=projected_todo_002_chunk_61++projected_todo_002_rest_62.
Proof. rewrite -projected_todo_002_head_61. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_61)). Qed.
Definition projected_todo_002_rest_63 := drop 128 projected_todo_002_rest_62.
Definition projected_todo_002_chunk_62 := Eval lazy in take 128 projected_todo_002_rest_62.
Lemma projected_todo_002_head_62 : take 128 projected_todo_002_rest_62=projected_todo_002_chunk_62.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_62 : projected_todo_002_rest_62=projected_todo_002_chunk_62++projected_todo_002_rest_63.
Proof. rewrite -projected_todo_002_head_62. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_62)). Qed.
Definition projected_todo_002_rest_64 := drop 128 projected_todo_002_rest_63.
Definition projected_todo_002_chunk_63 := Eval lazy in take 128 projected_todo_002_rest_63.
Lemma projected_todo_002_head_63 : take 128 projected_todo_002_rest_63=projected_todo_002_chunk_63.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_63 : projected_todo_002_rest_63=projected_todo_002_chunk_63++projected_todo_002_rest_64.
Proof. rewrite -projected_todo_002_head_63. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_63)). Qed.
Definition projected_todo_002_rest_65 := drop 128 projected_todo_002_rest_64.
Definition projected_todo_002_chunk_64 := Eval lazy in take 128 projected_todo_002_rest_64.
Lemma projected_todo_002_head_64 : take 128 projected_todo_002_rest_64=projected_todo_002_chunk_64.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_64 : projected_todo_002_rest_64=projected_todo_002_chunk_64++projected_todo_002_rest_65.
Proof. rewrite -projected_todo_002_head_64. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_64)). Qed.
Definition projected_todo_002_rest_66 := drop 128 projected_todo_002_rest_65.
Definition projected_todo_002_chunk_65 := Eval lazy in take 128 projected_todo_002_rest_65.
Lemma projected_todo_002_head_65 : take 128 projected_todo_002_rest_65=projected_todo_002_chunk_65.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_65 : projected_todo_002_rest_65=projected_todo_002_chunk_65++projected_todo_002_rest_66.
Proof. rewrite -projected_todo_002_head_65. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_65)). Qed.
Definition projected_todo_002_rest_67 := drop 128 projected_todo_002_rest_66.
Definition projected_todo_002_chunk_66 := Eval lazy in take 128 projected_todo_002_rest_66.
Lemma projected_todo_002_head_66 : take 128 projected_todo_002_rest_66=projected_todo_002_chunk_66.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_66 : projected_todo_002_rest_66=projected_todo_002_chunk_66++projected_todo_002_rest_67.
Proof. rewrite -projected_todo_002_head_66. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_66)). Qed.
Definition projected_todo_002_rest_68 := drop 128 projected_todo_002_rest_67.
Definition projected_todo_002_chunk_67 := Eval lazy in take 128 projected_todo_002_rest_67.
Lemma projected_todo_002_head_67 : take 128 projected_todo_002_rest_67=projected_todo_002_chunk_67.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_67 : projected_todo_002_rest_67=projected_todo_002_chunk_67++projected_todo_002_rest_68.
Proof. rewrite -projected_todo_002_head_67. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_67)). Qed.
Definition projected_todo_002_rest_69 := drop 128 projected_todo_002_rest_68.
Definition projected_todo_002_chunk_68 := Eval lazy in take 128 projected_todo_002_rest_68.
Lemma projected_todo_002_head_68 : take 128 projected_todo_002_rest_68=projected_todo_002_chunk_68.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_68 : projected_todo_002_rest_68=projected_todo_002_chunk_68++projected_todo_002_rest_69.
Proof. rewrite -projected_todo_002_head_68. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_68)). Qed.
Definition projected_todo_002_rest_70 := drop 128 projected_todo_002_rest_69.
Definition projected_todo_002_chunk_69 := Eval lazy in take 128 projected_todo_002_rest_69.
Lemma projected_todo_002_head_69 : take 128 projected_todo_002_rest_69=projected_todo_002_chunk_69.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_69 : projected_todo_002_rest_69=projected_todo_002_chunk_69++projected_todo_002_rest_70.
Proof. rewrite -projected_todo_002_head_69. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_69)). Qed.
Definition projected_todo_002_rest_71 := drop 128 projected_todo_002_rest_70.
Definition projected_todo_002_chunk_70 := Eval lazy in take 128 projected_todo_002_rest_70.
Lemma projected_todo_002_head_70 : take 128 projected_todo_002_rest_70=projected_todo_002_chunk_70.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_70 : projected_todo_002_rest_70=projected_todo_002_chunk_70++projected_todo_002_rest_71.
Proof. rewrite -projected_todo_002_head_70. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_70)). Qed.
Definition projected_todo_002_rest_72 := drop 128 projected_todo_002_rest_71.
Definition projected_todo_002_chunk_71 := Eval lazy in take 128 projected_todo_002_rest_71.
Lemma projected_todo_002_head_71 : take 128 projected_todo_002_rest_71=projected_todo_002_chunk_71.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_71 : projected_todo_002_rest_71=projected_todo_002_chunk_71++projected_todo_002_rest_72.
Proof. rewrite -projected_todo_002_head_71. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_71)). Qed.
Definition projected_todo_002_rest_73 := drop 128 projected_todo_002_rest_72.
Definition projected_todo_002_chunk_72 := Eval lazy in take 128 projected_todo_002_rest_72.
Lemma projected_todo_002_head_72 : take 128 projected_todo_002_rest_72=projected_todo_002_chunk_72.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_72 : projected_todo_002_rest_72=projected_todo_002_chunk_72++projected_todo_002_rest_73.
Proof. rewrite -projected_todo_002_head_72. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_72)). Qed.
Definition projected_todo_002_rest_74 := drop 128 projected_todo_002_rest_73.
Definition projected_todo_002_chunk_73 := Eval lazy in take 128 projected_todo_002_rest_73.
Lemma projected_todo_002_head_73 : take 128 projected_todo_002_rest_73=projected_todo_002_chunk_73.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_73 : projected_todo_002_rest_73=projected_todo_002_chunk_73++projected_todo_002_rest_74.
Proof. rewrite -projected_todo_002_head_73. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_73)). Qed.
Definition projected_todo_002_rest_75 := drop 128 projected_todo_002_rest_74.
Definition projected_todo_002_chunk_74 := Eval lazy in take 128 projected_todo_002_rest_74.
Lemma projected_todo_002_head_74 : take 128 projected_todo_002_rest_74=projected_todo_002_chunk_74.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_74 : projected_todo_002_rest_74=projected_todo_002_chunk_74++projected_todo_002_rest_75.
Proof. rewrite -projected_todo_002_head_74. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_74)). Qed.
Definition projected_todo_002_rest_76 := drop 128 projected_todo_002_rest_75.
Definition projected_todo_002_chunk_75 := Eval lazy in take 128 projected_todo_002_rest_75.
Lemma projected_todo_002_head_75 : take 128 projected_todo_002_rest_75=projected_todo_002_chunk_75.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_75 : projected_todo_002_rest_75=projected_todo_002_chunk_75++projected_todo_002_rest_76.
Proof. rewrite -projected_todo_002_head_75. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_75)). Qed.
Definition projected_todo_002_rest_77 := drop 128 projected_todo_002_rest_76.
Definition projected_todo_002_chunk_76 := Eval lazy in take 128 projected_todo_002_rest_76.
Lemma projected_todo_002_head_76 : take 128 projected_todo_002_rest_76=projected_todo_002_chunk_76.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_76 : projected_todo_002_rest_76=projected_todo_002_chunk_76++projected_todo_002_rest_77.
Proof. rewrite -projected_todo_002_head_76. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_76)). Qed.
Definition projected_todo_002_rest_78 := drop 128 projected_todo_002_rest_77.
Definition projected_todo_002_chunk_77 := Eval lazy in take 128 projected_todo_002_rest_77.
Lemma projected_todo_002_head_77 : take 128 projected_todo_002_rest_77=projected_todo_002_chunk_77.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_77 : projected_todo_002_rest_77=projected_todo_002_chunk_77++projected_todo_002_rest_78.
Proof. rewrite -projected_todo_002_head_77. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_77)). Qed.
Definition projected_todo_002_rest_79 := drop 128 projected_todo_002_rest_78.
Definition projected_todo_002_chunk_78 := Eval lazy in take 128 projected_todo_002_rest_78.
Lemma projected_todo_002_head_78 : take 128 projected_todo_002_rest_78=projected_todo_002_chunk_78.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_78 : projected_todo_002_rest_78=projected_todo_002_chunk_78++projected_todo_002_rest_79.
Proof. rewrite -projected_todo_002_head_78. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_78)). Qed.
Definition projected_todo_002_rest_80 := drop 128 projected_todo_002_rest_79.
Definition projected_todo_002_chunk_79 := Eval lazy in take 128 projected_todo_002_rest_79.
Lemma projected_todo_002_head_79 : take 128 projected_todo_002_rest_79=projected_todo_002_chunk_79.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_79 : projected_todo_002_rest_79=projected_todo_002_chunk_79++projected_todo_002_rest_80.
Proof. rewrite -projected_todo_002_head_79. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_79)). Qed.
Definition projected_todo_002_rest_81 := drop 128 projected_todo_002_rest_80.
Definition projected_todo_002_chunk_80 := Eval lazy in take 128 projected_todo_002_rest_80.
Lemma projected_todo_002_head_80 : take 128 projected_todo_002_rest_80=projected_todo_002_chunk_80.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_80 : projected_todo_002_rest_80=projected_todo_002_chunk_80++projected_todo_002_rest_81.
Proof. rewrite -projected_todo_002_head_80. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_80)). Qed.
Definition projected_todo_002_rest_82 := drop 128 projected_todo_002_rest_81.
Definition projected_todo_002_chunk_81 := Eval lazy in take 128 projected_todo_002_rest_81.
Lemma projected_todo_002_head_81 : take 128 projected_todo_002_rest_81=projected_todo_002_chunk_81.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_81 : projected_todo_002_rest_81=projected_todo_002_chunk_81++projected_todo_002_rest_82.
Proof. rewrite -projected_todo_002_head_81. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_81)). Qed.
Definition projected_todo_002_rest_83 := drop 128 projected_todo_002_rest_82.
Definition projected_todo_002_chunk_82 := Eval lazy in take 128 projected_todo_002_rest_82.
Lemma projected_todo_002_head_82 : take 128 projected_todo_002_rest_82=projected_todo_002_chunk_82.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_82 : projected_todo_002_rest_82=projected_todo_002_chunk_82++projected_todo_002_rest_83.
Proof. rewrite -projected_todo_002_head_82. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_82)). Qed.
Definition projected_todo_002_rest_84 := drop 128 projected_todo_002_rest_83.
Definition projected_todo_002_chunk_83 := Eval lazy in take 128 projected_todo_002_rest_83.
Lemma projected_todo_002_head_83 : take 128 projected_todo_002_rest_83=projected_todo_002_chunk_83.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_83 : projected_todo_002_rest_83=projected_todo_002_chunk_83++projected_todo_002_rest_84.
Proof. rewrite -projected_todo_002_head_83. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_83)). Qed.
Definition projected_todo_002_rest_85 := drop 128 projected_todo_002_rest_84.
Definition projected_todo_002_chunk_84 := Eval lazy in take 128 projected_todo_002_rest_84.
Lemma projected_todo_002_head_84 : take 128 projected_todo_002_rest_84=projected_todo_002_chunk_84.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_84 : projected_todo_002_rest_84=projected_todo_002_chunk_84++projected_todo_002_rest_85.
Proof. rewrite -projected_todo_002_head_84. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_84)). Qed.
Definition projected_todo_002_rest_86 := drop 128 projected_todo_002_rest_85.
Definition projected_todo_002_chunk_85 := Eval lazy in take 128 projected_todo_002_rest_85.
Lemma projected_todo_002_head_85 : take 128 projected_todo_002_rest_85=projected_todo_002_chunk_85.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_85 : projected_todo_002_rest_85=projected_todo_002_chunk_85++projected_todo_002_rest_86.
Proof. rewrite -projected_todo_002_head_85. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_85)). Qed.
Definition projected_todo_002_rest_87 := drop 128 projected_todo_002_rest_86.
Definition projected_todo_002_chunk_86 := Eval lazy in take 128 projected_todo_002_rest_86.
Lemma projected_todo_002_head_86 : take 128 projected_todo_002_rest_86=projected_todo_002_chunk_86.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_86 : projected_todo_002_rest_86=projected_todo_002_chunk_86++projected_todo_002_rest_87.
Proof. rewrite -projected_todo_002_head_86. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_86)). Qed.
Definition projected_todo_002_rest_88 := drop 128 projected_todo_002_rest_87.
Definition projected_todo_002_chunk_87 := Eval lazy in take 128 projected_todo_002_rest_87.
Lemma projected_todo_002_head_87 : take 128 projected_todo_002_rest_87=projected_todo_002_chunk_87.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_87 : projected_todo_002_rest_87=projected_todo_002_chunk_87++projected_todo_002_rest_88.
Proof. rewrite -projected_todo_002_head_87. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_87)). Qed.
Definition projected_todo_002_rest_89 := drop 128 projected_todo_002_rest_88.
Definition projected_todo_002_chunk_88 := Eval lazy in take 128 projected_todo_002_rest_88.
Lemma projected_todo_002_head_88 : take 128 projected_todo_002_rest_88=projected_todo_002_chunk_88.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_88 : projected_todo_002_rest_88=projected_todo_002_chunk_88++projected_todo_002_rest_89.
Proof. rewrite -projected_todo_002_head_88. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_88)). Qed.
Definition projected_todo_002_rest_90 := drop 128 projected_todo_002_rest_89.
Definition projected_todo_002_chunk_89 := Eval lazy in take 128 projected_todo_002_rest_89.
Lemma projected_todo_002_head_89 : take 128 projected_todo_002_rest_89=projected_todo_002_chunk_89.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_89 : projected_todo_002_rest_89=projected_todo_002_chunk_89++projected_todo_002_rest_90.
Proof. rewrite -projected_todo_002_head_89. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_89)). Qed.
Definition projected_todo_002_rest_91 := drop 128 projected_todo_002_rest_90.
Definition projected_todo_002_chunk_90 := Eval lazy in take 128 projected_todo_002_rest_90.
Lemma projected_todo_002_head_90 : take 128 projected_todo_002_rest_90=projected_todo_002_chunk_90.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_90 : projected_todo_002_rest_90=projected_todo_002_chunk_90++projected_todo_002_rest_91.
Proof. rewrite -projected_todo_002_head_90. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_90)). Qed.
Definition projected_todo_002_rest_92 := drop 128 projected_todo_002_rest_91.
Definition projected_todo_002_chunk_91 := Eval lazy in take 128 projected_todo_002_rest_91.
Lemma projected_todo_002_head_91 : take 128 projected_todo_002_rest_91=projected_todo_002_chunk_91.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_91 : projected_todo_002_rest_91=projected_todo_002_chunk_91++projected_todo_002_rest_92.
Proof. rewrite -projected_todo_002_head_91. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_91)). Qed.
Definition projected_todo_002_rest_93 := drop 128 projected_todo_002_rest_92.
Definition projected_todo_002_chunk_92 := Eval lazy in take 128 projected_todo_002_rest_92.
Lemma projected_todo_002_head_92 : take 128 projected_todo_002_rest_92=projected_todo_002_chunk_92.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_92 : projected_todo_002_rest_92=projected_todo_002_chunk_92++projected_todo_002_rest_93.
Proof. rewrite -projected_todo_002_head_92. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_92)). Qed.
Definition projected_todo_002_rest_94 := drop 128 projected_todo_002_rest_93.
Definition projected_todo_002_chunk_93 := Eval lazy in take 128 projected_todo_002_rest_93.
Lemma projected_todo_002_head_93 : take 128 projected_todo_002_rest_93=projected_todo_002_chunk_93.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_93 : projected_todo_002_rest_93=projected_todo_002_chunk_93++projected_todo_002_rest_94.
Proof. rewrite -projected_todo_002_head_93. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_93)). Qed.
Definition projected_todo_002_rest_95 := drop 128 projected_todo_002_rest_94.
Definition projected_todo_002_chunk_94 := Eval lazy in take 128 projected_todo_002_rest_94.
Lemma projected_todo_002_head_94 : take 128 projected_todo_002_rest_94=projected_todo_002_chunk_94.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_94 : projected_todo_002_rest_94=projected_todo_002_chunk_94++projected_todo_002_rest_95.
Proof. rewrite -projected_todo_002_head_94. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_94)). Qed.
Definition projected_todo_002_rest_96 := drop 128 projected_todo_002_rest_95.
Definition projected_todo_002_chunk_95 := Eval lazy in take 128 projected_todo_002_rest_95.
Lemma projected_todo_002_head_95 : take 128 projected_todo_002_rest_95=projected_todo_002_chunk_95.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_95 : projected_todo_002_rest_95=projected_todo_002_chunk_95++projected_todo_002_rest_96.
Proof. rewrite -projected_todo_002_head_95. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_95)). Qed.
Definition projected_todo_002_rest_97 := drop 128 projected_todo_002_rest_96.
Definition projected_todo_002_chunk_96 := Eval lazy in take 128 projected_todo_002_rest_96.
Lemma projected_todo_002_head_96 : take 128 projected_todo_002_rest_96=projected_todo_002_chunk_96.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_96 : projected_todo_002_rest_96=projected_todo_002_chunk_96++projected_todo_002_rest_97.
Proof. rewrite -projected_todo_002_head_96. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_96)). Qed.
Definition projected_todo_002_rest_98 := drop 128 projected_todo_002_rest_97.
Definition projected_todo_002_chunk_97 := Eval lazy in take 128 projected_todo_002_rest_97.
Lemma projected_todo_002_head_97 : take 128 projected_todo_002_rest_97=projected_todo_002_chunk_97.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_97 : projected_todo_002_rest_97=projected_todo_002_chunk_97++projected_todo_002_rest_98.
Proof. rewrite -projected_todo_002_head_97. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_97)). Qed.
Definition projected_todo_002_rest_99 := drop 128 projected_todo_002_rest_98.
Definition projected_todo_002_chunk_98 := Eval lazy in take 128 projected_todo_002_rest_98.
Lemma projected_todo_002_head_98 : take 128 projected_todo_002_rest_98=projected_todo_002_chunk_98.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_98 : projected_todo_002_rest_98=projected_todo_002_chunk_98++projected_todo_002_rest_99.
Proof. rewrite -projected_todo_002_head_98. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_98)). Qed.
Definition projected_todo_002_rest_100 := drop 128 projected_todo_002_rest_99.
Definition projected_todo_002_chunk_99 := Eval lazy in take 128 projected_todo_002_rest_99.
Lemma projected_todo_002_head_99 : take 128 projected_todo_002_rest_99=projected_todo_002_chunk_99.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_99 : projected_todo_002_rest_99=projected_todo_002_chunk_99++projected_todo_002_rest_100.
Proof. rewrite -projected_todo_002_head_99. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_99)). Qed.
Definition projected_todo_002_rest_101 := drop 128 projected_todo_002_rest_100.
Definition projected_todo_002_chunk_100 := Eval lazy in take 128 projected_todo_002_rest_100.
Lemma projected_todo_002_head_100 : take 128 projected_todo_002_rest_100=projected_todo_002_chunk_100.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_100 : projected_todo_002_rest_100=projected_todo_002_chunk_100++projected_todo_002_rest_101.
Proof. rewrite -projected_todo_002_head_100. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_100)). Qed.
Definition projected_todo_002_rest_102 := drop 128 projected_todo_002_rest_101.
Definition projected_todo_002_chunk_101 := Eval lazy in take 128 projected_todo_002_rest_101.
Lemma projected_todo_002_head_101 : take 128 projected_todo_002_rest_101=projected_todo_002_chunk_101.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_101 : projected_todo_002_rest_101=projected_todo_002_chunk_101++projected_todo_002_rest_102.
Proof. rewrite -projected_todo_002_head_101. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_101)). Qed.
Definition projected_todo_002_rest_103 := drop 128 projected_todo_002_rest_102.
Definition projected_todo_002_chunk_102 := Eval lazy in take 128 projected_todo_002_rest_102.
Lemma projected_todo_002_head_102 : take 128 projected_todo_002_rest_102=projected_todo_002_chunk_102.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_102 : projected_todo_002_rest_102=projected_todo_002_chunk_102++projected_todo_002_rest_103.
Proof. rewrite -projected_todo_002_head_102. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_102)). Qed.
Definition projected_todo_002_rest_104 := drop 128 projected_todo_002_rest_103.
Definition projected_todo_002_chunk_103 := Eval lazy in take 128 projected_todo_002_rest_103.
Lemma projected_todo_002_head_103 : take 128 projected_todo_002_rest_103=projected_todo_002_chunk_103.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_103 : projected_todo_002_rest_103=projected_todo_002_chunk_103++projected_todo_002_rest_104.
Proof. rewrite -projected_todo_002_head_103. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_103)). Qed.
Definition projected_todo_002_rest_105 := drop 128 projected_todo_002_rest_104.
Definition projected_todo_002_chunk_104 := Eval lazy in take 128 projected_todo_002_rest_104.
Lemma projected_todo_002_head_104 : take 128 projected_todo_002_rest_104=projected_todo_002_chunk_104.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_104 : projected_todo_002_rest_104=projected_todo_002_chunk_104++projected_todo_002_rest_105.
Proof. rewrite -projected_todo_002_head_104. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_104)). Qed.
Definition projected_todo_002_rest_106 := drop 128 projected_todo_002_rest_105.
Definition projected_todo_002_chunk_105 := Eval lazy in take 128 projected_todo_002_rest_105.
Lemma projected_todo_002_head_105 : take 128 projected_todo_002_rest_105=projected_todo_002_chunk_105.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_105 : projected_todo_002_rest_105=projected_todo_002_chunk_105++projected_todo_002_rest_106.
Proof. rewrite -projected_todo_002_head_105. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_105)). Qed.
Definition projected_todo_002_rest_107 := drop 128 projected_todo_002_rest_106.
Definition projected_todo_002_chunk_106 := Eval lazy in take 128 projected_todo_002_rest_106.
Lemma projected_todo_002_head_106 : take 128 projected_todo_002_rest_106=projected_todo_002_chunk_106.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_106 : projected_todo_002_rest_106=projected_todo_002_chunk_106++projected_todo_002_rest_107.
Proof. rewrite -projected_todo_002_head_106. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_106)). Qed.
Definition projected_todo_002_rest_108 := drop 128 projected_todo_002_rest_107.
Definition projected_todo_002_chunk_107 := Eval lazy in take 128 projected_todo_002_rest_107.
Lemma projected_todo_002_head_107 : take 128 projected_todo_002_rest_107=projected_todo_002_chunk_107.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_107 : projected_todo_002_rest_107=projected_todo_002_chunk_107++projected_todo_002_rest_108.
Proof. rewrite -projected_todo_002_head_107. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_107)). Qed.
Definition projected_todo_002_rest_109 := drop 128 projected_todo_002_rest_108.
Definition projected_todo_002_chunk_108 := Eval lazy in take 128 projected_todo_002_rest_108.
Lemma projected_todo_002_head_108 : take 128 projected_todo_002_rest_108=projected_todo_002_chunk_108.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_108 : projected_todo_002_rest_108=projected_todo_002_chunk_108++projected_todo_002_rest_109.
Proof. rewrite -projected_todo_002_head_108. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_108)). Qed.
Definition projected_todo_002_rest_110 := drop 128 projected_todo_002_rest_109.
Definition projected_todo_002_chunk_109 := Eval lazy in take 128 projected_todo_002_rest_109.
Lemma projected_todo_002_head_109 : take 128 projected_todo_002_rest_109=projected_todo_002_chunk_109.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_109 : projected_todo_002_rest_109=projected_todo_002_chunk_109++projected_todo_002_rest_110.
Proof. rewrite -projected_todo_002_head_109. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_109)). Qed.
Definition projected_todo_002_rest_111 := drop 128 projected_todo_002_rest_110.
Definition projected_todo_002_chunk_110 := Eval lazy in take 128 projected_todo_002_rest_110.
Lemma projected_todo_002_head_110 : take 128 projected_todo_002_rest_110=projected_todo_002_chunk_110.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_110 : projected_todo_002_rest_110=projected_todo_002_chunk_110++projected_todo_002_rest_111.
Proof. rewrite -projected_todo_002_head_110. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_110)). Qed.
Definition projected_todo_002_rest_112 := drop 128 projected_todo_002_rest_111.
Definition projected_todo_002_chunk_111 := Eval lazy in take 128 projected_todo_002_rest_111.
Lemma projected_todo_002_head_111 : take 128 projected_todo_002_rest_111=projected_todo_002_chunk_111.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_111 : projected_todo_002_rest_111=projected_todo_002_chunk_111++projected_todo_002_rest_112.
Proof. rewrite -projected_todo_002_head_111. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_111)). Qed.
Definition projected_todo_002_rest_113 := drop 128 projected_todo_002_rest_112.
Definition projected_todo_002_chunk_112 := Eval lazy in take 128 projected_todo_002_rest_112.
Lemma projected_todo_002_head_112 : take 128 projected_todo_002_rest_112=projected_todo_002_chunk_112.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_112 : projected_todo_002_rest_112=projected_todo_002_chunk_112++projected_todo_002_rest_113.
Proof. rewrite -projected_todo_002_head_112. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_112)). Qed.
Definition projected_todo_002_rest_114 := drop 128 projected_todo_002_rest_113.
Definition projected_todo_002_chunk_113 := Eval lazy in take 128 projected_todo_002_rest_113.
Lemma projected_todo_002_head_113 : take 128 projected_todo_002_rest_113=projected_todo_002_chunk_113.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_113 : projected_todo_002_rest_113=projected_todo_002_chunk_113++projected_todo_002_rest_114.
Proof. rewrite -projected_todo_002_head_113. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_113)). Qed.
Definition projected_todo_002_rest_115 := drop 128 projected_todo_002_rest_114.
Definition projected_todo_002_chunk_114 := Eval lazy in take 128 projected_todo_002_rest_114.
Lemma projected_todo_002_head_114 : take 128 projected_todo_002_rest_114=projected_todo_002_chunk_114.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_114 : projected_todo_002_rest_114=projected_todo_002_chunk_114++projected_todo_002_rest_115.
Proof. rewrite -projected_todo_002_head_114. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_114)). Qed.
Definition projected_todo_002_rest_116 := drop 128 projected_todo_002_rest_115.
Definition projected_todo_002_chunk_115 := Eval lazy in take 128 projected_todo_002_rest_115.
Lemma projected_todo_002_head_115 : take 128 projected_todo_002_rest_115=projected_todo_002_chunk_115.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_115 : projected_todo_002_rest_115=projected_todo_002_chunk_115++projected_todo_002_rest_116.
Proof. rewrite -projected_todo_002_head_115. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_115)). Qed.
Definition projected_todo_002_rest_117 := drop 128 projected_todo_002_rest_116.
Definition projected_todo_002_chunk_116 := Eval lazy in take 128 projected_todo_002_rest_116.
Lemma projected_todo_002_head_116 : take 128 projected_todo_002_rest_116=projected_todo_002_chunk_116.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_116 : projected_todo_002_rest_116=projected_todo_002_chunk_116++projected_todo_002_rest_117.
Proof. rewrite -projected_todo_002_head_116. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_116)). Qed.
Definition projected_todo_002_rest_118 := drop 128 projected_todo_002_rest_117.
Definition projected_todo_002_chunk_117 := Eval lazy in take 128 projected_todo_002_rest_117.
Lemma projected_todo_002_head_117 : take 128 projected_todo_002_rest_117=projected_todo_002_chunk_117.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_117 : projected_todo_002_rest_117=projected_todo_002_chunk_117++projected_todo_002_rest_118.
Proof. rewrite -projected_todo_002_head_117. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_117)). Qed.
Definition projected_todo_002_rest_119 := drop 128 projected_todo_002_rest_118.
Definition projected_todo_002_chunk_118 := Eval lazy in take 128 projected_todo_002_rest_118.
Lemma projected_todo_002_head_118 : take 128 projected_todo_002_rest_118=projected_todo_002_chunk_118.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_118 : projected_todo_002_rest_118=projected_todo_002_chunk_118++projected_todo_002_rest_119.
Proof. rewrite -projected_todo_002_head_118. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_118)). Qed.
Definition projected_todo_002_rest_120 := drop 128 projected_todo_002_rest_119.
Definition projected_todo_002_chunk_119 := Eval lazy in take 128 projected_todo_002_rest_119.
Lemma projected_todo_002_head_119 : take 128 projected_todo_002_rest_119=projected_todo_002_chunk_119.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_119 : projected_todo_002_rest_119=projected_todo_002_chunk_119++projected_todo_002_rest_120.
Proof. rewrite -projected_todo_002_head_119. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_119)). Qed.
Definition projected_todo_002_rest_121 := drop 128 projected_todo_002_rest_120.
Definition projected_todo_002_chunk_120 := Eval lazy in take 128 projected_todo_002_rest_120.
Lemma projected_todo_002_head_120 : take 128 projected_todo_002_rest_120=projected_todo_002_chunk_120.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_120 : projected_todo_002_rest_120=projected_todo_002_chunk_120++projected_todo_002_rest_121.
Proof. rewrite -projected_todo_002_head_120. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_120)). Qed.
Definition projected_todo_002_rest_122 := drop 128 projected_todo_002_rest_121.
Definition projected_todo_002_chunk_121 := Eval lazy in take 128 projected_todo_002_rest_121.
Lemma projected_todo_002_head_121 : take 128 projected_todo_002_rest_121=projected_todo_002_chunk_121.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_121 : projected_todo_002_rest_121=projected_todo_002_chunk_121++projected_todo_002_rest_122.
Proof. rewrite -projected_todo_002_head_121. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_121)). Qed.
Definition projected_todo_002_rest_123 := drop 128 projected_todo_002_rest_122.
Definition projected_todo_002_chunk_122 := Eval lazy in take 128 projected_todo_002_rest_122.
Lemma projected_todo_002_head_122 : take 128 projected_todo_002_rest_122=projected_todo_002_chunk_122.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_122 : projected_todo_002_rest_122=projected_todo_002_chunk_122++projected_todo_002_rest_123.
Proof. rewrite -projected_todo_002_head_122. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_122)). Qed.
Definition projected_todo_002_rest_124 := drop 128 projected_todo_002_rest_123.
Definition projected_todo_002_chunk_123 := Eval lazy in take 128 projected_todo_002_rest_123.
Lemma projected_todo_002_head_123 : take 128 projected_todo_002_rest_123=projected_todo_002_chunk_123.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_123 : projected_todo_002_rest_123=projected_todo_002_chunk_123++projected_todo_002_rest_124.
Proof. rewrite -projected_todo_002_head_123. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_123)). Qed.
Definition projected_todo_002_rest_125 := drop 128 projected_todo_002_rest_124.
Definition projected_todo_002_chunk_124 := Eval lazy in take 128 projected_todo_002_rest_124.
Lemma projected_todo_002_head_124 : take 128 projected_todo_002_rest_124=projected_todo_002_chunk_124.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_124 : projected_todo_002_rest_124=projected_todo_002_chunk_124++projected_todo_002_rest_125.
Proof. rewrite -projected_todo_002_head_124. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_124)). Qed.
Definition projected_todo_002_rest_126 := drop 128 projected_todo_002_rest_125.
Definition projected_todo_002_chunk_125 := Eval lazy in take 128 projected_todo_002_rest_125.
Lemma projected_todo_002_head_125 : take 128 projected_todo_002_rest_125=projected_todo_002_chunk_125.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_125 : projected_todo_002_rest_125=projected_todo_002_chunk_125++projected_todo_002_rest_126.
Proof. rewrite -projected_todo_002_head_125. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_125)). Qed.
Definition projected_todo_002_rest_127 := drop 128 projected_todo_002_rest_126.
Definition projected_todo_002_chunk_126 := Eval lazy in take 128 projected_todo_002_rest_126.
Lemma projected_todo_002_head_126 : take 128 projected_todo_002_rest_126=projected_todo_002_chunk_126.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_126 : projected_todo_002_rest_126=projected_todo_002_chunk_126++projected_todo_002_rest_127.
Proof. rewrite -projected_todo_002_head_126. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_126)). Qed.
Definition projected_todo_002_rest_128 := drop 128 projected_todo_002_rest_127.
Definition projected_todo_002_chunk_127 := Eval lazy in take 128 projected_todo_002_rest_127.
Lemma projected_todo_002_head_127 : take 128 projected_todo_002_rest_127=projected_todo_002_chunk_127.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_127 : projected_todo_002_rest_127=projected_todo_002_chunk_127++projected_todo_002_rest_128.
Proof. rewrite -projected_todo_002_head_127. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_127)). Qed.
Definition projected_todo_002_rest_129 := drop 128 projected_todo_002_rest_128.
Definition projected_todo_002_chunk_128 := Eval lazy in take 128 projected_todo_002_rest_128.
Lemma projected_todo_002_head_128 : take 128 projected_todo_002_rest_128=projected_todo_002_chunk_128.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_128 : projected_todo_002_rest_128=projected_todo_002_chunk_128++projected_todo_002_rest_129.
Proof. rewrite -projected_todo_002_head_128. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_128)). Qed.
Definition projected_todo_002_rest_130 := drop 128 projected_todo_002_rest_129.
Definition projected_todo_002_chunk_129 := Eval lazy in take 128 projected_todo_002_rest_129.
Lemma projected_todo_002_head_129 : take 128 projected_todo_002_rest_129=projected_todo_002_chunk_129.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_129 : projected_todo_002_rest_129=projected_todo_002_chunk_129++projected_todo_002_rest_130.
Proof. rewrite -projected_todo_002_head_129. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_129)). Qed.
Definition projected_todo_002_rest_131 := drop 128 projected_todo_002_rest_130.
Definition projected_todo_002_chunk_130 := Eval lazy in take 128 projected_todo_002_rest_130.
Lemma projected_todo_002_head_130 : take 128 projected_todo_002_rest_130=projected_todo_002_chunk_130.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_130 : projected_todo_002_rest_130=projected_todo_002_chunk_130++projected_todo_002_rest_131.
Proof. rewrite -projected_todo_002_head_130. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_130)). Qed.
Definition projected_todo_002_rest_132 := drop 128 projected_todo_002_rest_131.
Definition projected_todo_002_chunk_131 := Eval lazy in take 128 projected_todo_002_rest_131.
Lemma projected_todo_002_head_131 : take 128 projected_todo_002_rest_131=projected_todo_002_chunk_131.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_131 : projected_todo_002_rest_131=projected_todo_002_chunk_131++projected_todo_002_rest_132.
Proof. rewrite -projected_todo_002_head_131. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_131)). Qed.
Definition projected_todo_002_rest_133 := drop 128 projected_todo_002_rest_132.
Definition projected_todo_002_chunk_132 := Eval lazy in take 128 projected_todo_002_rest_132.
Lemma projected_todo_002_head_132 : take 128 projected_todo_002_rest_132=projected_todo_002_chunk_132.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_132 : projected_todo_002_rest_132=projected_todo_002_chunk_132++projected_todo_002_rest_133.
Proof. rewrite -projected_todo_002_head_132. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_132)). Qed.
Definition projected_todo_002_rest_134 := drop 128 projected_todo_002_rest_133.
Definition projected_todo_002_chunk_133 := Eval lazy in take 128 projected_todo_002_rest_133.
Lemma projected_todo_002_head_133 : take 128 projected_todo_002_rest_133=projected_todo_002_chunk_133.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_133 : projected_todo_002_rest_133=projected_todo_002_chunk_133++projected_todo_002_rest_134.
Proof. rewrite -projected_todo_002_head_133. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_133)). Qed.
Definition projected_todo_002_rest_135 := drop 128 projected_todo_002_rest_134.
Definition projected_todo_002_chunk_134 := Eval lazy in take 128 projected_todo_002_rest_134.
Lemma projected_todo_002_head_134 : take 128 projected_todo_002_rest_134=projected_todo_002_chunk_134.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_134 : projected_todo_002_rest_134=projected_todo_002_chunk_134++projected_todo_002_rest_135.
Proof. rewrite -projected_todo_002_head_134. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_134)). Qed.
Definition projected_todo_002_rest_136 := drop 128 projected_todo_002_rest_135.
Definition projected_todo_002_chunk_135 := Eval lazy in take 128 projected_todo_002_rest_135.
Lemma projected_todo_002_head_135 : take 128 projected_todo_002_rest_135=projected_todo_002_chunk_135.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_135 : projected_todo_002_rest_135=projected_todo_002_chunk_135++projected_todo_002_rest_136.
Proof. rewrite -projected_todo_002_head_135. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_135)). Qed.
Definition projected_todo_002_rest_137 := drop 128 projected_todo_002_rest_136.
Definition projected_todo_002_chunk_136 := Eval lazy in take 128 projected_todo_002_rest_136.
Lemma projected_todo_002_head_136 : take 128 projected_todo_002_rest_136=projected_todo_002_chunk_136.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_136 : projected_todo_002_rest_136=projected_todo_002_chunk_136++projected_todo_002_rest_137.
Proof. rewrite -projected_todo_002_head_136. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_136)). Qed.
Definition projected_todo_002_rest_138 := drop 128 projected_todo_002_rest_137.
Definition projected_todo_002_chunk_137 := Eval lazy in take 128 projected_todo_002_rest_137.
Lemma projected_todo_002_head_137 : take 128 projected_todo_002_rest_137=projected_todo_002_chunk_137.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_137 : projected_todo_002_rest_137=projected_todo_002_chunk_137++projected_todo_002_rest_138.
Proof. rewrite -projected_todo_002_head_137. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_137)). Qed.
Definition projected_todo_002_rest_139 := drop 128 projected_todo_002_rest_138.
Definition projected_todo_002_chunk_138 := Eval lazy in take 128 projected_todo_002_rest_138.
Lemma projected_todo_002_head_138 : take 128 projected_todo_002_rest_138=projected_todo_002_chunk_138.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_138 : projected_todo_002_rest_138=projected_todo_002_chunk_138++projected_todo_002_rest_139.
Proof. rewrite -projected_todo_002_head_138. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_138)). Qed.
Definition projected_todo_002_rest_140 := drop 128 projected_todo_002_rest_139.
Definition projected_todo_002_chunk_139 := Eval lazy in take 128 projected_todo_002_rest_139.
Lemma projected_todo_002_head_139 : take 128 projected_todo_002_rest_139=projected_todo_002_chunk_139.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_139 : projected_todo_002_rest_139=projected_todo_002_chunk_139++projected_todo_002_rest_140.
Proof. rewrite -projected_todo_002_head_139. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_139)). Qed.
Definition projected_todo_002_rest_141 := drop 128 projected_todo_002_rest_140.
Definition projected_todo_002_chunk_140 := Eval lazy in take 128 projected_todo_002_rest_140.
Lemma projected_todo_002_head_140 : take 128 projected_todo_002_rest_140=projected_todo_002_chunk_140.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_140 : projected_todo_002_rest_140=projected_todo_002_chunk_140++projected_todo_002_rest_141.
Proof. rewrite -projected_todo_002_head_140. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_140)). Qed.
Definition projected_todo_002_rest_142 := drop 128 projected_todo_002_rest_141.
Definition projected_todo_002_chunk_141 := Eval lazy in take 128 projected_todo_002_rest_141.
Lemma projected_todo_002_head_141 : take 128 projected_todo_002_rest_141=projected_todo_002_chunk_141.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_141 : projected_todo_002_rest_141=projected_todo_002_chunk_141++projected_todo_002_rest_142.
Proof. rewrite -projected_todo_002_head_141. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_141)). Qed.
Definition projected_todo_002_rest_143 := drop 128 projected_todo_002_rest_142.
Definition projected_todo_002_chunk_142 := Eval lazy in take 128 projected_todo_002_rest_142.
Lemma projected_todo_002_head_142 : take 128 projected_todo_002_rest_142=projected_todo_002_chunk_142.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_142 : projected_todo_002_rest_142=projected_todo_002_chunk_142++projected_todo_002_rest_143.
Proof. rewrite -projected_todo_002_head_142. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_142)). Qed.
Definition projected_todo_002_rest_144 := drop 128 projected_todo_002_rest_143.
Definition projected_todo_002_chunk_143 := Eval lazy in take 128 projected_todo_002_rest_143.
Lemma projected_todo_002_head_143 : take 128 projected_todo_002_rest_143=projected_todo_002_chunk_143.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_143 : projected_todo_002_rest_143=projected_todo_002_chunk_143++projected_todo_002_rest_144.
Proof. rewrite -projected_todo_002_head_143. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_143)). Qed.
Definition projected_todo_002_rest_145 := drop 128 projected_todo_002_rest_144.
Definition projected_todo_002_chunk_144 := Eval lazy in take 128 projected_todo_002_rest_144.
Lemma projected_todo_002_head_144 : take 128 projected_todo_002_rest_144=projected_todo_002_chunk_144.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_144 : projected_todo_002_rest_144=projected_todo_002_chunk_144++projected_todo_002_rest_145.
Proof. rewrite -projected_todo_002_head_144. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_144)). Qed.
Definition projected_todo_002_rest_146 := drop 128 projected_todo_002_rest_145.
Definition projected_todo_002_chunk_145 := Eval lazy in take 128 projected_todo_002_rest_145.
Lemma projected_todo_002_head_145 : take 128 projected_todo_002_rest_145=projected_todo_002_chunk_145.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_145 : projected_todo_002_rest_145=projected_todo_002_chunk_145++projected_todo_002_rest_146.
Proof. rewrite -projected_todo_002_head_145. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_145)). Qed.
Definition projected_todo_002_rest_147 := drop 128 projected_todo_002_rest_146.
Definition projected_todo_002_chunk_146 := Eval lazy in take 128 projected_todo_002_rest_146.
Lemma projected_todo_002_head_146 : take 128 projected_todo_002_rest_146=projected_todo_002_chunk_146.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_146 : projected_todo_002_rest_146=projected_todo_002_chunk_146++projected_todo_002_rest_147.
Proof. rewrite -projected_todo_002_head_146. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_146)). Qed.
Definition projected_todo_002_rest_148 := drop 128 projected_todo_002_rest_147.
Definition projected_todo_002_chunk_147 := Eval lazy in take 128 projected_todo_002_rest_147.
Lemma projected_todo_002_head_147 : take 128 projected_todo_002_rest_147=projected_todo_002_chunk_147.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_147 : projected_todo_002_rest_147=projected_todo_002_chunk_147++projected_todo_002_rest_148.
Proof. rewrite -projected_todo_002_head_147. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_147)). Qed.
Definition projected_todo_002_rest_149 := drop 128 projected_todo_002_rest_148.
Definition projected_todo_002_chunk_148 := Eval lazy in take 128 projected_todo_002_rest_148.
Lemma projected_todo_002_head_148 : take 128 projected_todo_002_rest_148=projected_todo_002_chunk_148.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_148 : projected_todo_002_rest_148=projected_todo_002_chunk_148++projected_todo_002_rest_149.
Proof. rewrite -projected_todo_002_head_148. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_148)). Qed.
Definition projected_todo_002_rest_150 := drop 128 projected_todo_002_rest_149.
Definition projected_todo_002_chunk_149 := Eval lazy in take 128 projected_todo_002_rest_149.
Lemma projected_todo_002_head_149 : take 128 projected_todo_002_rest_149=projected_todo_002_chunk_149.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_149 : projected_todo_002_rest_149=projected_todo_002_chunk_149++projected_todo_002_rest_150.
Proof. rewrite -projected_todo_002_head_149. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_149)). Qed.
Definition projected_todo_002_rest_151 := drop 128 projected_todo_002_rest_150.
Definition projected_todo_002_chunk_150 := Eval lazy in take 128 projected_todo_002_rest_150.
Lemma projected_todo_002_head_150 : take 128 projected_todo_002_rest_150=projected_todo_002_chunk_150.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_150 : projected_todo_002_rest_150=projected_todo_002_chunk_150++projected_todo_002_rest_151.
Proof. rewrite -projected_todo_002_head_150. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_150)). Qed.
Definition projected_todo_002_rest_152 := drop 128 projected_todo_002_rest_151.
Definition projected_todo_002_chunk_151 := Eval lazy in take 128 projected_todo_002_rest_151.
Lemma projected_todo_002_head_151 : take 128 projected_todo_002_rest_151=projected_todo_002_chunk_151.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_151 : projected_todo_002_rest_151=projected_todo_002_chunk_151++projected_todo_002_rest_152.
Proof. rewrite -projected_todo_002_head_151. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_151)). Qed.
Definition projected_todo_002_rest_153 := drop 128 projected_todo_002_rest_152.
Definition projected_todo_002_chunk_152 := Eval lazy in take 128 projected_todo_002_rest_152.
Lemma projected_todo_002_head_152 : take 128 projected_todo_002_rest_152=projected_todo_002_chunk_152.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_152 : projected_todo_002_rest_152=projected_todo_002_chunk_152++projected_todo_002_rest_153.
Proof. rewrite -projected_todo_002_head_152. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_152)). Qed.
Definition projected_todo_002_rest_154 := drop 128 projected_todo_002_rest_153.
Definition projected_todo_002_chunk_153 := Eval lazy in take 128 projected_todo_002_rest_153.
Lemma projected_todo_002_head_153 : take 128 projected_todo_002_rest_153=projected_todo_002_chunk_153.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_153 : projected_todo_002_rest_153=projected_todo_002_chunk_153++projected_todo_002_rest_154.
Proof. rewrite -projected_todo_002_head_153. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_153)). Qed.
Definition projected_todo_002_rest_155 := drop 128 projected_todo_002_rest_154.
Definition projected_todo_002_chunk_154 := Eval lazy in take 128 projected_todo_002_rest_154.
Lemma projected_todo_002_head_154 : take 128 projected_todo_002_rest_154=projected_todo_002_chunk_154.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_154 : projected_todo_002_rest_154=projected_todo_002_chunk_154++projected_todo_002_rest_155.
Proof. rewrite -projected_todo_002_head_154. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_154)). Qed.
Definition projected_todo_002_rest_156 := drop 128 projected_todo_002_rest_155.
Definition projected_todo_002_chunk_155 := Eval lazy in take 128 projected_todo_002_rest_155.
Lemma projected_todo_002_head_155 : take 128 projected_todo_002_rest_155=projected_todo_002_chunk_155.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_155 : projected_todo_002_rest_155=projected_todo_002_chunk_155++projected_todo_002_rest_156.
Proof. rewrite -projected_todo_002_head_155. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_155)). Qed.
Definition projected_todo_002_rest_157 := drop 128 projected_todo_002_rest_156.
Definition projected_todo_002_chunk_156 := Eval lazy in take 128 projected_todo_002_rest_156.
Lemma projected_todo_002_head_156 : take 128 projected_todo_002_rest_156=projected_todo_002_chunk_156.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_156 : projected_todo_002_rest_156=projected_todo_002_chunk_156++projected_todo_002_rest_157.
Proof. rewrite -projected_todo_002_head_156. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_156)). Qed.
Definition projected_todo_002_rest_158 := drop 128 projected_todo_002_rest_157.
Definition projected_todo_002_chunk_157 := Eval lazy in take 128 projected_todo_002_rest_157.
Lemma projected_todo_002_head_157 : take 128 projected_todo_002_rest_157=projected_todo_002_chunk_157.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_157 : projected_todo_002_rest_157=projected_todo_002_chunk_157++projected_todo_002_rest_158.
Proof. rewrite -projected_todo_002_head_157. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_157)). Qed.
Definition projected_todo_002_rest_159 := drop 128 projected_todo_002_rest_158.
Definition projected_todo_002_chunk_158 := Eval lazy in take 128 projected_todo_002_rest_158.
Lemma projected_todo_002_head_158 : take 128 projected_todo_002_rest_158=projected_todo_002_chunk_158.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_158 : projected_todo_002_rest_158=projected_todo_002_chunk_158++projected_todo_002_rest_159.
Proof. rewrite -projected_todo_002_head_158. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_158)). Qed.
Definition projected_todo_002_rest_160 := drop 128 projected_todo_002_rest_159.
Definition projected_todo_002_chunk_159 := Eval lazy in take 128 projected_todo_002_rest_159.
Lemma projected_todo_002_head_159 : take 128 projected_todo_002_rest_159=projected_todo_002_chunk_159.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_159 : projected_todo_002_rest_159=projected_todo_002_chunk_159++projected_todo_002_rest_160.
Proof. rewrite -projected_todo_002_head_159. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_159)). Qed.
Definition projected_todo_002_rest_161 := drop 128 projected_todo_002_rest_160.
Definition projected_todo_002_chunk_160 := Eval lazy in take 128 projected_todo_002_rest_160.
Lemma projected_todo_002_head_160 : take 128 projected_todo_002_rest_160=projected_todo_002_chunk_160.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_160 : projected_todo_002_rest_160=projected_todo_002_chunk_160++projected_todo_002_rest_161.
Proof. rewrite -projected_todo_002_head_160. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_160)). Qed.
Definition projected_todo_002_rest_162 := drop 128 projected_todo_002_rest_161.
Definition projected_todo_002_chunk_161 := Eval lazy in take 128 projected_todo_002_rest_161.
Lemma projected_todo_002_head_161 : take 128 projected_todo_002_rest_161=projected_todo_002_chunk_161.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_161 : projected_todo_002_rest_161=projected_todo_002_chunk_161++projected_todo_002_rest_162.
Proof. rewrite -projected_todo_002_head_161. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_161)). Qed.
Definition projected_todo_002_rest_163 := drop 128 projected_todo_002_rest_162.
Definition projected_todo_002_chunk_162 := Eval lazy in take 128 projected_todo_002_rest_162.
Lemma projected_todo_002_head_162 : take 128 projected_todo_002_rest_162=projected_todo_002_chunk_162.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_162 : projected_todo_002_rest_162=projected_todo_002_chunk_162++projected_todo_002_rest_163.
Proof. rewrite -projected_todo_002_head_162. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_162)). Qed.
Definition projected_todo_002_rest_164 := drop 128 projected_todo_002_rest_163.
Definition projected_todo_002_chunk_163 := Eval lazy in take 128 projected_todo_002_rest_163.
Lemma projected_todo_002_head_163 : take 128 projected_todo_002_rest_163=projected_todo_002_chunk_163.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_163 : projected_todo_002_rest_163=projected_todo_002_chunk_163++projected_todo_002_rest_164.
Proof. rewrite -projected_todo_002_head_163. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_163)). Qed.
Definition projected_todo_002_rest_165 := drop 128 projected_todo_002_rest_164.
Definition projected_todo_002_chunk_164 := Eval lazy in take 128 projected_todo_002_rest_164.
Lemma projected_todo_002_head_164 : take 128 projected_todo_002_rest_164=projected_todo_002_chunk_164.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_164 : projected_todo_002_rest_164=projected_todo_002_chunk_164++projected_todo_002_rest_165.
Proof. rewrite -projected_todo_002_head_164. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_164)). Qed.
Definition projected_todo_002_rest_166 := drop 128 projected_todo_002_rest_165.
Definition projected_todo_002_chunk_165 := Eval lazy in take 128 projected_todo_002_rest_165.
Lemma projected_todo_002_head_165 : take 128 projected_todo_002_rest_165=projected_todo_002_chunk_165.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_165 : projected_todo_002_rest_165=projected_todo_002_chunk_165++projected_todo_002_rest_166.
Proof. rewrite -projected_todo_002_head_165. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_165)). Qed.
Definition projected_todo_002_rest_167 := drop 128 projected_todo_002_rest_166.
Definition projected_todo_002_chunk_166 := Eval lazy in take 128 projected_todo_002_rest_166.
Lemma projected_todo_002_head_166 : take 128 projected_todo_002_rest_166=projected_todo_002_chunk_166.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_166 : projected_todo_002_rest_166=projected_todo_002_chunk_166++projected_todo_002_rest_167.
Proof. rewrite -projected_todo_002_head_166. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_166)). Qed.
Definition projected_todo_002_rest_168 := drop 128 projected_todo_002_rest_167.
Definition projected_todo_002_chunk_167 := Eval lazy in take 128 projected_todo_002_rest_167.
Lemma projected_todo_002_head_167 : take 128 projected_todo_002_rest_167=projected_todo_002_chunk_167.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_167 : projected_todo_002_rest_167=projected_todo_002_chunk_167++projected_todo_002_rest_168.
Proof. rewrite -projected_todo_002_head_167. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_167)). Qed.
Definition projected_todo_002_rest_169 := drop 128 projected_todo_002_rest_168.
Definition projected_todo_002_chunk_168 := Eval lazy in take 128 projected_todo_002_rest_168.
Lemma projected_todo_002_head_168 : take 128 projected_todo_002_rest_168=projected_todo_002_chunk_168.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_168 : projected_todo_002_rest_168=projected_todo_002_chunk_168++projected_todo_002_rest_169.
Proof. rewrite -projected_todo_002_head_168. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_168)). Qed.
Definition projected_todo_002_rest_170 := drop 128 projected_todo_002_rest_169.
Definition projected_todo_002_chunk_169 := Eval lazy in take 128 projected_todo_002_rest_169.
Lemma projected_todo_002_head_169 : take 128 projected_todo_002_rest_169=projected_todo_002_chunk_169.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_169 : projected_todo_002_rest_169=projected_todo_002_chunk_169++projected_todo_002_rest_170.
Proof. rewrite -projected_todo_002_head_169. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_169)). Qed.
Definition projected_todo_002_rest_171 := drop 128 projected_todo_002_rest_170.
Definition projected_todo_002_chunk_170 := Eval lazy in take 128 projected_todo_002_rest_170.
Lemma projected_todo_002_head_170 : take 128 projected_todo_002_rest_170=projected_todo_002_chunk_170.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_170 : projected_todo_002_rest_170=projected_todo_002_chunk_170++projected_todo_002_rest_171.
Proof. rewrite -projected_todo_002_head_170. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_170)). Qed.
Definition projected_todo_002_rest_172 := drop 128 projected_todo_002_rest_171.
Definition projected_todo_002_chunk_171 := Eval lazy in take 128 projected_todo_002_rest_171.
Lemma projected_todo_002_head_171 : take 128 projected_todo_002_rest_171=projected_todo_002_chunk_171.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_171 : projected_todo_002_rest_171=projected_todo_002_chunk_171++projected_todo_002_rest_172.
Proof. rewrite -projected_todo_002_head_171. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_171)). Qed.
Definition projected_todo_002_rest_173 := drop 128 projected_todo_002_rest_172.
Definition projected_todo_002_chunk_172 := Eval lazy in take 128 projected_todo_002_rest_172.
Lemma projected_todo_002_head_172 : take 128 projected_todo_002_rest_172=projected_todo_002_chunk_172.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_172 : projected_todo_002_rest_172=projected_todo_002_chunk_172++projected_todo_002_rest_173.
Proof. rewrite -projected_todo_002_head_172. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_172)). Qed.
Definition projected_todo_002_rest_174 := drop 128 projected_todo_002_rest_173.
Definition projected_todo_002_chunk_173 := Eval lazy in take 128 projected_todo_002_rest_173.
Lemma projected_todo_002_head_173 : take 128 projected_todo_002_rest_173=projected_todo_002_chunk_173.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_173 : projected_todo_002_rest_173=projected_todo_002_chunk_173++projected_todo_002_rest_174.
Proof. rewrite -projected_todo_002_head_173. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_173)). Qed.
Definition projected_todo_002_rest_175 := drop 128 projected_todo_002_rest_174.
Definition projected_todo_002_chunk_174 := Eval lazy in take 128 projected_todo_002_rest_174.
Lemma projected_todo_002_head_174 : take 128 projected_todo_002_rest_174=projected_todo_002_chunk_174.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_174 : projected_todo_002_rest_174=projected_todo_002_chunk_174++projected_todo_002_rest_175.
Proof. rewrite -projected_todo_002_head_174. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_174)). Qed.
Definition projected_todo_002_rest_176 := drop 128 projected_todo_002_rest_175.
Definition projected_todo_002_chunk_175 := Eval lazy in take 128 projected_todo_002_rest_175.
Lemma projected_todo_002_head_175 : take 128 projected_todo_002_rest_175=projected_todo_002_chunk_175.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_175 : projected_todo_002_rest_175=projected_todo_002_chunk_175++projected_todo_002_rest_176.
Proof. rewrite -projected_todo_002_head_175. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_175)). Qed.
Definition projected_todo_002_rest_177 := drop 128 projected_todo_002_rest_176.
Definition projected_todo_002_chunk_176 := Eval lazy in take 128 projected_todo_002_rest_176.
Lemma projected_todo_002_head_176 : take 128 projected_todo_002_rest_176=projected_todo_002_chunk_176.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_176 : projected_todo_002_rest_176=projected_todo_002_chunk_176++projected_todo_002_rest_177.
Proof. rewrite -projected_todo_002_head_176. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_176)). Qed.
Definition projected_todo_002_rest_178 := drop 128 projected_todo_002_rest_177.
Definition projected_todo_002_chunk_177 := Eval lazy in take 128 projected_todo_002_rest_177.
Lemma projected_todo_002_head_177 : take 128 projected_todo_002_rest_177=projected_todo_002_chunk_177.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_177 : projected_todo_002_rest_177=projected_todo_002_chunk_177++projected_todo_002_rest_178.
Proof. rewrite -projected_todo_002_head_177. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_177)). Qed.
Definition projected_todo_002_rest_179 := drop 128 projected_todo_002_rest_178.
Definition projected_todo_002_chunk_178 := Eval lazy in take 128 projected_todo_002_rest_178.
Lemma projected_todo_002_head_178 : take 128 projected_todo_002_rest_178=projected_todo_002_chunk_178.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_178 : projected_todo_002_rest_178=projected_todo_002_chunk_178++projected_todo_002_rest_179.
Proof. rewrite -projected_todo_002_head_178. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_178)). Qed.
Definition projected_todo_002_rest_180 := drop 128 projected_todo_002_rest_179.
Definition projected_todo_002_chunk_179 := Eval lazy in take 128 projected_todo_002_rest_179.
Lemma projected_todo_002_head_179 : take 128 projected_todo_002_rest_179=projected_todo_002_chunk_179.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_179 : projected_todo_002_rest_179=projected_todo_002_chunk_179++projected_todo_002_rest_180.
Proof. rewrite -projected_todo_002_head_179. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_179)). Qed.
Definition projected_todo_002_rest_181 := drop 128 projected_todo_002_rest_180.
Definition projected_todo_002_chunk_180 := Eval lazy in take 128 projected_todo_002_rest_180.
Lemma projected_todo_002_head_180 : take 128 projected_todo_002_rest_180=projected_todo_002_chunk_180.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_180 : projected_todo_002_rest_180=projected_todo_002_chunk_180++projected_todo_002_rest_181.
Proof. rewrite -projected_todo_002_head_180. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_180)). Qed.
Definition projected_todo_002_rest_182 := drop 128 projected_todo_002_rest_181.
Definition projected_todo_002_chunk_181 := Eval lazy in take 128 projected_todo_002_rest_181.
Lemma projected_todo_002_head_181 : take 128 projected_todo_002_rest_181=projected_todo_002_chunk_181.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_181 : projected_todo_002_rest_181=projected_todo_002_chunk_181++projected_todo_002_rest_182.
Proof. rewrite -projected_todo_002_head_181. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_181)). Qed.
Definition projected_todo_002_rest_183 := drop 128 projected_todo_002_rest_182.
Definition projected_todo_002_chunk_182 := Eval lazy in take 128 projected_todo_002_rest_182.
Lemma projected_todo_002_head_182 : take 128 projected_todo_002_rest_182=projected_todo_002_chunk_182.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_182 : projected_todo_002_rest_182=projected_todo_002_chunk_182++projected_todo_002_rest_183.
Proof. rewrite -projected_todo_002_head_182. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_182)). Qed.
Definition projected_todo_002_rest_184 := drop 128 projected_todo_002_rest_183.
Definition projected_todo_002_chunk_183 := Eval lazy in take 128 projected_todo_002_rest_183.
Lemma projected_todo_002_head_183 : take 128 projected_todo_002_rest_183=projected_todo_002_chunk_183.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_183 : projected_todo_002_rest_183=projected_todo_002_chunk_183++projected_todo_002_rest_184.
Proof. rewrite -projected_todo_002_head_183. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_183)). Qed.
Definition projected_todo_002_rest_185 := drop 128 projected_todo_002_rest_184.
Definition projected_todo_002_chunk_184 := Eval lazy in take 128 projected_todo_002_rest_184.
Lemma projected_todo_002_head_184 : take 128 projected_todo_002_rest_184=projected_todo_002_chunk_184.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_184 : projected_todo_002_rest_184=projected_todo_002_chunk_184++projected_todo_002_rest_185.
Proof. rewrite -projected_todo_002_head_184. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_184)). Qed.
Definition projected_todo_002_rest_186 := drop 128 projected_todo_002_rest_185.
Definition projected_todo_002_chunk_185 := Eval lazy in take 128 projected_todo_002_rest_185.
Lemma projected_todo_002_head_185 : take 128 projected_todo_002_rest_185=projected_todo_002_chunk_185.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_185 : projected_todo_002_rest_185=projected_todo_002_chunk_185++projected_todo_002_rest_186.
Proof. rewrite -projected_todo_002_head_185. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_185)). Qed.
Definition projected_todo_002_rest_187 := drop 128 projected_todo_002_rest_186.
Definition projected_todo_002_chunk_186 := Eval lazy in take 128 projected_todo_002_rest_186.
Lemma projected_todo_002_head_186 : take 128 projected_todo_002_rest_186=projected_todo_002_chunk_186.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_186 : projected_todo_002_rest_186=projected_todo_002_chunk_186++projected_todo_002_rest_187.
Proof. rewrite -projected_todo_002_head_186. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_186)). Qed.
Definition projected_todo_002_rest_188 := drop 128 projected_todo_002_rest_187.
Definition projected_todo_002_chunk_187 := Eval lazy in take 128 projected_todo_002_rest_187.
Lemma projected_todo_002_head_187 : take 128 projected_todo_002_rest_187=projected_todo_002_chunk_187.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_187 : projected_todo_002_rest_187=projected_todo_002_chunk_187++projected_todo_002_rest_188.
Proof. rewrite -projected_todo_002_head_187. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_187)). Qed.
Definition projected_todo_002_rest_189 := drop 128 projected_todo_002_rest_188.
Definition projected_todo_002_chunk_188 := Eval lazy in take 128 projected_todo_002_rest_188.
Lemma projected_todo_002_head_188 : take 128 projected_todo_002_rest_188=projected_todo_002_chunk_188.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_188 : projected_todo_002_rest_188=projected_todo_002_chunk_188++projected_todo_002_rest_189.
Proof. rewrite -projected_todo_002_head_188. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_188)). Qed.
Definition projected_todo_002_rest_190 := drop 128 projected_todo_002_rest_189.
Definition projected_todo_002_chunk_189 := Eval lazy in take 128 projected_todo_002_rest_189.
Lemma projected_todo_002_head_189 : take 128 projected_todo_002_rest_189=projected_todo_002_chunk_189.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_189 : projected_todo_002_rest_189=projected_todo_002_chunk_189++projected_todo_002_rest_190.
Proof. rewrite -projected_todo_002_head_189. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_189)). Qed.
Definition projected_todo_002_rest_191 := drop 128 projected_todo_002_rest_190.
Definition projected_todo_002_chunk_190 := Eval lazy in take 128 projected_todo_002_rest_190.
Lemma projected_todo_002_head_190 : take 128 projected_todo_002_rest_190=projected_todo_002_chunk_190.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_190 : projected_todo_002_rest_190=projected_todo_002_chunk_190++projected_todo_002_rest_191.
Proof. rewrite -projected_todo_002_head_190. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_190)). Qed.
Definition projected_todo_002_rest_192 := drop 128 projected_todo_002_rest_191.
Definition projected_todo_002_chunk_191 := Eval lazy in take 128 projected_todo_002_rest_191.
Lemma projected_todo_002_head_191 : take 128 projected_todo_002_rest_191=projected_todo_002_chunk_191.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_191 : projected_todo_002_rest_191=projected_todo_002_chunk_191++projected_todo_002_rest_192.
Proof. rewrite -projected_todo_002_head_191. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_191)). Qed.
Definition projected_todo_002_rest_193 := drop 128 projected_todo_002_rest_192.
Definition projected_todo_002_chunk_192 := Eval lazy in take 128 projected_todo_002_rest_192.
Lemma projected_todo_002_head_192 : take 128 projected_todo_002_rest_192=projected_todo_002_chunk_192.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_192 : projected_todo_002_rest_192=projected_todo_002_chunk_192++projected_todo_002_rest_193.
Proof. rewrite -projected_todo_002_head_192. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_192)). Qed.
Definition projected_todo_002_rest_194 := drop 128 projected_todo_002_rest_193.
Definition projected_todo_002_chunk_193 := Eval lazy in take 128 projected_todo_002_rest_193.
Lemma projected_todo_002_head_193 : take 128 projected_todo_002_rest_193=projected_todo_002_chunk_193.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_193 : projected_todo_002_rest_193=projected_todo_002_chunk_193++projected_todo_002_rest_194.
Proof. rewrite -projected_todo_002_head_193. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_193)). Qed.
Definition projected_todo_002_rest_195 := drop 128 projected_todo_002_rest_194.
Definition projected_todo_002_chunk_194 := Eval lazy in take 128 projected_todo_002_rest_194.
Lemma projected_todo_002_head_194 : take 128 projected_todo_002_rest_194=projected_todo_002_chunk_194.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_194 : projected_todo_002_rest_194=projected_todo_002_chunk_194++projected_todo_002_rest_195.
Proof. rewrite -projected_todo_002_head_194. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_194)). Qed.
Definition projected_todo_002_rest_196 := drop 128 projected_todo_002_rest_195.
Definition projected_todo_002_chunk_195 := Eval lazy in take 128 projected_todo_002_rest_195.
Lemma projected_todo_002_head_195 : take 128 projected_todo_002_rest_195=projected_todo_002_chunk_195.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_195 : projected_todo_002_rest_195=projected_todo_002_chunk_195++projected_todo_002_rest_196.
Proof. rewrite -projected_todo_002_head_195. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_195)). Qed.
Definition projected_todo_002_rest_197 := drop 128 projected_todo_002_rest_196.
Definition projected_todo_002_chunk_196 := Eval lazy in take 128 projected_todo_002_rest_196.
Lemma projected_todo_002_head_196 : take 128 projected_todo_002_rest_196=projected_todo_002_chunk_196.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_196 : projected_todo_002_rest_196=projected_todo_002_chunk_196++projected_todo_002_rest_197.
Proof. rewrite -projected_todo_002_head_196. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_196)). Qed.
Definition projected_todo_002_rest_198 := drop 128 projected_todo_002_rest_197.
Definition projected_todo_002_chunk_197 := Eval lazy in take 128 projected_todo_002_rest_197.
Lemma projected_todo_002_head_197 : take 128 projected_todo_002_rest_197=projected_todo_002_chunk_197.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_197 : projected_todo_002_rest_197=projected_todo_002_chunk_197++projected_todo_002_rest_198.
Proof. rewrite -projected_todo_002_head_197. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_197)). Qed.
Definition projected_todo_002_rest_199 := drop 128 projected_todo_002_rest_198.
Definition projected_todo_002_chunk_198 := Eval lazy in take 128 projected_todo_002_rest_198.
Lemma projected_todo_002_head_198 : take 128 projected_todo_002_rest_198=projected_todo_002_chunk_198.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_198 : projected_todo_002_rest_198=projected_todo_002_chunk_198++projected_todo_002_rest_199.
Proof. rewrite -projected_todo_002_head_198. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_198)). Qed.
Definition projected_todo_002_rest_200 := drop 128 projected_todo_002_rest_199.
Definition projected_todo_002_chunk_199 := Eval lazy in take 128 projected_todo_002_rest_199.
Lemma projected_todo_002_head_199 : take 128 projected_todo_002_rest_199=projected_todo_002_chunk_199.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_199 : projected_todo_002_rest_199=projected_todo_002_chunk_199++projected_todo_002_rest_200.
Proof. rewrite -projected_todo_002_head_199. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_199)). Qed.
Definition projected_todo_002_rest_201 := drop 128 projected_todo_002_rest_200.
Definition projected_todo_002_chunk_200 := Eval lazy in take 128 projected_todo_002_rest_200.
Lemma projected_todo_002_head_200 : take 128 projected_todo_002_rest_200=projected_todo_002_chunk_200.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_200 : projected_todo_002_rest_200=projected_todo_002_chunk_200++projected_todo_002_rest_201.
Proof. rewrite -projected_todo_002_head_200. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_200)). Qed.
Definition projected_todo_002_rest_202 := drop 128 projected_todo_002_rest_201.
Definition projected_todo_002_chunk_201 := Eval lazy in take 128 projected_todo_002_rest_201.
Lemma projected_todo_002_head_201 : take 128 projected_todo_002_rest_201=projected_todo_002_chunk_201.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_201 : projected_todo_002_rest_201=projected_todo_002_chunk_201++projected_todo_002_rest_202.
Proof. rewrite -projected_todo_002_head_201. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_201)). Qed.
Definition projected_todo_002_rest_203 := drop 128 projected_todo_002_rest_202.
Definition projected_todo_002_chunk_202 := Eval lazy in take 128 projected_todo_002_rest_202.
Lemma projected_todo_002_head_202 : take 128 projected_todo_002_rest_202=projected_todo_002_chunk_202.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_202 : projected_todo_002_rest_202=projected_todo_002_chunk_202++projected_todo_002_rest_203.
Proof. rewrite -projected_todo_002_head_202. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_202)). Qed.
Definition projected_todo_002_rest_204 := drop 128 projected_todo_002_rest_203.
Definition projected_todo_002_chunk_203 := Eval lazy in take 128 projected_todo_002_rest_203.
Lemma projected_todo_002_head_203 : take 128 projected_todo_002_rest_203=projected_todo_002_chunk_203.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_203 : projected_todo_002_rest_203=projected_todo_002_chunk_203++projected_todo_002_rest_204.
Proof. rewrite -projected_todo_002_head_203. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_203)). Qed.
Definition projected_todo_002_rest_205 := drop 128 projected_todo_002_rest_204.
Definition projected_todo_002_chunk_204 := Eval lazy in take 128 projected_todo_002_rest_204.
Lemma projected_todo_002_head_204 : take 128 projected_todo_002_rest_204=projected_todo_002_chunk_204.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_204 : projected_todo_002_rest_204=projected_todo_002_chunk_204++projected_todo_002_rest_205.
Proof. rewrite -projected_todo_002_head_204. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_204)). Qed.
Definition projected_todo_002_rest_206 := drop 128 projected_todo_002_rest_205.
Definition projected_todo_002_chunk_205 := Eval lazy in take 128 projected_todo_002_rest_205.
Lemma projected_todo_002_head_205 : take 128 projected_todo_002_rest_205=projected_todo_002_chunk_205.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_205 : projected_todo_002_rest_205=projected_todo_002_chunk_205++projected_todo_002_rest_206.
Proof. rewrite -projected_todo_002_head_205. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_205)). Qed.
Definition projected_todo_002_rest_207 := drop 128 projected_todo_002_rest_206.
Definition projected_todo_002_chunk_206 := Eval lazy in take 128 projected_todo_002_rest_206.
Lemma projected_todo_002_head_206 : take 128 projected_todo_002_rest_206=projected_todo_002_chunk_206.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_206 : projected_todo_002_rest_206=projected_todo_002_chunk_206++projected_todo_002_rest_207.
Proof. rewrite -projected_todo_002_head_206. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_206)). Qed.
Definition projected_todo_002_rest_208 := drop 128 projected_todo_002_rest_207.
Definition projected_todo_002_chunk_207 := Eval lazy in take 128 projected_todo_002_rest_207.
Lemma projected_todo_002_head_207 : take 128 projected_todo_002_rest_207=projected_todo_002_chunk_207.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_207 : projected_todo_002_rest_207=projected_todo_002_chunk_207++projected_todo_002_rest_208.
Proof. rewrite -projected_todo_002_head_207. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_207)). Qed.
Definition projected_todo_002_rest_209 := drop 128 projected_todo_002_rest_208.
Definition projected_todo_002_chunk_208 := Eval lazy in take 128 projected_todo_002_rest_208.
Lemma projected_todo_002_head_208 : take 128 projected_todo_002_rest_208=projected_todo_002_chunk_208.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_208 : projected_todo_002_rest_208=projected_todo_002_chunk_208++projected_todo_002_rest_209.
Proof. rewrite -projected_todo_002_head_208. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_208)). Qed.
Definition projected_todo_002_rest_210 := drop 128 projected_todo_002_rest_209.
Definition projected_todo_002_chunk_209 := Eval lazy in take 128 projected_todo_002_rest_209.
Lemma projected_todo_002_head_209 : take 128 projected_todo_002_rest_209=projected_todo_002_chunk_209.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_209 : projected_todo_002_rest_209=projected_todo_002_chunk_209++projected_todo_002_rest_210.
Proof. rewrite -projected_todo_002_head_209. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_209)). Qed.
Definition projected_todo_002_rest_211 := drop 128 projected_todo_002_rest_210.
Definition projected_todo_002_chunk_210 := Eval lazy in take 128 projected_todo_002_rest_210.
Lemma projected_todo_002_head_210 : take 128 projected_todo_002_rest_210=projected_todo_002_chunk_210.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_210 : projected_todo_002_rest_210=projected_todo_002_chunk_210++projected_todo_002_rest_211.
Proof. rewrite -projected_todo_002_head_210. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_210)). Qed.
Definition projected_todo_002_rest_212 := drop 128 projected_todo_002_rest_211.
Definition projected_todo_002_chunk_211 := Eval lazy in take 128 projected_todo_002_rest_211.
Lemma projected_todo_002_head_211 : take 128 projected_todo_002_rest_211=projected_todo_002_chunk_211.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_211 : projected_todo_002_rest_211=projected_todo_002_chunk_211++projected_todo_002_rest_212.
Proof. rewrite -projected_todo_002_head_211. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_211)). Qed.
Definition projected_todo_002_rest_213 := drop 128 projected_todo_002_rest_212.
Definition projected_todo_002_chunk_212 := Eval lazy in take 128 projected_todo_002_rest_212.
Lemma projected_todo_002_head_212 : take 128 projected_todo_002_rest_212=projected_todo_002_chunk_212.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_212 : projected_todo_002_rest_212=projected_todo_002_chunk_212++projected_todo_002_rest_213.
Proof. rewrite -projected_todo_002_head_212. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_212)). Qed.
Definition projected_todo_002_rest_214 := drop 128 projected_todo_002_rest_213.
Definition projected_todo_002_chunk_213 := Eval lazy in take 128 projected_todo_002_rest_213.
Lemma projected_todo_002_head_213 : take 128 projected_todo_002_rest_213=projected_todo_002_chunk_213.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_213 : projected_todo_002_rest_213=projected_todo_002_chunk_213++projected_todo_002_rest_214.
Proof. rewrite -projected_todo_002_head_213. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_213)). Qed.
Definition projected_todo_002_rest_215 := drop 128 projected_todo_002_rest_214.
Definition projected_todo_002_chunk_214 := Eval lazy in take 128 projected_todo_002_rest_214.
Lemma projected_todo_002_head_214 : take 128 projected_todo_002_rest_214=projected_todo_002_chunk_214.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_214 : projected_todo_002_rest_214=projected_todo_002_chunk_214++projected_todo_002_rest_215.
Proof. rewrite -projected_todo_002_head_214. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_214)). Qed.
Definition projected_todo_002_rest_216 := drop 128 projected_todo_002_rest_215.
Definition projected_todo_002_chunk_215 := Eval lazy in take 128 projected_todo_002_rest_215.
Lemma projected_todo_002_head_215 : take 128 projected_todo_002_rest_215=projected_todo_002_chunk_215.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_215 : projected_todo_002_rest_215=projected_todo_002_chunk_215++projected_todo_002_rest_216.
Proof. rewrite -projected_todo_002_head_215. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_215)). Qed.
Definition projected_todo_002_rest_217 := drop 128 projected_todo_002_rest_216.
Definition projected_todo_002_chunk_216 := Eval lazy in take 128 projected_todo_002_rest_216.
Lemma projected_todo_002_head_216 : take 128 projected_todo_002_rest_216=projected_todo_002_chunk_216.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_216 : projected_todo_002_rest_216=projected_todo_002_chunk_216++projected_todo_002_rest_217.
Proof. rewrite -projected_todo_002_head_216. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_216)). Qed.
Definition projected_todo_002_rest_218 := drop 128 projected_todo_002_rest_217.
Definition projected_todo_002_chunk_217 := Eval lazy in take 128 projected_todo_002_rest_217.
Lemma projected_todo_002_head_217 : take 128 projected_todo_002_rest_217=projected_todo_002_chunk_217.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_217 : projected_todo_002_rest_217=projected_todo_002_chunk_217++projected_todo_002_rest_218.
Proof. rewrite -projected_todo_002_head_217. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_217)). Qed.
Definition projected_todo_002_rest_219 := drop 128 projected_todo_002_rest_218.
Definition projected_todo_002_chunk_218 := Eval lazy in take 128 projected_todo_002_rest_218.
Lemma projected_todo_002_head_218 : take 128 projected_todo_002_rest_218=projected_todo_002_chunk_218.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_218 : projected_todo_002_rest_218=projected_todo_002_chunk_218++projected_todo_002_rest_219.
Proof. rewrite -projected_todo_002_head_218. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_218)). Qed.
Definition projected_todo_002_rest_220 := drop 128 projected_todo_002_rest_219.
Definition projected_todo_002_chunk_219 := Eval lazy in take 128 projected_todo_002_rest_219.
Lemma projected_todo_002_head_219 : take 128 projected_todo_002_rest_219=projected_todo_002_chunk_219.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_219 : projected_todo_002_rest_219=projected_todo_002_chunk_219++projected_todo_002_rest_220.
Proof. rewrite -projected_todo_002_head_219. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_219)). Qed.
Definition projected_todo_002_rest_221 := drop 128 projected_todo_002_rest_220.
Definition projected_todo_002_chunk_220 := Eval lazy in take 128 projected_todo_002_rest_220.
Lemma projected_todo_002_head_220 : take 128 projected_todo_002_rest_220=projected_todo_002_chunk_220.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_220 : projected_todo_002_rest_220=projected_todo_002_chunk_220++projected_todo_002_rest_221.
Proof. rewrite -projected_todo_002_head_220. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_220)). Qed.
Definition projected_todo_002_rest_222 := drop 128 projected_todo_002_rest_221.
Definition projected_todo_002_chunk_221 := Eval lazy in take 128 projected_todo_002_rest_221.
Lemma projected_todo_002_head_221 : take 128 projected_todo_002_rest_221=projected_todo_002_chunk_221.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_221 : projected_todo_002_rest_221=projected_todo_002_chunk_221++projected_todo_002_rest_222.
Proof. rewrite -projected_todo_002_head_221. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_221)). Qed.
Definition projected_todo_002_rest_223 := drop 128 projected_todo_002_rest_222.
Definition projected_todo_002_chunk_222 := Eval lazy in take 128 projected_todo_002_rest_222.
Lemma projected_todo_002_head_222 : take 128 projected_todo_002_rest_222=projected_todo_002_chunk_222.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_222 : projected_todo_002_rest_222=projected_todo_002_chunk_222++projected_todo_002_rest_223.
Proof. rewrite -projected_todo_002_head_222. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_222)). Qed.
Definition projected_todo_002_rest_224 := drop 128 projected_todo_002_rest_223.
Definition projected_todo_002_chunk_223 := Eval lazy in take 128 projected_todo_002_rest_223.
Lemma projected_todo_002_head_223 : take 128 projected_todo_002_rest_223=projected_todo_002_chunk_223.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_223 : projected_todo_002_rest_223=projected_todo_002_chunk_223++projected_todo_002_rest_224.
Proof. rewrite -projected_todo_002_head_223. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_223)). Qed.
Definition projected_todo_002_rest_225 := drop 128 projected_todo_002_rest_224.
Definition projected_todo_002_chunk_224 := Eval lazy in take 128 projected_todo_002_rest_224.
Lemma projected_todo_002_head_224 : take 128 projected_todo_002_rest_224=projected_todo_002_chunk_224.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_224 : projected_todo_002_rest_224=projected_todo_002_chunk_224++projected_todo_002_rest_225.
Proof. rewrite -projected_todo_002_head_224. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_224)). Qed.
Definition projected_todo_002_rest_226 := drop 128 projected_todo_002_rest_225.
Definition projected_todo_002_chunk_225 := Eval lazy in take 128 projected_todo_002_rest_225.
Lemma projected_todo_002_head_225 : take 128 projected_todo_002_rest_225=projected_todo_002_chunk_225.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_225 : projected_todo_002_rest_225=projected_todo_002_chunk_225++projected_todo_002_rest_226.
Proof. rewrite -projected_todo_002_head_225. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_225)). Qed.
Definition projected_todo_002_rest_227 := drop 128 projected_todo_002_rest_226.
Definition projected_todo_002_chunk_226 := Eval lazy in take 128 projected_todo_002_rest_226.
Lemma projected_todo_002_head_226 : take 128 projected_todo_002_rest_226=projected_todo_002_chunk_226.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_226 : projected_todo_002_rest_226=projected_todo_002_chunk_226++projected_todo_002_rest_227.
Proof. rewrite -projected_todo_002_head_226. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_226)). Qed.
Definition projected_todo_002_rest_228 := drop 128 projected_todo_002_rest_227.
Definition projected_todo_002_chunk_227 := Eval lazy in take 128 projected_todo_002_rest_227.
Lemma projected_todo_002_head_227 : take 128 projected_todo_002_rest_227=projected_todo_002_chunk_227.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_227 : projected_todo_002_rest_227=projected_todo_002_chunk_227++projected_todo_002_rest_228.
Proof. rewrite -projected_todo_002_head_227. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_227)). Qed.
Definition projected_todo_002_rest_229 := drop 128 projected_todo_002_rest_228.
Definition projected_todo_002_chunk_228 := Eval lazy in take 128 projected_todo_002_rest_228.
Lemma projected_todo_002_head_228 : take 128 projected_todo_002_rest_228=projected_todo_002_chunk_228.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_228 : projected_todo_002_rest_228=projected_todo_002_chunk_228++projected_todo_002_rest_229.
Proof. rewrite -projected_todo_002_head_228. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_228)). Qed.
Definition projected_todo_002_rest_230 := drop 128 projected_todo_002_rest_229.
Definition projected_todo_002_chunk_229 := Eval lazy in take 128 projected_todo_002_rest_229.
Lemma projected_todo_002_head_229 : take 128 projected_todo_002_rest_229=projected_todo_002_chunk_229.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_229 : projected_todo_002_rest_229=projected_todo_002_chunk_229++projected_todo_002_rest_230.
Proof. rewrite -projected_todo_002_head_229. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_229)). Qed.
Definition projected_todo_002_rest_231 := drop 128 projected_todo_002_rest_230.
Definition projected_todo_002_chunk_230 := Eval lazy in take 128 projected_todo_002_rest_230.
Lemma projected_todo_002_head_230 : take 128 projected_todo_002_rest_230=projected_todo_002_chunk_230.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_230 : projected_todo_002_rest_230=projected_todo_002_chunk_230++projected_todo_002_rest_231.
Proof. rewrite -projected_todo_002_head_230. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_230)). Qed.
Definition projected_todo_002_rest_232 := drop 128 projected_todo_002_rest_231.
Definition projected_todo_002_chunk_231 := Eval lazy in take 128 projected_todo_002_rest_231.
Lemma projected_todo_002_head_231 : take 128 projected_todo_002_rest_231=projected_todo_002_chunk_231.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_231 : projected_todo_002_rest_231=projected_todo_002_chunk_231++projected_todo_002_rest_232.
Proof. rewrite -projected_todo_002_head_231. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_231)). Qed.
Definition projected_todo_002_rest_233 := drop 128 projected_todo_002_rest_232.
Definition projected_todo_002_chunk_232 := Eval lazy in take 128 projected_todo_002_rest_232.
Lemma projected_todo_002_head_232 : take 128 projected_todo_002_rest_232=projected_todo_002_chunk_232.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_232 : projected_todo_002_rest_232=projected_todo_002_chunk_232++projected_todo_002_rest_233.
Proof. rewrite -projected_todo_002_head_232. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_232)). Qed.
Definition projected_todo_002_rest_234 := drop 128 projected_todo_002_rest_233.
Definition projected_todo_002_chunk_233 := Eval lazy in take 128 projected_todo_002_rest_233.
Lemma projected_todo_002_head_233 : take 128 projected_todo_002_rest_233=projected_todo_002_chunk_233.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_233 : projected_todo_002_rest_233=projected_todo_002_chunk_233++projected_todo_002_rest_234.
Proof. rewrite -projected_todo_002_head_233. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_233)). Qed.
Definition projected_todo_002_rest_235 := drop 128 projected_todo_002_rest_234.
Definition projected_todo_002_chunk_234 := Eval lazy in take 128 projected_todo_002_rest_234.
Lemma projected_todo_002_head_234 : take 128 projected_todo_002_rest_234=projected_todo_002_chunk_234.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_234 : projected_todo_002_rest_234=projected_todo_002_chunk_234++projected_todo_002_rest_235.
Proof. rewrite -projected_todo_002_head_234. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_234)). Qed.
Definition projected_todo_002_rest_236 := drop 128 projected_todo_002_rest_235.
Definition projected_todo_002_chunk_235 := Eval lazy in take 128 projected_todo_002_rest_235.
Lemma projected_todo_002_head_235 : take 128 projected_todo_002_rest_235=projected_todo_002_chunk_235.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_235 : projected_todo_002_rest_235=projected_todo_002_chunk_235++projected_todo_002_rest_236.
Proof. rewrite -projected_todo_002_head_235. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_235)). Qed.
Definition projected_todo_002_rest_237 := drop 128 projected_todo_002_rest_236.
Definition projected_todo_002_chunk_236 := Eval lazy in take 128 projected_todo_002_rest_236.
Lemma projected_todo_002_head_236 : take 128 projected_todo_002_rest_236=projected_todo_002_chunk_236.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_236 : projected_todo_002_rest_236=projected_todo_002_chunk_236++projected_todo_002_rest_237.
Proof. rewrite -projected_todo_002_head_236. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_236)). Qed.
Definition projected_todo_002_rest_238 := drop 128 projected_todo_002_rest_237.
Definition projected_todo_002_chunk_237 := Eval lazy in take 128 projected_todo_002_rest_237.
Lemma projected_todo_002_head_237 : take 128 projected_todo_002_rest_237=projected_todo_002_chunk_237.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_237 : projected_todo_002_rest_237=projected_todo_002_chunk_237++projected_todo_002_rest_238.
Proof. rewrite -projected_todo_002_head_237. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_237)). Qed.
Definition projected_todo_002_rest_239 := drop 128 projected_todo_002_rest_238.
Definition projected_todo_002_chunk_238 := Eval lazy in take 128 projected_todo_002_rest_238.
Lemma projected_todo_002_head_238 : take 128 projected_todo_002_rest_238=projected_todo_002_chunk_238.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_238 : projected_todo_002_rest_238=projected_todo_002_chunk_238++projected_todo_002_rest_239.
Proof. rewrite -projected_todo_002_head_238. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_238)). Qed.
Definition projected_todo_002_rest_240 := drop 128 projected_todo_002_rest_239.
Definition projected_todo_002_chunk_239 := Eval lazy in take 128 projected_todo_002_rest_239.
Lemma projected_todo_002_head_239 : take 128 projected_todo_002_rest_239=projected_todo_002_chunk_239.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_239 : projected_todo_002_rest_239=projected_todo_002_chunk_239++projected_todo_002_rest_240.
Proof. rewrite -projected_todo_002_head_239. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_239)). Qed.
Definition projected_todo_002_rest_241 := drop 128 projected_todo_002_rest_240.
Definition projected_todo_002_chunk_240 := Eval lazy in take 128 projected_todo_002_rest_240.
Lemma projected_todo_002_head_240 : take 128 projected_todo_002_rest_240=projected_todo_002_chunk_240.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_240 : projected_todo_002_rest_240=projected_todo_002_chunk_240++projected_todo_002_rest_241.
Proof. rewrite -projected_todo_002_head_240. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_240)). Qed.
Definition projected_todo_002_rest_242 := drop 128 projected_todo_002_rest_241.
Definition projected_todo_002_chunk_241 := Eval lazy in take 128 projected_todo_002_rest_241.
Lemma projected_todo_002_head_241 : take 128 projected_todo_002_rest_241=projected_todo_002_chunk_241.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_241 : projected_todo_002_rest_241=projected_todo_002_chunk_241++projected_todo_002_rest_242.
Proof. rewrite -projected_todo_002_head_241. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_241)). Qed.
Definition projected_todo_002_rest_243 := drop 128 projected_todo_002_rest_242.
Definition projected_todo_002_chunk_242 := Eval lazy in take 128 projected_todo_002_rest_242.
Lemma projected_todo_002_head_242 : take 128 projected_todo_002_rest_242=projected_todo_002_chunk_242.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_242 : projected_todo_002_rest_242=projected_todo_002_chunk_242++projected_todo_002_rest_243.
Proof. rewrite -projected_todo_002_head_242. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_242)). Qed.
Definition projected_todo_002_rest_244 := drop 128 projected_todo_002_rest_243.
Definition projected_todo_002_chunk_243 := Eval lazy in take 128 projected_todo_002_rest_243.
Lemma projected_todo_002_head_243 : take 128 projected_todo_002_rest_243=projected_todo_002_chunk_243.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_243 : projected_todo_002_rest_243=projected_todo_002_chunk_243++projected_todo_002_rest_244.
Proof. rewrite -projected_todo_002_head_243. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_243)). Qed.
Definition projected_todo_002_rest_245 := drop 128 projected_todo_002_rest_244.
Definition projected_todo_002_chunk_244 := Eval lazy in take 128 projected_todo_002_rest_244.
Lemma projected_todo_002_head_244 : take 128 projected_todo_002_rest_244=projected_todo_002_chunk_244.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_244 : projected_todo_002_rest_244=projected_todo_002_chunk_244++projected_todo_002_rest_245.
Proof. rewrite -projected_todo_002_head_244. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_244)). Qed.
Definition projected_todo_002_rest_246 := drop 128 projected_todo_002_rest_245.
Definition projected_todo_002_chunk_245 := Eval lazy in take 128 projected_todo_002_rest_245.
Lemma projected_todo_002_head_245 : take 128 projected_todo_002_rest_245=projected_todo_002_chunk_245.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_245 : projected_todo_002_rest_245=projected_todo_002_chunk_245++projected_todo_002_rest_246.
Proof. rewrite -projected_todo_002_head_245. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_245)). Qed.
Definition projected_todo_002_rest_247 := drop 128 projected_todo_002_rest_246.
Definition projected_todo_002_chunk_246 := Eval lazy in take 128 projected_todo_002_rest_246.
Lemma projected_todo_002_head_246 : take 128 projected_todo_002_rest_246=projected_todo_002_chunk_246.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_246 : projected_todo_002_rest_246=projected_todo_002_chunk_246++projected_todo_002_rest_247.
Proof. rewrite -projected_todo_002_head_246. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_246)). Qed.
Definition projected_todo_002_rest_248 := drop 128 projected_todo_002_rest_247.
Definition projected_todo_002_chunk_247 := Eval lazy in take 128 projected_todo_002_rest_247.
Lemma projected_todo_002_head_247 : take 128 projected_todo_002_rest_247=projected_todo_002_chunk_247.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_247 : projected_todo_002_rest_247=projected_todo_002_chunk_247++projected_todo_002_rest_248.
Proof. rewrite -projected_todo_002_head_247. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_247)). Qed.
Definition projected_todo_002_rest_249 := drop 128 projected_todo_002_rest_248.
Definition projected_todo_002_chunk_248 := Eval lazy in take 128 projected_todo_002_rest_248.
Lemma projected_todo_002_head_248 : take 128 projected_todo_002_rest_248=projected_todo_002_chunk_248.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_248 : projected_todo_002_rest_248=projected_todo_002_chunk_248++projected_todo_002_rest_249.
Proof. rewrite -projected_todo_002_head_248. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_248)). Qed.
Definition projected_todo_002_rest_250 := drop 128 projected_todo_002_rest_249.
Definition projected_todo_002_chunk_249 := Eval lazy in take 128 projected_todo_002_rest_249.
Lemma projected_todo_002_head_249 : take 128 projected_todo_002_rest_249=projected_todo_002_chunk_249.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_249 : projected_todo_002_rest_249=projected_todo_002_chunk_249++projected_todo_002_rest_250.
Proof. rewrite -projected_todo_002_head_249. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_249)). Qed.
Definition projected_todo_002_rest_251 := drop 128 projected_todo_002_rest_250.
Definition projected_todo_002_chunk_250 := Eval lazy in take 128 projected_todo_002_rest_250.
Lemma projected_todo_002_head_250 : take 128 projected_todo_002_rest_250=projected_todo_002_chunk_250.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_250 : projected_todo_002_rest_250=projected_todo_002_chunk_250++projected_todo_002_rest_251.
Proof. rewrite -projected_todo_002_head_250. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_250)). Qed.
Definition projected_todo_002_rest_252 := drop 128 projected_todo_002_rest_251.
Definition projected_todo_002_chunk_251 := Eval lazy in take 128 projected_todo_002_rest_251.
Lemma projected_todo_002_head_251 : take 128 projected_todo_002_rest_251=projected_todo_002_chunk_251.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_251 : projected_todo_002_rest_251=projected_todo_002_chunk_251++projected_todo_002_rest_252.
Proof. rewrite -projected_todo_002_head_251. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_251)). Qed.
Definition projected_todo_002_rest_253 := drop 128 projected_todo_002_rest_252.
Definition projected_todo_002_chunk_252 := Eval lazy in take 128 projected_todo_002_rest_252.
Lemma projected_todo_002_head_252 : take 128 projected_todo_002_rest_252=projected_todo_002_chunk_252.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_252 : projected_todo_002_rest_252=projected_todo_002_chunk_252++projected_todo_002_rest_253.
Proof. rewrite -projected_todo_002_head_252. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_252)). Qed.
Definition projected_todo_002_rest_254 := drop 128 projected_todo_002_rest_253.
Definition projected_todo_002_chunk_253 := Eval lazy in take 128 projected_todo_002_rest_253.
Lemma projected_todo_002_head_253 : take 128 projected_todo_002_rest_253=projected_todo_002_chunk_253.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_253 : projected_todo_002_rest_253=projected_todo_002_chunk_253++projected_todo_002_rest_254.
Proof. rewrite -projected_todo_002_head_253. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_253)). Qed.
Definition projected_todo_002_rest_255 := drop 128 projected_todo_002_rest_254.
Definition projected_todo_002_chunk_254 := Eval lazy in take 128 projected_todo_002_rest_254.
Lemma projected_todo_002_head_254 : take 128 projected_todo_002_rest_254=projected_todo_002_chunk_254.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_254 : projected_todo_002_rest_254=projected_todo_002_chunk_254++projected_todo_002_rest_255.
Proof. rewrite -projected_todo_002_head_254. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_254)). Qed.
Definition projected_todo_002_rest_256 := drop 128 projected_todo_002_rest_255.
Definition projected_todo_002_chunk_255 := Eval lazy in take 128 projected_todo_002_rest_255.
Lemma projected_todo_002_head_255 : take 128 projected_todo_002_rest_255=projected_todo_002_chunk_255.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_255 : projected_todo_002_rest_255=projected_todo_002_chunk_255++projected_todo_002_rest_256.
Proof. rewrite -projected_todo_002_head_255. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_255)). Qed.
Definition projected_todo_002_rest_257 := drop 128 projected_todo_002_rest_256.
Definition projected_todo_002_chunk_256 := Eval lazy in take 128 projected_todo_002_rest_256.
Lemma projected_todo_002_head_256 : take 128 projected_todo_002_rest_256=projected_todo_002_chunk_256.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_256 : projected_todo_002_rest_256=projected_todo_002_chunk_256++projected_todo_002_rest_257.
Proof. rewrite -projected_todo_002_head_256. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_256)). Qed.
Definition projected_todo_002_rest_258 := drop 128 projected_todo_002_rest_257.
Definition projected_todo_002_chunk_257 := Eval lazy in take 128 projected_todo_002_rest_257.
Lemma projected_todo_002_head_257 : take 128 projected_todo_002_rest_257=projected_todo_002_chunk_257.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_257 : projected_todo_002_rest_257=projected_todo_002_chunk_257++projected_todo_002_rest_258.
Proof. rewrite -projected_todo_002_head_257. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_257)). Qed.
Definition projected_todo_002_rest_259 := drop 128 projected_todo_002_rest_258.
Definition projected_todo_002_chunk_258 := Eval lazy in take 128 projected_todo_002_rest_258.
Lemma projected_todo_002_head_258 : take 128 projected_todo_002_rest_258=projected_todo_002_chunk_258.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_258 : projected_todo_002_rest_258=projected_todo_002_chunk_258++projected_todo_002_rest_259.
Proof. rewrite -projected_todo_002_head_258. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_258)). Qed.
Definition projected_todo_002_rest_260 := drop 128 projected_todo_002_rest_259.
Definition projected_todo_002_chunk_259 := Eval lazy in take 128 projected_todo_002_rest_259.
Lemma projected_todo_002_head_259 : take 128 projected_todo_002_rest_259=projected_todo_002_chunk_259.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_259 : projected_todo_002_rest_259=projected_todo_002_chunk_259++projected_todo_002_rest_260.
Proof. rewrite -projected_todo_002_head_259. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_259)). Qed.
Definition projected_todo_002_rest_261 := drop 128 projected_todo_002_rest_260.
Definition projected_todo_002_chunk_260 := Eval lazy in take 128 projected_todo_002_rest_260.
Lemma projected_todo_002_head_260 : take 128 projected_todo_002_rest_260=projected_todo_002_chunk_260.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_260 : projected_todo_002_rest_260=projected_todo_002_chunk_260++projected_todo_002_rest_261.
Proof. rewrite -projected_todo_002_head_260. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_260)). Qed.
Definition projected_todo_002_rest_262 := drop 128 projected_todo_002_rest_261.
Definition projected_todo_002_chunk_261 := Eval lazy in take 128 projected_todo_002_rest_261.
Lemma projected_todo_002_head_261 : take 128 projected_todo_002_rest_261=projected_todo_002_chunk_261.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_261 : projected_todo_002_rest_261=projected_todo_002_chunk_261++projected_todo_002_rest_262.
Proof. rewrite -projected_todo_002_head_261. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_261)). Qed.
Definition projected_todo_002_rest_263 := drop 128 projected_todo_002_rest_262.
Definition projected_todo_002_chunk_262 := Eval lazy in take 128 projected_todo_002_rest_262.
Lemma projected_todo_002_head_262 : take 128 projected_todo_002_rest_262=projected_todo_002_chunk_262.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_262 : projected_todo_002_rest_262=projected_todo_002_chunk_262++projected_todo_002_rest_263.
Proof. rewrite -projected_todo_002_head_262. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_262)). Qed.
Definition projected_todo_002_rest_264 := drop 128 projected_todo_002_rest_263.
Definition projected_todo_002_chunk_263 := Eval lazy in take 128 projected_todo_002_rest_263.
Lemma projected_todo_002_head_263 : take 128 projected_todo_002_rest_263=projected_todo_002_chunk_263.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_263 : projected_todo_002_rest_263=projected_todo_002_chunk_263++projected_todo_002_rest_264.
Proof. rewrite -projected_todo_002_head_263. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_263)). Qed.
Definition projected_todo_002_rest_265 := drop 128 projected_todo_002_rest_264.
Definition projected_todo_002_chunk_264 := Eval lazy in take 128 projected_todo_002_rest_264.
Lemma projected_todo_002_head_264 : take 128 projected_todo_002_rest_264=projected_todo_002_chunk_264.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_264 : projected_todo_002_rest_264=projected_todo_002_chunk_264++projected_todo_002_rest_265.
Proof. rewrite -projected_todo_002_head_264. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_264)). Qed.
Definition projected_todo_002_rest_266 := drop 128 projected_todo_002_rest_265.
Definition projected_todo_002_chunk_265 := Eval lazy in take 128 projected_todo_002_rest_265.
Lemma projected_todo_002_head_265 : take 128 projected_todo_002_rest_265=projected_todo_002_chunk_265.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_265 : projected_todo_002_rest_265=projected_todo_002_chunk_265++projected_todo_002_rest_266.
Proof. rewrite -projected_todo_002_head_265. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_265)). Qed.
Definition projected_todo_002_rest_267 := drop 128 projected_todo_002_rest_266.
Definition projected_todo_002_chunk_266 := Eval lazy in take 128 projected_todo_002_rest_266.
Lemma projected_todo_002_head_266 : take 128 projected_todo_002_rest_266=projected_todo_002_chunk_266.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_266 : projected_todo_002_rest_266=projected_todo_002_chunk_266++projected_todo_002_rest_267.
Proof. rewrite -projected_todo_002_head_266. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_266)). Qed.
Definition projected_todo_002_rest_268 := drop 128 projected_todo_002_rest_267.
Definition projected_todo_002_chunk_267 := Eval lazy in take 128 projected_todo_002_rest_267.
Lemma projected_todo_002_head_267 : take 128 projected_todo_002_rest_267=projected_todo_002_chunk_267.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_267 : projected_todo_002_rest_267=projected_todo_002_chunk_267++projected_todo_002_rest_268.
Proof. rewrite -projected_todo_002_head_267. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_267)). Qed.
Definition projected_todo_002_rest_269 := drop 128 projected_todo_002_rest_268.
Definition projected_todo_002_chunk_268 := Eval lazy in take 128 projected_todo_002_rest_268.
Lemma projected_todo_002_head_268 : take 128 projected_todo_002_rest_268=projected_todo_002_chunk_268.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_268 : projected_todo_002_rest_268=projected_todo_002_chunk_268++projected_todo_002_rest_269.
Proof. rewrite -projected_todo_002_head_268. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_268)). Qed.
Definition projected_todo_002_rest_270 := drop 128 projected_todo_002_rest_269.
Definition projected_todo_002_chunk_269 := Eval lazy in take 128 projected_todo_002_rest_269.
Lemma projected_todo_002_head_269 : take 128 projected_todo_002_rest_269=projected_todo_002_chunk_269.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_269 : projected_todo_002_rest_269=projected_todo_002_chunk_269++projected_todo_002_rest_270.
Proof. rewrite -projected_todo_002_head_269. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_269)). Qed.
Definition projected_todo_002_rest_271 := drop 128 projected_todo_002_rest_270.
Definition projected_todo_002_chunk_270 := Eval lazy in take 128 projected_todo_002_rest_270.
Lemma projected_todo_002_head_270 : take 128 projected_todo_002_rest_270=projected_todo_002_chunk_270.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_270 : projected_todo_002_rest_270=projected_todo_002_chunk_270++projected_todo_002_rest_271.
Proof. rewrite -projected_todo_002_head_270. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_270)). Qed.
Definition projected_todo_002_rest_272 := drop 128 projected_todo_002_rest_271.
Definition projected_todo_002_chunk_271 := Eval lazy in take 128 projected_todo_002_rest_271.
Lemma projected_todo_002_head_271 : take 128 projected_todo_002_rest_271=projected_todo_002_chunk_271.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_271 : projected_todo_002_rest_271=projected_todo_002_chunk_271++projected_todo_002_rest_272.
Proof. rewrite -projected_todo_002_head_271. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_271)). Qed.
Definition projected_todo_002_rest_273 := drop 128 projected_todo_002_rest_272.
Definition projected_todo_002_chunk_272 := Eval lazy in take 128 projected_todo_002_rest_272.
Lemma projected_todo_002_head_272 : take 128 projected_todo_002_rest_272=projected_todo_002_chunk_272.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_272 : projected_todo_002_rest_272=projected_todo_002_chunk_272++projected_todo_002_rest_273.
Proof. rewrite -projected_todo_002_head_272. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_272)). Qed.
Definition projected_todo_002_rest_274 := drop 128 projected_todo_002_rest_273.
Definition projected_todo_002_chunk_273 := Eval lazy in take 128 projected_todo_002_rest_273.
Lemma projected_todo_002_head_273 : take 128 projected_todo_002_rest_273=projected_todo_002_chunk_273.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_273 : projected_todo_002_rest_273=projected_todo_002_chunk_273++projected_todo_002_rest_274.
Proof. rewrite -projected_todo_002_head_273. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_273)). Qed.
Definition projected_todo_002_rest_275 := drop 128 projected_todo_002_rest_274.
Definition projected_todo_002_chunk_274 := Eval lazy in take 128 projected_todo_002_rest_274.
Lemma projected_todo_002_head_274 : take 128 projected_todo_002_rest_274=projected_todo_002_chunk_274.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_274 : projected_todo_002_rest_274=projected_todo_002_chunk_274++projected_todo_002_rest_275.
Proof. rewrite -projected_todo_002_head_274. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_274)). Qed.
Definition projected_todo_002_rest_276 := drop 128 projected_todo_002_rest_275.
Definition projected_todo_002_chunk_275 := Eval lazy in take 128 projected_todo_002_rest_275.
Lemma projected_todo_002_head_275 : take 128 projected_todo_002_rest_275=projected_todo_002_chunk_275.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_275 : projected_todo_002_rest_275=projected_todo_002_chunk_275++projected_todo_002_rest_276.
Proof. rewrite -projected_todo_002_head_275. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_275)). Qed.
Definition projected_todo_002_rest_277 := drop 128 projected_todo_002_rest_276.
Definition projected_todo_002_chunk_276 := Eval lazy in take 128 projected_todo_002_rest_276.
Lemma projected_todo_002_head_276 : take 128 projected_todo_002_rest_276=projected_todo_002_chunk_276.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_276 : projected_todo_002_rest_276=projected_todo_002_chunk_276++projected_todo_002_rest_277.
Proof. rewrite -projected_todo_002_head_276. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_276)). Qed.
Definition projected_todo_002_rest_278 := drop 128 projected_todo_002_rest_277.
Definition projected_todo_002_chunk_277 := Eval lazy in take 128 projected_todo_002_rest_277.
Lemma projected_todo_002_head_277 : take 128 projected_todo_002_rest_277=projected_todo_002_chunk_277.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_277 : projected_todo_002_rest_277=projected_todo_002_chunk_277++projected_todo_002_rest_278.
Proof. rewrite -projected_todo_002_head_277. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_277)). Qed.
Definition projected_todo_002_rest_279 := drop 128 projected_todo_002_rest_278.
Definition projected_todo_002_chunk_278 := Eval lazy in take 128 projected_todo_002_rest_278.
Lemma projected_todo_002_head_278 : take 128 projected_todo_002_rest_278=projected_todo_002_chunk_278.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_278 : projected_todo_002_rest_278=projected_todo_002_chunk_278++projected_todo_002_rest_279.
Proof. rewrite -projected_todo_002_head_278. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_278)). Qed.
Definition projected_todo_002_rest_280 := drop 128 projected_todo_002_rest_279.
Definition projected_todo_002_chunk_279 := Eval lazy in take 128 projected_todo_002_rest_279.
Lemma projected_todo_002_head_279 : take 128 projected_todo_002_rest_279=projected_todo_002_chunk_279.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_279 : projected_todo_002_rest_279=projected_todo_002_chunk_279++projected_todo_002_rest_280.
Proof. rewrite -projected_todo_002_head_279. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_279)). Qed.
Definition projected_todo_002_rest_281 := drop 128 projected_todo_002_rest_280.
Definition projected_todo_002_chunk_280 := Eval lazy in take 128 projected_todo_002_rest_280.
Lemma projected_todo_002_head_280 : take 128 projected_todo_002_rest_280=projected_todo_002_chunk_280.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_280 : projected_todo_002_rest_280=projected_todo_002_chunk_280++projected_todo_002_rest_281.
Proof. rewrite -projected_todo_002_head_280. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_280)). Qed.
Definition projected_todo_002_rest_282 := drop 128 projected_todo_002_rest_281.
Definition projected_todo_002_chunk_281 := Eval lazy in take 128 projected_todo_002_rest_281.
Lemma projected_todo_002_head_281 : take 128 projected_todo_002_rest_281=projected_todo_002_chunk_281.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_281 : projected_todo_002_rest_281=projected_todo_002_chunk_281++projected_todo_002_rest_282.
Proof. rewrite -projected_todo_002_head_281. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_281)). Qed.
Definition projected_todo_002_rest_283 := drop 128 projected_todo_002_rest_282.
Definition projected_todo_002_chunk_282 := Eval lazy in take 128 projected_todo_002_rest_282.
Lemma projected_todo_002_head_282 : take 128 projected_todo_002_rest_282=projected_todo_002_chunk_282.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_282 : projected_todo_002_rest_282=projected_todo_002_chunk_282++projected_todo_002_rest_283.
Proof. rewrite -projected_todo_002_head_282. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_282)). Qed.
Definition projected_todo_002_rest_284 := drop 128 projected_todo_002_rest_283.
Definition projected_todo_002_chunk_283 := Eval lazy in take 128 projected_todo_002_rest_283.
Lemma projected_todo_002_head_283 : take 128 projected_todo_002_rest_283=projected_todo_002_chunk_283.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_283 : projected_todo_002_rest_283=projected_todo_002_chunk_283++projected_todo_002_rest_284.
Proof. rewrite -projected_todo_002_head_283. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_283)). Qed.
Definition projected_todo_002_rest_285 := drop 128 projected_todo_002_rest_284.
Definition projected_todo_002_chunk_284 := Eval lazy in take 128 projected_todo_002_rest_284.
Lemma projected_todo_002_head_284 : take 128 projected_todo_002_rest_284=projected_todo_002_chunk_284.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_284 : projected_todo_002_rest_284=projected_todo_002_chunk_284++projected_todo_002_rest_285.
Proof. rewrite -projected_todo_002_head_284. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_284)). Qed.
Definition projected_todo_002_rest_286 := drop 128 projected_todo_002_rest_285.
Definition projected_todo_002_chunk_285 := Eval lazy in take 128 projected_todo_002_rest_285.
Lemma projected_todo_002_head_285 : take 128 projected_todo_002_rest_285=projected_todo_002_chunk_285.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_285 : projected_todo_002_rest_285=projected_todo_002_chunk_285++projected_todo_002_rest_286.
Proof. rewrite -projected_todo_002_head_285. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_285)). Qed.
Definition projected_todo_002_rest_287 := drop 128 projected_todo_002_rest_286.
Definition projected_todo_002_chunk_286 := Eval lazy in take 128 projected_todo_002_rest_286.
Lemma projected_todo_002_head_286 : take 128 projected_todo_002_rest_286=projected_todo_002_chunk_286.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_286 : projected_todo_002_rest_286=projected_todo_002_chunk_286++projected_todo_002_rest_287.
Proof. rewrite -projected_todo_002_head_286. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_286)). Qed.
Definition projected_todo_002_rest_288 := drop 128 projected_todo_002_rest_287.
Definition projected_todo_002_chunk_287 := Eval lazy in take 128 projected_todo_002_rest_287.
Lemma projected_todo_002_head_287 : take 128 projected_todo_002_rest_287=projected_todo_002_chunk_287.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_287 : projected_todo_002_rest_287=projected_todo_002_chunk_287++projected_todo_002_rest_288.
Proof. rewrite -projected_todo_002_head_287. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_287)). Qed.
Definition projected_todo_002_rest_289 := drop 128 projected_todo_002_rest_288.
Definition projected_todo_002_chunk_288 := Eval lazy in take 128 projected_todo_002_rest_288.
Lemma projected_todo_002_head_288 : take 128 projected_todo_002_rest_288=projected_todo_002_chunk_288.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_288 : projected_todo_002_rest_288=projected_todo_002_chunk_288++projected_todo_002_rest_289.
Proof. rewrite -projected_todo_002_head_288. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_288)). Qed.
Definition projected_todo_002_rest_290 := drop 128 projected_todo_002_rest_289.
Definition projected_todo_002_chunk_289 := Eval lazy in take 128 projected_todo_002_rest_289.
Lemma projected_todo_002_head_289 : take 128 projected_todo_002_rest_289=projected_todo_002_chunk_289.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_289 : projected_todo_002_rest_289=projected_todo_002_chunk_289++projected_todo_002_rest_290.
Proof. rewrite -projected_todo_002_head_289. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_289)). Qed.
Definition projected_todo_002_rest_291 := drop 128 projected_todo_002_rest_290.
Definition projected_todo_002_chunk_290 := Eval lazy in take 128 projected_todo_002_rest_290.
Lemma projected_todo_002_head_290 : take 128 projected_todo_002_rest_290=projected_todo_002_chunk_290.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_290 : projected_todo_002_rest_290=projected_todo_002_chunk_290++projected_todo_002_rest_291.
Proof. rewrite -projected_todo_002_head_290. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_290)). Qed.
Definition projected_todo_002_rest_292 := drop 128 projected_todo_002_rest_291.
Definition projected_todo_002_chunk_291 := Eval lazy in take 128 projected_todo_002_rest_291.
Lemma projected_todo_002_head_291 : take 128 projected_todo_002_rest_291=projected_todo_002_chunk_291.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_291 : projected_todo_002_rest_291=projected_todo_002_chunk_291++projected_todo_002_rest_292.
Proof. rewrite -projected_todo_002_head_291. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_291)). Qed.
Definition projected_todo_002_rest_293 := drop 128 projected_todo_002_rest_292.
Definition projected_todo_002_chunk_292 := Eval lazy in take 128 projected_todo_002_rest_292.
Lemma projected_todo_002_head_292 : take 128 projected_todo_002_rest_292=projected_todo_002_chunk_292.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_292 : projected_todo_002_rest_292=projected_todo_002_chunk_292++projected_todo_002_rest_293.
Proof. rewrite -projected_todo_002_head_292. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_292)). Qed.
Definition projected_todo_002_rest_294 := drop 128 projected_todo_002_rest_293.
Definition projected_todo_002_chunk_293 := Eval lazy in take 128 projected_todo_002_rest_293.
Lemma projected_todo_002_head_293 : take 128 projected_todo_002_rest_293=projected_todo_002_chunk_293.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_293 : projected_todo_002_rest_293=projected_todo_002_chunk_293++projected_todo_002_rest_294.
Proof. rewrite -projected_todo_002_head_293. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_293)). Qed.
Definition projected_todo_002_rest_295 := drop 128 projected_todo_002_rest_294.
Definition projected_todo_002_chunk_294 := Eval lazy in take 128 projected_todo_002_rest_294.
Lemma projected_todo_002_head_294 : take 128 projected_todo_002_rest_294=projected_todo_002_chunk_294.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_294 : projected_todo_002_rest_294=projected_todo_002_chunk_294++projected_todo_002_rest_295.
Proof. rewrite -projected_todo_002_head_294. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_294)). Qed.
Definition projected_todo_002_rest_296 := drop 128 projected_todo_002_rest_295.
Definition projected_todo_002_chunk_295 := Eval lazy in take 128 projected_todo_002_rest_295.
Lemma projected_todo_002_head_295 : take 128 projected_todo_002_rest_295=projected_todo_002_chunk_295.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_295 : projected_todo_002_rest_295=projected_todo_002_chunk_295++projected_todo_002_rest_296.
Proof. rewrite -projected_todo_002_head_295. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_295)). Qed.
Definition projected_todo_002_rest_297 := drop 128 projected_todo_002_rest_296.
Definition projected_todo_002_chunk_296 := Eval lazy in take 128 projected_todo_002_rest_296.
Lemma projected_todo_002_head_296 : take 128 projected_todo_002_rest_296=projected_todo_002_chunk_296.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_296 : projected_todo_002_rest_296=projected_todo_002_chunk_296++projected_todo_002_rest_297.
Proof. rewrite -projected_todo_002_head_296. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_296)). Qed.
Definition projected_todo_002_rest_298 := drop 128 projected_todo_002_rest_297.
Definition projected_todo_002_chunk_297 := Eval lazy in take 128 projected_todo_002_rest_297.
Lemma projected_todo_002_head_297 : take 128 projected_todo_002_rest_297=projected_todo_002_chunk_297.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_297 : projected_todo_002_rest_297=projected_todo_002_chunk_297++projected_todo_002_rest_298.
Proof. rewrite -projected_todo_002_head_297. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_297)). Qed.
Definition projected_todo_002_rest_299 := drop 128 projected_todo_002_rest_298.
Definition projected_todo_002_chunk_298 := Eval lazy in take 128 projected_todo_002_rest_298.
Lemma projected_todo_002_head_298 : take 128 projected_todo_002_rest_298=projected_todo_002_chunk_298.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_298 : projected_todo_002_rest_298=projected_todo_002_chunk_298++projected_todo_002_rest_299.
Proof. rewrite -projected_todo_002_head_298. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_298)). Qed.
Definition projected_todo_002_rest_300 := drop 128 projected_todo_002_rest_299.
Definition projected_todo_002_chunk_299 := Eval lazy in take 128 projected_todo_002_rest_299.
Lemma projected_todo_002_head_299 : take 128 projected_todo_002_rest_299=projected_todo_002_chunk_299.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_299 : projected_todo_002_rest_299=projected_todo_002_chunk_299++projected_todo_002_rest_300.
Proof. rewrite -projected_todo_002_head_299. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_299)). Qed.
Definition projected_todo_002_rest_301 := drop 128 projected_todo_002_rest_300.
Definition projected_todo_002_chunk_300 := Eval lazy in take 128 projected_todo_002_rest_300.
Lemma projected_todo_002_head_300 : take 128 projected_todo_002_rest_300=projected_todo_002_chunk_300.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_300 : projected_todo_002_rest_300=projected_todo_002_chunk_300++projected_todo_002_rest_301.
Proof. rewrite -projected_todo_002_head_300. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_300)). Qed.
Definition projected_todo_002_rest_302 := drop 128 projected_todo_002_rest_301.
Definition projected_todo_002_chunk_301 := Eval lazy in take 128 projected_todo_002_rest_301.
Lemma projected_todo_002_head_301 : take 128 projected_todo_002_rest_301=projected_todo_002_chunk_301.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_301 : projected_todo_002_rest_301=projected_todo_002_chunk_301++projected_todo_002_rest_302.
Proof. rewrite -projected_todo_002_head_301. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_301)). Qed.
Definition projected_todo_002_rest_303 := drop 128 projected_todo_002_rest_302.
Definition projected_todo_002_chunk_302 := Eval lazy in take 128 projected_todo_002_rest_302.
Lemma projected_todo_002_head_302 : take 128 projected_todo_002_rest_302=projected_todo_002_chunk_302.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_302 : projected_todo_002_rest_302=projected_todo_002_chunk_302++projected_todo_002_rest_303.
Proof. rewrite -projected_todo_002_head_302. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_302)). Qed.
Definition projected_todo_002_rest_304 := drop 128 projected_todo_002_rest_303.
Definition projected_todo_002_chunk_303 := Eval lazy in take 128 projected_todo_002_rest_303.
Lemma projected_todo_002_head_303 : take 128 projected_todo_002_rest_303=projected_todo_002_chunk_303.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_303 : projected_todo_002_rest_303=projected_todo_002_chunk_303++projected_todo_002_rest_304.
Proof. rewrite -projected_todo_002_head_303. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_303)). Qed.
Definition projected_todo_002_rest_305 := drop 128 projected_todo_002_rest_304.
Definition projected_todo_002_chunk_304 := Eval lazy in take 128 projected_todo_002_rest_304.
Lemma projected_todo_002_head_304 : take 128 projected_todo_002_rest_304=projected_todo_002_chunk_304.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_304 : projected_todo_002_rest_304=projected_todo_002_chunk_304++projected_todo_002_rest_305.
Proof. rewrite -projected_todo_002_head_304. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_304)). Qed.
Definition projected_todo_002_rest_306 := drop 128 projected_todo_002_rest_305.
Definition projected_todo_002_chunk_305 := Eval lazy in take 128 projected_todo_002_rest_305.
Lemma projected_todo_002_head_305 : take 128 projected_todo_002_rest_305=projected_todo_002_chunk_305.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_305 : projected_todo_002_rest_305=projected_todo_002_chunk_305++projected_todo_002_rest_306.
Proof. rewrite -projected_todo_002_head_305. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_305)). Qed.
Definition projected_todo_002_rest_307 := drop 128 projected_todo_002_rest_306.
Definition projected_todo_002_chunk_306 := Eval lazy in take 128 projected_todo_002_rest_306.
Lemma projected_todo_002_head_306 : take 128 projected_todo_002_rest_306=projected_todo_002_chunk_306.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_306 : projected_todo_002_rest_306=projected_todo_002_chunk_306++projected_todo_002_rest_307.
Proof. rewrite -projected_todo_002_head_306. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_306)). Qed.
Definition projected_todo_002_rest_308 := drop 128 projected_todo_002_rest_307.
Definition projected_todo_002_chunk_307 := Eval lazy in take 128 projected_todo_002_rest_307.
Lemma projected_todo_002_head_307 : take 128 projected_todo_002_rest_307=projected_todo_002_chunk_307.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_307 : projected_todo_002_rest_307=projected_todo_002_chunk_307++projected_todo_002_rest_308.
Proof. rewrite -projected_todo_002_head_307. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_307)). Qed.
Definition projected_todo_002_rest_309 := drop 128 projected_todo_002_rest_308.
Definition projected_todo_002_chunk_308 := Eval lazy in take 128 projected_todo_002_rest_308.
Lemma projected_todo_002_head_308 : take 128 projected_todo_002_rest_308=projected_todo_002_chunk_308.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_308 : projected_todo_002_rest_308=projected_todo_002_chunk_308++projected_todo_002_rest_309.
Proof. rewrite -projected_todo_002_head_308. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_308)). Qed.
Definition projected_todo_002_rest_310 := drop 128 projected_todo_002_rest_309.
Definition projected_todo_002_chunk_309 := Eval lazy in take 128 projected_todo_002_rest_309.
Lemma projected_todo_002_head_309 : take 128 projected_todo_002_rest_309=projected_todo_002_chunk_309.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_309 : projected_todo_002_rest_309=projected_todo_002_chunk_309++projected_todo_002_rest_310.
Proof. rewrite -projected_todo_002_head_309. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_309)). Qed.
Definition projected_todo_002_rest_311 := drop 128 projected_todo_002_rest_310.
Definition projected_todo_002_chunk_310 := Eval lazy in take 128 projected_todo_002_rest_310.
Lemma projected_todo_002_head_310 : take 128 projected_todo_002_rest_310=projected_todo_002_chunk_310.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_310 : projected_todo_002_rest_310=projected_todo_002_chunk_310++projected_todo_002_rest_311.
Proof. rewrite -projected_todo_002_head_310. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_310)). Qed.
Definition projected_todo_002_rest_312 := drop 128 projected_todo_002_rest_311.
Definition projected_todo_002_chunk_311 := Eval lazy in take 128 projected_todo_002_rest_311.
Lemma projected_todo_002_head_311 : take 128 projected_todo_002_rest_311=projected_todo_002_chunk_311.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_311 : projected_todo_002_rest_311=projected_todo_002_chunk_311++projected_todo_002_rest_312.
Proof. rewrite -projected_todo_002_head_311. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_311)). Qed.
Definition projected_todo_002_rest_313 := drop 128 projected_todo_002_rest_312.
Definition projected_todo_002_chunk_312 := Eval lazy in take 128 projected_todo_002_rest_312.
Lemma projected_todo_002_head_312 : take 128 projected_todo_002_rest_312=projected_todo_002_chunk_312.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_312 : projected_todo_002_rest_312=projected_todo_002_chunk_312++projected_todo_002_rest_313.
Proof. rewrite -projected_todo_002_head_312. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_312)). Qed.
Definition projected_todo_002_rest_314 := drop 128 projected_todo_002_rest_313.
Definition projected_todo_002_chunk_313 := Eval lazy in take 128 projected_todo_002_rest_313.
Lemma projected_todo_002_head_313 : take 128 projected_todo_002_rest_313=projected_todo_002_chunk_313.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_313 : projected_todo_002_rest_313=projected_todo_002_chunk_313++projected_todo_002_rest_314.
Proof. rewrite -projected_todo_002_head_313. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_313)). Qed.
Definition projected_todo_002_rest_315 := drop 128 projected_todo_002_rest_314.
Definition projected_todo_002_chunk_314 := Eval lazy in take 128 projected_todo_002_rest_314.
Lemma projected_todo_002_head_314 : take 128 projected_todo_002_rest_314=projected_todo_002_chunk_314.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_314 : projected_todo_002_rest_314=projected_todo_002_chunk_314++projected_todo_002_rest_315.
Proof. rewrite -projected_todo_002_head_314. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_314)). Qed.
Definition projected_todo_002_rest_316 := drop 128 projected_todo_002_rest_315.
Definition projected_todo_002_chunk_315 := Eval lazy in take 128 projected_todo_002_rest_315.
Lemma projected_todo_002_head_315 : take 128 projected_todo_002_rest_315=projected_todo_002_chunk_315.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_315 : projected_todo_002_rest_315=projected_todo_002_chunk_315++projected_todo_002_rest_316.
Proof. rewrite -projected_todo_002_head_315. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_315)). Qed.
Definition projected_todo_002_rest_317 := drop 128 projected_todo_002_rest_316.
Definition projected_todo_002_chunk_316 := Eval lazy in take 128 projected_todo_002_rest_316.
Lemma projected_todo_002_head_316 : take 128 projected_todo_002_rest_316=projected_todo_002_chunk_316.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_316 : projected_todo_002_rest_316=projected_todo_002_chunk_316++projected_todo_002_rest_317.
Proof. rewrite -projected_todo_002_head_316. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_316)). Qed.
Definition projected_todo_002_rest_318 := drop 128 projected_todo_002_rest_317.
Definition projected_todo_002_chunk_317 := Eval lazy in take 128 projected_todo_002_rest_317.
Lemma projected_todo_002_head_317 : take 128 projected_todo_002_rest_317=projected_todo_002_chunk_317.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_317 : projected_todo_002_rest_317=projected_todo_002_chunk_317++projected_todo_002_rest_318.
Proof. rewrite -projected_todo_002_head_317. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_317)). Qed.
Definition projected_todo_002_rest_319 := drop 128 projected_todo_002_rest_318.
Definition projected_todo_002_chunk_318 := Eval lazy in take 128 projected_todo_002_rest_318.
Lemma projected_todo_002_head_318 : take 128 projected_todo_002_rest_318=projected_todo_002_chunk_318.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_318 : projected_todo_002_rest_318=projected_todo_002_chunk_318++projected_todo_002_rest_319.
Proof. rewrite -projected_todo_002_head_318. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_318)). Qed.
Definition projected_todo_002_rest_320 := drop 128 projected_todo_002_rest_319.
Definition projected_todo_002_chunk_319 := Eval lazy in take 128 projected_todo_002_rest_319.
Lemma projected_todo_002_head_319 : take 128 projected_todo_002_rest_319=projected_todo_002_chunk_319.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_319 : projected_todo_002_rest_319=projected_todo_002_chunk_319++projected_todo_002_rest_320.
Proof. rewrite -projected_todo_002_head_319. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_319)). Qed.
Definition projected_todo_002_rest_321 := drop 128 projected_todo_002_rest_320.
Definition projected_todo_002_chunk_320 := Eval lazy in take 128 projected_todo_002_rest_320.
Lemma projected_todo_002_head_320 : take 128 projected_todo_002_rest_320=projected_todo_002_chunk_320.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_320 : projected_todo_002_rest_320=projected_todo_002_chunk_320++projected_todo_002_rest_321.
Proof. rewrite -projected_todo_002_head_320. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_320)). Qed.
Definition projected_todo_002_rest_322 := drop 128 projected_todo_002_rest_321.
Definition projected_todo_002_chunk_321 := Eval lazy in take 128 projected_todo_002_rest_321.
Lemma projected_todo_002_head_321 : take 128 projected_todo_002_rest_321=projected_todo_002_chunk_321.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_321 : projected_todo_002_rest_321=projected_todo_002_chunk_321++projected_todo_002_rest_322.
Proof. rewrite -projected_todo_002_head_321. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_321)). Qed.
Definition projected_todo_002_rest_323 := drop 128 projected_todo_002_rest_322.
Definition projected_todo_002_chunk_322 := Eval lazy in take 128 projected_todo_002_rest_322.
Lemma projected_todo_002_head_322 : take 128 projected_todo_002_rest_322=projected_todo_002_chunk_322.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_322 : projected_todo_002_rest_322=projected_todo_002_chunk_322++projected_todo_002_rest_323.
Proof. rewrite -projected_todo_002_head_322. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_322)). Qed.
Definition projected_todo_002_rest_324 := drop 128 projected_todo_002_rest_323.
Definition projected_todo_002_chunk_323 := Eval lazy in take 128 projected_todo_002_rest_323.
Lemma projected_todo_002_head_323 : take 128 projected_todo_002_rest_323=projected_todo_002_chunk_323.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_323 : projected_todo_002_rest_323=projected_todo_002_chunk_323++projected_todo_002_rest_324.
Proof. rewrite -projected_todo_002_head_323. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_323)). Qed.
Definition projected_todo_002_rest_325 := drop 128 projected_todo_002_rest_324.
Definition projected_todo_002_chunk_324 := Eval lazy in take 128 projected_todo_002_rest_324.
Lemma projected_todo_002_head_324 : take 128 projected_todo_002_rest_324=projected_todo_002_chunk_324.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_324 : projected_todo_002_rest_324=projected_todo_002_chunk_324++projected_todo_002_rest_325.
Proof. rewrite -projected_todo_002_head_324. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_324)). Qed.
Definition projected_todo_002_rest_326 := drop 128 projected_todo_002_rest_325.
Definition projected_todo_002_chunk_325 := Eval lazy in take 128 projected_todo_002_rest_325.
Lemma projected_todo_002_head_325 : take 128 projected_todo_002_rest_325=projected_todo_002_chunk_325.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_325 : projected_todo_002_rest_325=projected_todo_002_chunk_325++projected_todo_002_rest_326.
Proof. rewrite -projected_todo_002_head_325. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_325)). Qed.
Definition projected_todo_002_rest_327 := drop 128 projected_todo_002_rest_326.
Definition projected_todo_002_chunk_326 := Eval lazy in take 128 projected_todo_002_rest_326.
Lemma projected_todo_002_head_326 : take 128 projected_todo_002_rest_326=projected_todo_002_chunk_326.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_326 : projected_todo_002_rest_326=projected_todo_002_chunk_326++projected_todo_002_rest_327.
Proof. rewrite -projected_todo_002_head_326. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_326)). Qed.
Definition projected_todo_002_rest_328 := drop 128 projected_todo_002_rest_327.
Definition projected_todo_002_chunk_327 := Eval lazy in take 128 projected_todo_002_rest_327.
Lemma projected_todo_002_head_327 : take 128 projected_todo_002_rest_327=projected_todo_002_chunk_327.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_327 : projected_todo_002_rest_327=projected_todo_002_chunk_327++projected_todo_002_rest_328.
Proof. rewrite -projected_todo_002_head_327. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_327)). Qed.
Definition projected_todo_002_rest_329 := drop 128 projected_todo_002_rest_328.
Definition projected_todo_002_chunk_328 := Eval lazy in take 128 projected_todo_002_rest_328.
Lemma projected_todo_002_head_328 : take 128 projected_todo_002_rest_328=projected_todo_002_chunk_328.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_328 : projected_todo_002_rest_328=projected_todo_002_chunk_328++projected_todo_002_rest_329.
Proof. rewrite -projected_todo_002_head_328. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_328)). Qed.
Definition projected_todo_002_rest_330 := drop 128 projected_todo_002_rest_329.
Definition projected_todo_002_chunk_329 := Eval lazy in take 128 projected_todo_002_rest_329.
Lemma projected_todo_002_head_329 : take 128 projected_todo_002_rest_329=projected_todo_002_chunk_329.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_329 : projected_todo_002_rest_329=projected_todo_002_chunk_329++projected_todo_002_rest_330.
Proof. rewrite -projected_todo_002_head_329. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_329)). Qed.
Definition projected_todo_002_rest_331 := drop 128 projected_todo_002_rest_330.
Definition projected_todo_002_chunk_330 := Eval lazy in take 128 projected_todo_002_rest_330.
Lemma projected_todo_002_head_330 : take 128 projected_todo_002_rest_330=projected_todo_002_chunk_330.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_330 : projected_todo_002_rest_330=projected_todo_002_chunk_330++projected_todo_002_rest_331.
Proof. rewrite -projected_todo_002_head_330. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_330)). Qed.
Definition projected_todo_002_rest_332 := drop 128 projected_todo_002_rest_331.
Definition projected_todo_002_chunk_331 := Eval lazy in take 128 projected_todo_002_rest_331.
Lemma projected_todo_002_head_331 : take 128 projected_todo_002_rest_331=projected_todo_002_chunk_331.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_331 : projected_todo_002_rest_331=projected_todo_002_chunk_331++projected_todo_002_rest_332.
Proof. rewrite -projected_todo_002_head_331. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_331)). Qed.
Definition projected_todo_002_rest_333 := drop 128 projected_todo_002_rest_332.
Definition projected_todo_002_chunk_332 := Eval lazy in take 128 projected_todo_002_rest_332.
Lemma projected_todo_002_head_332 : take 128 projected_todo_002_rest_332=projected_todo_002_chunk_332.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_332 : projected_todo_002_rest_332=projected_todo_002_chunk_332++projected_todo_002_rest_333.
Proof. rewrite -projected_todo_002_head_332. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_332)). Qed.
Definition projected_todo_002_rest_334 := drop 128 projected_todo_002_rest_333.
Definition projected_todo_002_chunk_333 := Eval lazy in take 128 projected_todo_002_rest_333.
Lemma projected_todo_002_head_333 : take 128 projected_todo_002_rest_333=projected_todo_002_chunk_333.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_333 : projected_todo_002_rest_333=projected_todo_002_chunk_333++projected_todo_002_rest_334.
Proof. rewrite -projected_todo_002_head_333. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_333)). Qed.
Definition projected_todo_002_rest_335 := drop 128 projected_todo_002_rest_334.
Definition projected_todo_002_chunk_334 := Eval lazy in take 128 projected_todo_002_rest_334.
Lemma projected_todo_002_head_334 : take 128 projected_todo_002_rest_334=projected_todo_002_chunk_334.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_334 : projected_todo_002_rest_334=projected_todo_002_chunk_334++projected_todo_002_rest_335.
Proof. rewrite -projected_todo_002_head_334. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_334)). Qed.
Definition projected_todo_002_rest_336 := drop 128 projected_todo_002_rest_335.
Definition projected_todo_002_chunk_335 := Eval lazy in take 128 projected_todo_002_rest_335.
Lemma projected_todo_002_head_335 : take 128 projected_todo_002_rest_335=projected_todo_002_chunk_335.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_335 : projected_todo_002_rest_335=projected_todo_002_chunk_335++projected_todo_002_rest_336.
Proof. rewrite -projected_todo_002_head_335. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_335)). Qed.
Definition projected_todo_002_rest_337 := drop 128 projected_todo_002_rest_336.
Definition projected_todo_002_chunk_336 := Eval lazy in take 128 projected_todo_002_rest_336.
Lemma projected_todo_002_head_336 : take 128 projected_todo_002_rest_336=projected_todo_002_chunk_336.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_336 : projected_todo_002_rest_336=projected_todo_002_chunk_336++projected_todo_002_rest_337.
Proof. rewrite -projected_todo_002_head_336. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_336)). Qed.
Definition projected_todo_002_rest_338 := drop 128 projected_todo_002_rest_337.
Definition projected_todo_002_chunk_337 := Eval lazy in take 128 projected_todo_002_rest_337.
Lemma projected_todo_002_head_337 : take 128 projected_todo_002_rest_337=projected_todo_002_chunk_337.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_337 : projected_todo_002_rest_337=projected_todo_002_chunk_337++projected_todo_002_rest_338.
Proof. rewrite -projected_todo_002_head_337. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_337)). Qed.
Definition projected_todo_002_rest_339 := drop 128 projected_todo_002_rest_338.
Definition projected_todo_002_chunk_338 := Eval lazy in take 128 projected_todo_002_rest_338.
Lemma projected_todo_002_head_338 : take 128 projected_todo_002_rest_338=projected_todo_002_chunk_338.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_338 : projected_todo_002_rest_338=projected_todo_002_chunk_338++projected_todo_002_rest_339.
Proof. rewrite -projected_todo_002_head_338. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_338)). Qed.
Definition projected_todo_002_rest_340 := drop 128 projected_todo_002_rest_339.
Definition projected_todo_002_chunk_339 := Eval lazy in take 128 projected_todo_002_rest_339.
Lemma projected_todo_002_head_339 : take 128 projected_todo_002_rest_339=projected_todo_002_chunk_339.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_339 : projected_todo_002_rest_339=projected_todo_002_chunk_339++projected_todo_002_rest_340.
Proof. rewrite -projected_todo_002_head_339. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_339)). Qed.
Definition projected_todo_002_rest_341 := drop 128 projected_todo_002_rest_340.
Definition projected_todo_002_chunk_340 := Eval lazy in take 128 projected_todo_002_rest_340.
Lemma projected_todo_002_head_340 : take 128 projected_todo_002_rest_340=projected_todo_002_chunk_340.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_340 : projected_todo_002_rest_340=projected_todo_002_chunk_340++projected_todo_002_rest_341.
Proof. rewrite -projected_todo_002_head_340. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_340)). Qed.
Definition projected_todo_002_rest_342 := drop 128 projected_todo_002_rest_341.
Definition projected_todo_002_chunk_341 := Eval lazy in take 128 projected_todo_002_rest_341.
Lemma projected_todo_002_head_341 : take 128 projected_todo_002_rest_341=projected_todo_002_chunk_341.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_341 : projected_todo_002_rest_341=projected_todo_002_chunk_341++projected_todo_002_rest_342.
Proof. rewrite -projected_todo_002_head_341. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_341)). Qed.
Definition projected_todo_002_rest_343 := drop 128 projected_todo_002_rest_342.
Definition projected_todo_002_chunk_342 := Eval lazy in take 128 projected_todo_002_rest_342.
Lemma projected_todo_002_head_342 : take 128 projected_todo_002_rest_342=projected_todo_002_chunk_342.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_342 : projected_todo_002_rest_342=projected_todo_002_chunk_342++projected_todo_002_rest_343.
Proof. rewrite -projected_todo_002_head_342. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_342)). Qed.
Definition projected_todo_002_rest_344 := drop 128 projected_todo_002_rest_343.
Definition projected_todo_002_chunk_343 := Eval lazy in take 128 projected_todo_002_rest_343.
Lemma projected_todo_002_head_343 : take 128 projected_todo_002_rest_343=projected_todo_002_chunk_343.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_343 : projected_todo_002_rest_343=projected_todo_002_chunk_343++projected_todo_002_rest_344.
Proof. rewrite -projected_todo_002_head_343. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_343)). Qed.
Definition projected_todo_002_rest_345 := drop 128 projected_todo_002_rest_344.
Definition projected_todo_002_chunk_344 := Eval lazy in take 128 projected_todo_002_rest_344.
Lemma projected_todo_002_head_344 : take 128 projected_todo_002_rest_344=projected_todo_002_chunk_344.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_344 : projected_todo_002_rest_344=projected_todo_002_chunk_344++projected_todo_002_rest_345.
Proof. rewrite -projected_todo_002_head_344. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_344)). Qed.
Definition projected_todo_002_rest_346 := drop 128 projected_todo_002_rest_345.
Definition projected_todo_002_chunk_345 := Eval lazy in take 128 projected_todo_002_rest_345.
Lemma projected_todo_002_head_345 : take 128 projected_todo_002_rest_345=projected_todo_002_chunk_345.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_345 : projected_todo_002_rest_345=projected_todo_002_chunk_345++projected_todo_002_rest_346.
Proof. rewrite -projected_todo_002_head_345. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_345)). Qed.
Definition projected_todo_002_rest_347 := drop 128 projected_todo_002_rest_346.
Definition projected_todo_002_chunk_346 := Eval lazy in take 128 projected_todo_002_rest_346.
Lemma projected_todo_002_head_346 : take 128 projected_todo_002_rest_346=projected_todo_002_chunk_346.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_346 : projected_todo_002_rest_346=projected_todo_002_chunk_346++projected_todo_002_rest_347.
Proof. rewrite -projected_todo_002_head_346. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_346)). Qed.
Definition projected_todo_002_rest_348 := drop 128 projected_todo_002_rest_347.
Definition projected_todo_002_chunk_347 := Eval lazy in take 128 projected_todo_002_rest_347.
Lemma projected_todo_002_head_347 : take 128 projected_todo_002_rest_347=projected_todo_002_chunk_347.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_347 : projected_todo_002_rest_347=projected_todo_002_chunk_347++projected_todo_002_rest_348.
Proof. rewrite -projected_todo_002_head_347. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_347)). Qed.
Definition projected_todo_002_rest_349 := drop 128 projected_todo_002_rest_348.
Definition projected_todo_002_chunk_348 := Eval lazy in take 128 projected_todo_002_rest_348.
Lemma projected_todo_002_head_348 : take 128 projected_todo_002_rest_348=projected_todo_002_chunk_348.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_348 : projected_todo_002_rest_348=projected_todo_002_chunk_348++projected_todo_002_rest_349.
Proof. rewrite -projected_todo_002_head_348. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_348)). Qed.
Definition projected_todo_002_rest_350 := drop 128 projected_todo_002_rest_349.
Definition projected_todo_002_chunk_349 := Eval lazy in take 128 projected_todo_002_rest_349.
Lemma projected_todo_002_head_349 : take 128 projected_todo_002_rest_349=projected_todo_002_chunk_349.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_349 : projected_todo_002_rest_349=projected_todo_002_chunk_349++projected_todo_002_rest_350.
Proof. rewrite -projected_todo_002_head_349. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_349)). Qed.
Definition projected_todo_002_rest_351 := drop 128 projected_todo_002_rest_350.
Definition projected_todo_002_chunk_350 := Eval lazy in take 128 projected_todo_002_rest_350.
Lemma projected_todo_002_head_350 : take 128 projected_todo_002_rest_350=projected_todo_002_chunk_350.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_350 : projected_todo_002_rest_350=projected_todo_002_chunk_350++projected_todo_002_rest_351.
Proof. rewrite -projected_todo_002_head_350. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_350)). Qed.
Definition projected_todo_002_rest_352 := drop 128 projected_todo_002_rest_351.
Definition projected_todo_002_chunk_351 := Eval lazy in take 128 projected_todo_002_rest_351.
Lemma projected_todo_002_head_351 : take 128 projected_todo_002_rest_351=projected_todo_002_chunk_351.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_351 : projected_todo_002_rest_351=projected_todo_002_chunk_351++projected_todo_002_rest_352.
Proof. rewrite -projected_todo_002_head_351. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_351)). Qed.
Definition projected_todo_002_rest_353 := drop 128 projected_todo_002_rest_352.
Definition projected_todo_002_chunk_352 := Eval lazy in take 128 projected_todo_002_rest_352.
Lemma projected_todo_002_head_352 : take 128 projected_todo_002_rest_352=projected_todo_002_chunk_352.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_352 : projected_todo_002_rest_352=projected_todo_002_chunk_352++projected_todo_002_rest_353.
Proof. rewrite -projected_todo_002_head_352. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_352)). Qed.
Definition projected_todo_002_rest_354 := drop 128 projected_todo_002_rest_353.
Definition projected_todo_002_chunk_353 := Eval lazy in take 128 projected_todo_002_rest_353.
Lemma projected_todo_002_head_353 : take 128 projected_todo_002_rest_353=projected_todo_002_chunk_353.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_353 : projected_todo_002_rest_353=projected_todo_002_chunk_353++projected_todo_002_rest_354.
Proof. rewrite -projected_todo_002_head_353. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_353)). Qed.
Definition projected_todo_002_rest_355 := drop 128 projected_todo_002_rest_354.
Definition projected_todo_002_chunk_354 := Eval lazy in take 128 projected_todo_002_rest_354.
Lemma projected_todo_002_head_354 : take 128 projected_todo_002_rest_354=projected_todo_002_chunk_354.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_354 : projected_todo_002_rest_354=projected_todo_002_chunk_354++projected_todo_002_rest_355.
Proof. rewrite -projected_todo_002_head_354. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_354)). Qed.
Definition projected_todo_002_rest_356 := drop 128 projected_todo_002_rest_355.
Definition projected_todo_002_chunk_355 := Eval lazy in take 128 projected_todo_002_rest_355.
Lemma projected_todo_002_head_355 : take 128 projected_todo_002_rest_355=projected_todo_002_chunk_355.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_355 : projected_todo_002_rest_355=projected_todo_002_chunk_355++projected_todo_002_rest_356.
Proof. rewrite -projected_todo_002_head_355. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_355)). Qed.
Definition projected_todo_002_rest_357 := drop 128 projected_todo_002_rest_356.
Definition projected_todo_002_chunk_356 := Eval lazy in take 128 projected_todo_002_rest_356.
Lemma projected_todo_002_head_356 : take 128 projected_todo_002_rest_356=projected_todo_002_chunk_356.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_356 : projected_todo_002_rest_356=projected_todo_002_chunk_356++projected_todo_002_rest_357.
Proof. rewrite -projected_todo_002_head_356. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_356)). Qed.
Definition projected_todo_002_rest_358 := drop 128 projected_todo_002_rest_357.
Definition projected_todo_002_chunk_357 := Eval lazy in take 128 projected_todo_002_rest_357.
Lemma projected_todo_002_head_357 : take 128 projected_todo_002_rest_357=projected_todo_002_chunk_357.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_357 : projected_todo_002_rest_357=projected_todo_002_chunk_357++projected_todo_002_rest_358.
Proof. rewrite -projected_todo_002_head_357. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_357)). Qed.
Definition projected_todo_002_rest_359 := drop 128 projected_todo_002_rest_358.
Definition projected_todo_002_chunk_358 := Eval lazy in take 128 projected_todo_002_rest_358.
Lemma projected_todo_002_head_358 : take 128 projected_todo_002_rest_358=projected_todo_002_chunk_358.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_358 : projected_todo_002_rest_358=projected_todo_002_chunk_358++projected_todo_002_rest_359.
Proof. rewrite -projected_todo_002_head_358. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_358)). Qed.
Definition projected_todo_002_rest_360 := drop 128 projected_todo_002_rest_359.
Definition projected_todo_002_chunk_359 := Eval lazy in take 128 projected_todo_002_rest_359.
Lemma projected_todo_002_head_359 : take 128 projected_todo_002_rest_359=projected_todo_002_chunk_359.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_359 : projected_todo_002_rest_359=projected_todo_002_chunk_359++projected_todo_002_rest_360.
Proof. rewrite -projected_todo_002_head_359. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_359)). Qed.
Definition projected_todo_002_rest_361 := drop 128 projected_todo_002_rest_360.
Definition projected_todo_002_chunk_360 := Eval lazy in take 128 projected_todo_002_rest_360.
Lemma projected_todo_002_head_360 : take 128 projected_todo_002_rest_360=projected_todo_002_chunk_360.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_360 : projected_todo_002_rest_360=projected_todo_002_chunk_360++projected_todo_002_rest_361.
Proof. rewrite -projected_todo_002_head_360. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_360)). Qed.
Definition projected_todo_002_rest_362 := drop 128 projected_todo_002_rest_361.
Definition projected_todo_002_chunk_361 := Eval lazy in take 128 projected_todo_002_rest_361.
Lemma projected_todo_002_head_361 : take 128 projected_todo_002_rest_361=projected_todo_002_chunk_361.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_361 : projected_todo_002_rest_361=projected_todo_002_chunk_361++projected_todo_002_rest_362.
Proof. rewrite -projected_todo_002_head_361. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_361)). Qed.
Definition projected_todo_002_rest_363 := drop 128 projected_todo_002_rest_362.
Definition projected_todo_002_chunk_362 := Eval lazy in take 128 projected_todo_002_rest_362.
Lemma projected_todo_002_head_362 : take 128 projected_todo_002_rest_362=projected_todo_002_chunk_362.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_362 : projected_todo_002_rest_362=projected_todo_002_chunk_362++projected_todo_002_rest_363.
Proof. rewrite -projected_todo_002_head_362. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_362)). Qed.
Definition projected_todo_002_rest_364 := drop 128 projected_todo_002_rest_363.
Definition projected_todo_002_chunk_363 := Eval lazy in take 128 projected_todo_002_rest_363.
Lemma projected_todo_002_head_363 : take 128 projected_todo_002_rest_363=projected_todo_002_chunk_363.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_363 : projected_todo_002_rest_363=projected_todo_002_chunk_363++projected_todo_002_rest_364.
Proof. rewrite -projected_todo_002_head_363. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_363)). Qed.
Definition projected_todo_002_rest_365 := drop 128 projected_todo_002_rest_364.
Definition projected_todo_002_chunk_364 := Eval lazy in take 128 projected_todo_002_rest_364.
Lemma projected_todo_002_head_364 : take 128 projected_todo_002_rest_364=projected_todo_002_chunk_364.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_364 : projected_todo_002_rest_364=projected_todo_002_chunk_364++projected_todo_002_rest_365.
Proof. rewrite -projected_todo_002_head_364. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_364)). Qed.
Definition projected_todo_002_rest_366 := drop 128 projected_todo_002_rest_365.
Definition projected_todo_002_chunk_365 := Eval lazy in take 128 projected_todo_002_rest_365.
Lemma projected_todo_002_head_365 : take 128 projected_todo_002_rest_365=projected_todo_002_chunk_365.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_365 : projected_todo_002_rest_365=projected_todo_002_chunk_365++projected_todo_002_rest_366.
Proof. rewrite -projected_todo_002_head_365. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_365)). Qed.
Definition projected_todo_002_rest_367 := drop 128 projected_todo_002_rest_366.
Definition projected_todo_002_chunk_366 := Eval lazy in take 128 projected_todo_002_rest_366.
Lemma projected_todo_002_head_366 : take 128 projected_todo_002_rest_366=projected_todo_002_chunk_366.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_366 : projected_todo_002_rest_366=projected_todo_002_chunk_366++projected_todo_002_rest_367.
Proof. rewrite -projected_todo_002_head_366. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_366)). Qed.
Definition projected_todo_002_rest_368 := drop 128 projected_todo_002_rest_367.
Definition projected_todo_002_chunk_367 := Eval lazy in take 128 projected_todo_002_rest_367.
Lemma projected_todo_002_head_367 : take 128 projected_todo_002_rest_367=projected_todo_002_chunk_367.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_367 : projected_todo_002_rest_367=projected_todo_002_chunk_367++projected_todo_002_rest_368.
Proof. rewrite -projected_todo_002_head_367. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_367)). Qed.
Definition projected_todo_002_rest_369 := drop 128 projected_todo_002_rest_368.
Definition projected_todo_002_chunk_368 := Eval lazy in take 128 projected_todo_002_rest_368.
Lemma projected_todo_002_head_368 : take 128 projected_todo_002_rest_368=projected_todo_002_chunk_368.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_368 : projected_todo_002_rest_368=projected_todo_002_chunk_368++projected_todo_002_rest_369.
Proof. rewrite -projected_todo_002_head_368. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_368)). Qed.
Definition projected_todo_002_rest_370 := drop 128 projected_todo_002_rest_369.
Definition projected_todo_002_chunk_369 := Eval lazy in take 128 projected_todo_002_rest_369.
Lemma projected_todo_002_head_369 : take 128 projected_todo_002_rest_369=projected_todo_002_chunk_369.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_369 : projected_todo_002_rest_369=projected_todo_002_chunk_369++projected_todo_002_rest_370.
Proof. rewrite -projected_todo_002_head_369. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_369)). Qed.
Definition projected_todo_002_rest_371 := drop 128 projected_todo_002_rest_370.
Definition projected_todo_002_chunk_370 := Eval lazy in take 128 projected_todo_002_rest_370.
Lemma projected_todo_002_head_370 : take 128 projected_todo_002_rest_370=projected_todo_002_chunk_370.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_370 : projected_todo_002_rest_370=projected_todo_002_chunk_370++projected_todo_002_rest_371.
Proof. rewrite -projected_todo_002_head_370. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_370)). Qed.
Definition projected_todo_002_rest_372 := drop 128 projected_todo_002_rest_371.
Definition projected_todo_002_chunk_371 := Eval lazy in take 128 projected_todo_002_rest_371.
Lemma projected_todo_002_head_371 : take 128 projected_todo_002_rest_371=projected_todo_002_chunk_371.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_371 : projected_todo_002_rest_371=projected_todo_002_chunk_371++projected_todo_002_rest_372.
Proof. rewrite -projected_todo_002_head_371. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_371)). Qed.
Definition projected_todo_002_rest_373 := drop 128 projected_todo_002_rest_372.
Definition projected_todo_002_chunk_372 := Eval lazy in take 128 projected_todo_002_rest_372.
Lemma projected_todo_002_head_372 : take 128 projected_todo_002_rest_372=projected_todo_002_chunk_372.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_372 : projected_todo_002_rest_372=projected_todo_002_chunk_372++projected_todo_002_rest_373.
Proof. rewrite -projected_todo_002_head_372. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_372)). Qed.
Definition projected_todo_002_rest_374 := drop 128 projected_todo_002_rest_373.
Definition projected_todo_002_chunk_373 := Eval lazy in take 128 projected_todo_002_rest_373.
Lemma projected_todo_002_head_373 : take 128 projected_todo_002_rest_373=projected_todo_002_chunk_373.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_373 : projected_todo_002_rest_373=projected_todo_002_chunk_373++projected_todo_002_rest_374.
Proof. rewrite -projected_todo_002_head_373. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_373)). Qed.
Definition projected_todo_002_rest_375 := drop 128 projected_todo_002_rest_374.
Definition projected_todo_002_chunk_374 := Eval lazy in take 128 projected_todo_002_rest_374.
Lemma projected_todo_002_head_374 : take 128 projected_todo_002_rest_374=projected_todo_002_chunk_374.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_374 : projected_todo_002_rest_374=projected_todo_002_chunk_374++projected_todo_002_rest_375.
Proof. rewrite -projected_todo_002_head_374. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_374)). Qed.
Definition projected_todo_002_rest_376 := drop 128 projected_todo_002_rest_375.
Definition projected_todo_002_chunk_375 := Eval lazy in take 128 projected_todo_002_rest_375.
Lemma projected_todo_002_head_375 : take 128 projected_todo_002_rest_375=projected_todo_002_chunk_375.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_375 : projected_todo_002_rest_375=projected_todo_002_chunk_375++projected_todo_002_rest_376.
Proof. rewrite -projected_todo_002_head_375. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_375)). Qed.
Definition projected_todo_002_rest_377 := drop 128 projected_todo_002_rest_376.
Definition projected_todo_002_chunk_376 := Eval lazy in take 128 projected_todo_002_rest_376.
Lemma projected_todo_002_head_376 : take 128 projected_todo_002_rest_376=projected_todo_002_chunk_376.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_376 : projected_todo_002_rest_376=projected_todo_002_chunk_376++projected_todo_002_rest_377.
Proof. rewrite -projected_todo_002_head_376. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_376)). Qed.
Definition projected_todo_002_rest_378 := drop 128 projected_todo_002_rest_377.
Definition projected_todo_002_chunk_377 := Eval lazy in take 128 projected_todo_002_rest_377.
Lemma projected_todo_002_head_377 : take 128 projected_todo_002_rest_377=projected_todo_002_chunk_377.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_377 : projected_todo_002_rest_377=projected_todo_002_chunk_377++projected_todo_002_rest_378.
Proof. rewrite -projected_todo_002_head_377. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_377)). Qed.
Definition projected_todo_002_rest_379 := drop 128 projected_todo_002_rest_378.
Definition projected_todo_002_chunk_378 := Eval lazy in take 128 projected_todo_002_rest_378.
Lemma projected_todo_002_head_378 : take 128 projected_todo_002_rest_378=projected_todo_002_chunk_378.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_378 : projected_todo_002_rest_378=projected_todo_002_chunk_378++projected_todo_002_rest_379.
Proof. rewrite -projected_todo_002_head_378. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_378)). Qed.
Definition projected_todo_002_rest_380 := drop 128 projected_todo_002_rest_379.
Definition projected_todo_002_chunk_379 := Eval lazy in take 128 projected_todo_002_rest_379.
Lemma projected_todo_002_head_379 : take 128 projected_todo_002_rest_379=projected_todo_002_chunk_379.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_379 : projected_todo_002_rest_379=projected_todo_002_chunk_379++projected_todo_002_rest_380.
Proof. rewrite -projected_todo_002_head_379. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_379)). Qed.
Definition projected_todo_002_rest_381 := drop 128 projected_todo_002_rest_380.
Definition projected_todo_002_chunk_380 := Eval lazy in take 128 projected_todo_002_rest_380.
Lemma projected_todo_002_head_380 : take 128 projected_todo_002_rest_380=projected_todo_002_chunk_380.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_380 : projected_todo_002_rest_380=projected_todo_002_chunk_380++projected_todo_002_rest_381.
Proof. rewrite -projected_todo_002_head_380. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_380)). Qed.
Definition projected_todo_002_rest_382 := drop 128 projected_todo_002_rest_381.
Definition projected_todo_002_chunk_381 := Eval lazy in take 128 projected_todo_002_rest_381.
Lemma projected_todo_002_head_381 : take 128 projected_todo_002_rest_381=projected_todo_002_chunk_381.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_381 : projected_todo_002_rest_381=projected_todo_002_chunk_381++projected_todo_002_rest_382.
Proof. rewrite -projected_todo_002_head_381. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_381)). Qed.
Definition projected_todo_002_rest_383 := drop 128 projected_todo_002_rest_382.
Definition projected_todo_002_chunk_382 := Eval lazy in take 128 projected_todo_002_rest_382.
Lemma projected_todo_002_head_382 : take 128 projected_todo_002_rest_382=projected_todo_002_chunk_382.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_382 : projected_todo_002_rest_382=projected_todo_002_chunk_382++projected_todo_002_rest_383.
Proof. rewrite -projected_todo_002_head_382. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_382)). Qed.
Definition projected_todo_002_rest_384 := drop 128 projected_todo_002_rest_383.
Definition projected_todo_002_chunk_383 := Eval lazy in take 128 projected_todo_002_rest_383.
Lemma projected_todo_002_head_383 : take 128 projected_todo_002_rest_383=projected_todo_002_chunk_383.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_383 : projected_todo_002_rest_383=projected_todo_002_chunk_383++projected_todo_002_rest_384.
Proof. rewrite -projected_todo_002_head_383. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_383)). Qed.
Definition projected_todo_002_rest_385 := drop 128 projected_todo_002_rest_384.
Definition projected_todo_002_chunk_384 := Eval lazy in take 128 projected_todo_002_rest_384.
Lemma projected_todo_002_head_384 : take 128 projected_todo_002_rest_384=projected_todo_002_chunk_384.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_384 : projected_todo_002_rest_384=projected_todo_002_chunk_384++projected_todo_002_rest_385.
Proof. rewrite -projected_todo_002_head_384. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_384)). Qed.
Definition projected_todo_002_rest_386 := drop 128 projected_todo_002_rest_385.
Definition projected_todo_002_chunk_385 := Eval lazy in take 128 projected_todo_002_rest_385.
Lemma projected_todo_002_head_385 : take 128 projected_todo_002_rest_385=projected_todo_002_chunk_385.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_385 : projected_todo_002_rest_385=projected_todo_002_chunk_385++projected_todo_002_rest_386.
Proof. rewrite -projected_todo_002_head_385. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_385)). Qed.
Definition projected_todo_002_rest_387 := drop 128 projected_todo_002_rest_386.
Definition projected_todo_002_chunk_386 := Eval lazy in take 128 projected_todo_002_rest_386.
Lemma projected_todo_002_head_386 : take 128 projected_todo_002_rest_386=projected_todo_002_chunk_386.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_386 : projected_todo_002_rest_386=projected_todo_002_chunk_386++projected_todo_002_rest_387.
Proof. rewrite -projected_todo_002_head_386. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_386)). Qed.
Definition projected_todo_002_rest_388 := drop 128 projected_todo_002_rest_387.
Definition projected_todo_002_chunk_387 := Eval lazy in take 128 projected_todo_002_rest_387.
Lemma projected_todo_002_head_387 : take 128 projected_todo_002_rest_387=projected_todo_002_chunk_387.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_387 : projected_todo_002_rest_387=projected_todo_002_chunk_387++projected_todo_002_rest_388.
Proof. rewrite -projected_todo_002_head_387. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_387)). Qed.
Definition projected_todo_002_rest_389 := drop 128 projected_todo_002_rest_388.
Definition projected_todo_002_chunk_388 := Eval lazy in take 128 projected_todo_002_rest_388.
Lemma projected_todo_002_head_388 : take 128 projected_todo_002_rest_388=projected_todo_002_chunk_388.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_388 : projected_todo_002_rest_388=projected_todo_002_chunk_388++projected_todo_002_rest_389.
Proof. rewrite -projected_todo_002_head_388. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_388)). Qed.
Definition projected_todo_002_rest_390 := drop 128 projected_todo_002_rest_389.
Definition projected_todo_002_chunk_389 := Eval lazy in take 128 projected_todo_002_rest_389.
Lemma projected_todo_002_head_389 : take 128 projected_todo_002_rest_389=projected_todo_002_chunk_389.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_389 : projected_todo_002_rest_389=projected_todo_002_chunk_389++projected_todo_002_rest_390.
Proof. rewrite -projected_todo_002_head_389. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_389)). Qed.
Definition projected_todo_002_rest_391 := drop 128 projected_todo_002_rest_390.
Definition projected_todo_002_chunk_390 := Eval lazy in take 128 projected_todo_002_rest_390.
Lemma projected_todo_002_head_390 : take 128 projected_todo_002_rest_390=projected_todo_002_chunk_390.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_390 : projected_todo_002_rest_390=projected_todo_002_chunk_390++projected_todo_002_rest_391.
Proof. rewrite -projected_todo_002_head_390. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_390)). Qed.
Definition projected_todo_002_rest_392 := drop 128 projected_todo_002_rest_391.
Definition projected_todo_002_chunk_391 := Eval lazy in take 128 projected_todo_002_rest_391.
Lemma projected_todo_002_head_391 : take 128 projected_todo_002_rest_391=projected_todo_002_chunk_391.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_391 : projected_todo_002_rest_391=projected_todo_002_chunk_391++projected_todo_002_rest_392.
Proof. rewrite -projected_todo_002_head_391. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_391)). Qed.
Definition projected_todo_002_rest_393 := drop 128 projected_todo_002_rest_392.
Definition projected_todo_002_chunk_392 := Eval lazy in take 128 projected_todo_002_rest_392.
Lemma projected_todo_002_head_392 : take 128 projected_todo_002_rest_392=projected_todo_002_chunk_392.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_392 : projected_todo_002_rest_392=projected_todo_002_chunk_392++projected_todo_002_rest_393.
Proof. rewrite -projected_todo_002_head_392. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_392)). Qed.
Definition projected_todo_002_rest_394 := drop 128 projected_todo_002_rest_393.
Definition projected_todo_002_chunk_393 := Eval lazy in take 128 projected_todo_002_rest_393.
Lemma projected_todo_002_head_393 : take 128 projected_todo_002_rest_393=projected_todo_002_chunk_393.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_393 : projected_todo_002_rest_393=projected_todo_002_chunk_393++projected_todo_002_rest_394.
Proof. rewrite -projected_todo_002_head_393. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_393)). Qed.
Definition projected_todo_002_rest_395 := drop 128 projected_todo_002_rest_394.
Definition projected_todo_002_chunk_394 := Eval lazy in take 128 projected_todo_002_rest_394.
Lemma projected_todo_002_head_394 : take 128 projected_todo_002_rest_394=projected_todo_002_chunk_394.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_394 : projected_todo_002_rest_394=projected_todo_002_chunk_394++projected_todo_002_rest_395.
Proof. rewrite -projected_todo_002_head_394. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_394)). Qed.
Definition projected_todo_002_rest_396 := drop 128 projected_todo_002_rest_395.
Definition projected_todo_002_chunk_395 := Eval lazy in take 128 projected_todo_002_rest_395.
Lemma projected_todo_002_head_395 : take 128 projected_todo_002_rest_395=projected_todo_002_chunk_395.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_395 : projected_todo_002_rest_395=projected_todo_002_chunk_395++projected_todo_002_rest_396.
Proof. rewrite -projected_todo_002_head_395. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_395)). Qed.
Definition projected_todo_002_rest_397 := drop 128 projected_todo_002_rest_396.
Definition projected_todo_002_chunk_396 := Eval lazy in take 128 projected_todo_002_rest_396.
Lemma projected_todo_002_head_396 : take 128 projected_todo_002_rest_396=projected_todo_002_chunk_396.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_396 : projected_todo_002_rest_396=projected_todo_002_chunk_396++projected_todo_002_rest_397.
Proof. rewrite -projected_todo_002_head_396. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_396)). Qed.
Definition projected_todo_002_rest_398 := drop 128 projected_todo_002_rest_397.
Definition projected_todo_002_chunk_397 := Eval lazy in take 128 projected_todo_002_rest_397.
Lemma projected_todo_002_head_397 : take 128 projected_todo_002_rest_397=projected_todo_002_chunk_397.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_397 : projected_todo_002_rest_397=projected_todo_002_chunk_397++projected_todo_002_rest_398.
Proof. rewrite -projected_todo_002_head_397. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_397)). Qed.
Definition projected_todo_002_rest_399 := drop 128 projected_todo_002_rest_398.
Definition projected_todo_002_chunk_398 := Eval lazy in take 128 projected_todo_002_rest_398.
Lemma projected_todo_002_head_398 : take 128 projected_todo_002_rest_398=projected_todo_002_chunk_398.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_398 : projected_todo_002_rest_398=projected_todo_002_chunk_398++projected_todo_002_rest_399.
Proof. rewrite -projected_todo_002_head_398. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_398)). Qed.
Definition projected_todo_002_rest_400 := drop 128 projected_todo_002_rest_399.
Definition projected_todo_002_chunk_399 := Eval lazy in take 128 projected_todo_002_rest_399.
Lemma projected_todo_002_head_399 : take 128 projected_todo_002_rest_399=projected_todo_002_chunk_399.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_399 : projected_todo_002_rest_399=projected_todo_002_chunk_399++projected_todo_002_rest_400.
Proof. rewrite -projected_todo_002_head_399. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_399)). Qed.
Definition projected_todo_002_rest_401 := drop 128 projected_todo_002_rest_400.
Definition projected_todo_002_chunk_400 := Eval lazy in take 128 projected_todo_002_rest_400.
Lemma projected_todo_002_head_400 : take 128 projected_todo_002_rest_400=projected_todo_002_chunk_400.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_400 : projected_todo_002_rest_400=projected_todo_002_chunk_400++projected_todo_002_rest_401.
Proof. rewrite -projected_todo_002_head_400. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_400)). Qed.
Definition projected_todo_002_rest_402 := drop 128 projected_todo_002_rest_401.
Definition projected_todo_002_chunk_401 := Eval lazy in take 128 projected_todo_002_rest_401.
Lemma projected_todo_002_head_401 : take 128 projected_todo_002_rest_401=projected_todo_002_chunk_401.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_401 : projected_todo_002_rest_401=projected_todo_002_chunk_401++projected_todo_002_rest_402.
Proof. rewrite -projected_todo_002_head_401. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_401)). Qed.
Definition projected_todo_002_rest_403 := drop 128 projected_todo_002_rest_402.
Definition projected_todo_002_chunk_402 := Eval lazy in take 128 projected_todo_002_rest_402.
Lemma projected_todo_002_head_402 : take 128 projected_todo_002_rest_402=projected_todo_002_chunk_402.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_402 : projected_todo_002_rest_402=projected_todo_002_chunk_402++projected_todo_002_rest_403.
Proof. rewrite -projected_todo_002_head_402. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_402)). Qed.
Definition projected_todo_002_rest_404 := drop 128 projected_todo_002_rest_403.
Definition projected_todo_002_chunk_403 := Eval lazy in take 128 projected_todo_002_rest_403.
Lemma projected_todo_002_head_403 : take 128 projected_todo_002_rest_403=projected_todo_002_chunk_403.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_403 : projected_todo_002_rest_403=projected_todo_002_chunk_403++projected_todo_002_rest_404.
Proof. rewrite -projected_todo_002_head_403. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_403)). Qed.
Definition projected_todo_002_rest_405 := drop 128 projected_todo_002_rest_404.
Definition projected_todo_002_chunk_404 := Eval lazy in take 128 projected_todo_002_rest_404.
Lemma projected_todo_002_head_404 : take 128 projected_todo_002_rest_404=projected_todo_002_chunk_404.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_404 : projected_todo_002_rest_404=projected_todo_002_chunk_404++projected_todo_002_rest_405.
Proof. rewrite -projected_todo_002_head_404. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_404)). Qed.
Definition projected_todo_002_rest_406 := drop 128 projected_todo_002_rest_405.
Definition projected_todo_002_chunk_405 := Eval lazy in take 128 projected_todo_002_rest_405.
Lemma projected_todo_002_head_405 : take 128 projected_todo_002_rest_405=projected_todo_002_chunk_405.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_405 : projected_todo_002_rest_405=projected_todo_002_chunk_405++projected_todo_002_rest_406.
Proof. rewrite -projected_todo_002_head_405. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_405)). Qed.
Definition projected_todo_002_rest_407 := drop 128 projected_todo_002_rest_406.
Definition projected_todo_002_chunk_406 := Eval lazy in take 128 projected_todo_002_rest_406.
Lemma projected_todo_002_head_406 : take 128 projected_todo_002_rest_406=projected_todo_002_chunk_406.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_406 : projected_todo_002_rest_406=projected_todo_002_chunk_406++projected_todo_002_rest_407.
Proof. rewrite -projected_todo_002_head_406. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_406)). Qed.
Definition projected_todo_002_rest_408 := drop 128 projected_todo_002_rest_407.
Definition projected_todo_002_chunk_407 := Eval lazy in take 128 projected_todo_002_rest_407.
Lemma projected_todo_002_head_407 : take 128 projected_todo_002_rest_407=projected_todo_002_chunk_407.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_407 : projected_todo_002_rest_407=projected_todo_002_chunk_407++projected_todo_002_rest_408.
Proof. rewrite -projected_todo_002_head_407. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_407)). Qed.
Definition projected_todo_002_rest_409 := drop 128 projected_todo_002_rest_408.
Definition projected_todo_002_chunk_408 := Eval lazy in take 128 projected_todo_002_rest_408.
Lemma projected_todo_002_head_408 : take 128 projected_todo_002_rest_408=projected_todo_002_chunk_408.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_408 : projected_todo_002_rest_408=projected_todo_002_chunk_408++projected_todo_002_rest_409.
Proof. rewrite -projected_todo_002_head_408. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_408)). Qed.
Definition projected_todo_002_rest_410 := drop 128 projected_todo_002_rest_409.
Definition projected_todo_002_chunk_409 := Eval lazy in take 128 projected_todo_002_rest_409.
Lemma projected_todo_002_head_409 : take 128 projected_todo_002_rest_409=projected_todo_002_chunk_409.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_409 : projected_todo_002_rest_409=projected_todo_002_chunk_409++projected_todo_002_rest_410.
Proof. rewrite -projected_todo_002_head_409. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_409)). Qed.
Definition projected_todo_002_rest_411 := drop 128 projected_todo_002_rest_410.
Definition projected_todo_002_chunk_410 := Eval lazy in take 128 projected_todo_002_rest_410.
Lemma projected_todo_002_head_410 : take 128 projected_todo_002_rest_410=projected_todo_002_chunk_410.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_410 : projected_todo_002_rest_410=projected_todo_002_chunk_410++projected_todo_002_rest_411.
Proof. rewrite -projected_todo_002_head_410. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_410)). Qed.
Definition projected_todo_002_rest_412 := drop 128 projected_todo_002_rest_411.
Definition projected_todo_002_chunk_411 := Eval lazy in take 128 projected_todo_002_rest_411.
Lemma projected_todo_002_head_411 : take 128 projected_todo_002_rest_411=projected_todo_002_chunk_411.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_411 : projected_todo_002_rest_411=projected_todo_002_chunk_411++projected_todo_002_rest_412.
Proof. rewrite -projected_todo_002_head_411. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_411)). Qed.
Definition projected_todo_002_rest_413 := drop 128 projected_todo_002_rest_412.
Definition projected_todo_002_chunk_412 := Eval lazy in take 128 projected_todo_002_rest_412.
Lemma projected_todo_002_head_412 : take 128 projected_todo_002_rest_412=projected_todo_002_chunk_412.
Proof. reflexivity. Qed.
Lemma projected_todo_002_split_412 : projected_todo_002_rest_412=projected_todo_002_chunk_412++projected_todo_002_rest_413.
Proof. rewrite -projected_todo_002_head_412. exact(Logic.eq_sym(cat_take_drop 128 projected_todo_002_rest_412)). Qed.
Lemma projected_todo_002_end : projected_todo_002_rest_413=[::].
Proof. reflexivity. Qed.
Definition projected_todo_002_packed_413 : seq VarOrder.T := [::].
Lemma projected_todo_002_equal_413 : projected_todo_002_rest_413=projected_todo_002_packed_413.
Proof. exact projected_todo_002_end. Qed.
Definition projected_todo_002_packed_412 := projected_todo_002_chunk_412++projected_todo_002_packed_413.
Lemma projected_todo_002_equal_412 : projected_todo_002_rest_412=projected_todo_002_packed_412.
Proof. rewrite projected_todo_002_split_412 projected_todo_002_equal_413. reflexivity. Qed.
Definition projected_todo_002_packed_411 := projected_todo_002_chunk_411++projected_todo_002_packed_412.
Lemma projected_todo_002_equal_411 : projected_todo_002_rest_411=projected_todo_002_packed_411.
Proof. rewrite projected_todo_002_split_411 projected_todo_002_equal_412. reflexivity. Qed.
Definition projected_todo_002_packed_410 := projected_todo_002_chunk_410++projected_todo_002_packed_411.
Lemma projected_todo_002_equal_410 : projected_todo_002_rest_410=projected_todo_002_packed_410.
Proof. rewrite projected_todo_002_split_410 projected_todo_002_equal_411. reflexivity. Qed.
Definition projected_todo_002_packed_409 := projected_todo_002_chunk_409++projected_todo_002_packed_410.
Lemma projected_todo_002_equal_409 : projected_todo_002_rest_409=projected_todo_002_packed_409.
Proof. rewrite projected_todo_002_split_409 projected_todo_002_equal_410. reflexivity. Qed.
Definition projected_todo_002_packed_408 := projected_todo_002_chunk_408++projected_todo_002_packed_409.
Lemma projected_todo_002_equal_408 : projected_todo_002_rest_408=projected_todo_002_packed_408.
Proof. rewrite projected_todo_002_split_408 projected_todo_002_equal_409. reflexivity. Qed.
Definition projected_todo_002_packed_407 := projected_todo_002_chunk_407++projected_todo_002_packed_408.
Lemma projected_todo_002_equal_407 : projected_todo_002_rest_407=projected_todo_002_packed_407.
Proof. rewrite projected_todo_002_split_407 projected_todo_002_equal_408. reflexivity. Qed.
Definition projected_todo_002_packed_406 := projected_todo_002_chunk_406++projected_todo_002_packed_407.
Lemma projected_todo_002_equal_406 : projected_todo_002_rest_406=projected_todo_002_packed_406.
Proof. rewrite projected_todo_002_split_406 projected_todo_002_equal_407. reflexivity. Qed.
Definition projected_todo_002_packed_405 := projected_todo_002_chunk_405++projected_todo_002_packed_406.
Lemma projected_todo_002_equal_405 : projected_todo_002_rest_405=projected_todo_002_packed_405.
Proof. rewrite projected_todo_002_split_405 projected_todo_002_equal_406. reflexivity. Qed.
Definition projected_todo_002_packed_404 := projected_todo_002_chunk_404++projected_todo_002_packed_405.
Lemma projected_todo_002_equal_404 : projected_todo_002_rest_404=projected_todo_002_packed_404.
Proof. rewrite projected_todo_002_split_404 projected_todo_002_equal_405. reflexivity. Qed.
Definition projected_todo_002_packed_403 := projected_todo_002_chunk_403++projected_todo_002_packed_404.
Lemma projected_todo_002_equal_403 : projected_todo_002_rest_403=projected_todo_002_packed_403.
Proof. rewrite projected_todo_002_split_403 projected_todo_002_equal_404. reflexivity. Qed.
Definition projected_todo_002_packed_402 := projected_todo_002_chunk_402++projected_todo_002_packed_403.
Lemma projected_todo_002_equal_402 : projected_todo_002_rest_402=projected_todo_002_packed_402.
Proof. rewrite projected_todo_002_split_402 projected_todo_002_equal_403. reflexivity. Qed.
Definition projected_todo_002_packed_401 := projected_todo_002_chunk_401++projected_todo_002_packed_402.
Lemma projected_todo_002_equal_401 : projected_todo_002_rest_401=projected_todo_002_packed_401.
Proof. rewrite projected_todo_002_split_401 projected_todo_002_equal_402. reflexivity. Qed.
Definition projected_todo_002_packed_400 := projected_todo_002_chunk_400++projected_todo_002_packed_401.
Lemma projected_todo_002_equal_400 : projected_todo_002_rest_400=projected_todo_002_packed_400.
Proof. rewrite projected_todo_002_split_400 projected_todo_002_equal_401. reflexivity. Qed.
Definition projected_todo_002_packed_399 := projected_todo_002_chunk_399++projected_todo_002_packed_400.
Lemma projected_todo_002_equal_399 : projected_todo_002_rest_399=projected_todo_002_packed_399.
Proof. rewrite projected_todo_002_split_399 projected_todo_002_equal_400. reflexivity. Qed.
Definition projected_todo_002_packed_398 := projected_todo_002_chunk_398++projected_todo_002_packed_399.
Lemma projected_todo_002_equal_398 : projected_todo_002_rest_398=projected_todo_002_packed_398.
Proof. rewrite projected_todo_002_split_398 projected_todo_002_equal_399. reflexivity. Qed.
Definition projected_todo_002_packed_397 := projected_todo_002_chunk_397++projected_todo_002_packed_398.
Lemma projected_todo_002_equal_397 : projected_todo_002_rest_397=projected_todo_002_packed_397.
Proof. rewrite projected_todo_002_split_397 projected_todo_002_equal_398. reflexivity. Qed.
Definition projected_todo_002_packed_396 := projected_todo_002_chunk_396++projected_todo_002_packed_397.
Lemma projected_todo_002_equal_396 : projected_todo_002_rest_396=projected_todo_002_packed_396.
Proof. rewrite projected_todo_002_split_396 projected_todo_002_equal_397. reflexivity. Qed.
Definition projected_todo_002_packed_395 := projected_todo_002_chunk_395++projected_todo_002_packed_396.
Lemma projected_todo_002_equal_395 : projected_todo_002_rest_395=projected_todo_002_packed_395.
Proof. rewrite projected_todo_002_split_395 projected_todo_002_equal_396. reflexivity. Qed.
Definition projected_todo_002_packed_394 := projected_todo_002_chunk_394++projected_todo_002_packed_395.
Lemma projected_todo_002_equal_394 : projected_todo_002_rest_394=projected_todo_002_packed_394.
Proof. rewrite projected_todo_002_split_394 projected_todo_002_equal_395. reflexivity. Qed.
Definition projected_todo_002_packed_393 := projected_todo_002_chunk_393++projected_todo_002_packed_394.
Lemma projected_todo_002_equal_393 : projected_todo_002_rest_393=projected_todo_002_packed_393.
Proof. rewrite projected_todo_002_split_393 projected_todo_002_equal_394. reflexivity. Qed.
Definition projected_todo_002_packed_392 := projected_todo_002_chunk_392++projected_todo_002_packed_393.
Lemma projected_todo_002_equal_392 : projected_todo_002_rest_392=projected_todo_002_packed_392.
Proof. rewrite projected_todo_002_split_392 projected_todo_002_equal_393. reflexivity. Qed.
Definition projected_todo_002_packed_391 := projected_todo_002_chunk_391++projected_todo_002_packed_392.
Lemma projected_todo_002_equal_391 : projected_todo_002_rest_391=projected_todo_002_packed_391.
Proof. rewrite projected_todo_002_split_391 projected_todo_002_equal_392. reflexivity. Qed.
Definition projected_todo_002_packed_390 := projected_todo_002_chunk_390++projected_todo_002_packed_391.
Lemma projected_todo_002_equal_390 : projected_todo_002_rest_390=projected_todo_002_packed_390.
Proof. rewrite projected_todo_002_split_390 projected_todo_002_equal_391. reflexivity. Qed.
Definition projected_todo_002_packed_389 := projected_todo_002_chunk_389++projected_todo_002_packed_390.
Lemma projected_todo_002_equal_389 : projected_todo_002_rest_389=projected_todo_002_packed_389.
Proof. rewrite projected_todo_002_split_389 projected_todo_002_equal_390. reflexivity. Qed.
Definition projected_todo_002_packed_388 := projected_todo_002_chunk_388++projected_todo_002_packed_389.
Lemma projected_todo_002_equal_388 : projected_todo_002_rest_388=projected_todo_002_packed_388.
Proof. rewrite projected_todo_002_split_388 projected_todo_002_equal_389. reflexivity. Qed.
Definition projected_todo_002_packed_387 := projected_todo_002_chunk_387++projected_todo_002_packed_388.
Lemma projected_todo_002_equal_387 : projected_todo_002_rest_387=projected_todo_002_packed_387.
Proof. rewrite projected_todo_002_split_387 projected_todo_002_equal_388. reflexivity. Qed.
Definition projected_todo_002_packed_386 := projected_todo_002_chunk_386++projected_todo_002_packed_387.
Lemma projected_todo_002_equal_386 : projected_todo_002_rest_386=projected_todo_002_packed_386.
Proof. rewrite projected_todo_002_split_386 projected_todo_002_equal_387. reflexivity. Qed.
Definition projected_todo_002_packed_385 := projected_todo_002_chunk_385++projected_todo_002_packed_386.
Lemma projected_todo_002_equal_385 : projected_todo_002_rest_385=projected_todo_002_packed_385.
Proof. rewrite projected_todo_002_split_385 projected_todo_002_equal_386. reflexivity. Qed.
Definition projected_todo_002_packed_384 := projected_todo_002_chunk_384++projected_todo_002_packed_385.
Lemma projected_todo_002_equal_384 : projected_todo_002_rest_384=projected_todo_002_packed_384.
Proof. rewrite projected_todo_002_split_384 projected_todo_002_equal_385. reflexivity. Qed.
Definition projected_todo_002_packed_383 := projected_todo_002_chunk_383++projected_todo_002_packed_384.
Lemma projected_todo_002_equal_383 : projected_todo_002_rest_383=projected_todo_002_packed_383.
Proof. rewrite projected_todo_002_split_383 projected_todo_002_equal_384. reflexivity. Qed.
Definition projected_todo_002_packed_382 := projected_todo_002_chunk_382++projected_todo_002_packed_383.
Lemma projected_todo_002_equal_382 : projected_todo_002_rest_382=projected_todo_002_packed_382.
Proof. rewrite projected_todo_002_split_382 projected_todo_002_equal_383. reflexivity. Qed.
Definition projected_todo_002_packed_381 := projected_todo_002_chunk_381++projected_todo_002_packed_382.
Lemma projected_todo_002_equal_381 : projected_todo_002_rest_381=projected_todo_002_packed_381.
Proof. rewrite projected_todo_002_split_381 projected_todo_002_equal_382. reflexivity. Qed.
Definition projected_todo_002_packed_380 := projected_todo_002_chunk_380++projected_todo_002_packed_381.
Lemma projected_todo_002_equal_380 : projected_todo_002_rest_380=projected_todo_002_packed_380.
Proof. rewrite projected_todo_002_split_380 projected_todo_002_equal_381. reflexivity. Qed.
Definition projected_todo_002_packed_379 := projected_todo_002_chunk_379++projected_todo_002_packed_380.
Lemma projected_todo_002_equal_379 : projected_todo_002_rest_379=projected_todo_002_packed_379.
Proof. rewrite projected_todo_002_split_379 projected_todo_002_equal_380. reflexivity. Qed.
Definition projected_todo_002_packed_378 := projected_todo_002_chunk_378++projected_todo_002_packed_379.
Lemma projected_todo_002_equal_378 : projected_todo_002_rest_378=projected_todo_002_packed_378.
Proof. rewrite projected_todo_002_split_378 projected_todo_002_equal_379. reflexivity. Qed.
Definition projected_todo_002_packed_377 := projected_todo_002_chunk_377++projected_todo_002_packed_378.
Lemma projected_todo_002_equal_377 : projected_todo_002_rest_377=projected_todo_002_packed_377.
Proof. rewrite projected_todo_002_split_377 projected_todo_002_equal_378. reflexivity. Qed.
Definition projected_todo_002_packed_376 := projected_todo_002_chunk_376++projected_todo_002_packed_377.
Lemma projected_todo_002_equal_376 : projected_todo_002_rest_376=projected_todo_002_packed_376.
Proof. rewrite projected_todo_002_split_376 projected_todo_002_equal_377. reflexivity. Qed.
Definition projected_todo_002_packed_375 := projected_todo_002_chunk_375++projected_todo_002_packed_376.
Lemma projected_todo_002_equal_375 : projected_todo_002_rest_375=projected_todo_002_packed_375.
Proof. rewrite projected_todo_002_split_375 projected_todo_002_equal_376. reflexivity. Qed.
Definition projected_todo_002_packed_374 := projected_todo_002_chunk_374++projected_todo_002_packed_375.
Lemma projected_todo_002_equal_374 : projected_todo_002_rest_374=projected_todo_002_packed_374.
Proof. rewrite projected_todo_002_split_374 projected_todo_002_equal_375. reflexivity. Qed.
Definition projected_todo_002_packed_373 := projected_todo_002_chunk_373++projected_todo_002_packed_374.
Lemma projected_todo_002_equal_373 : projected_todo_002_rest_373=projected_todo_002_packed_373.
Proof. rewrite projected_todo_002_split_373 projected_todo_002_equal_374. reflexivity. Qed.
Definition projected_todo_002_packed_372 := projected_todo_002_chunk_372++projected_todo_002_packed_373.
Lemma projected_todo_002_equal_372 : projected_todo_002_rest_372=projected_todo_002_packed_372.
Proof. rewrite projected_todo_002_split_372 projected_todo_002_equal_373. reflexivity. Qed.
Definition projected_todo_002_packed_371 := projected_todo_002_chunk_371++projected_todo_002_packed_372.
Lemma projected_todo_002_equal_371 : projected_todo_002_rest_371=projected_todo_002_packed_371.
Proof. rewrite projected_todo_002_split_371 projected_todo_002_equal_372. reflexivity. Qed.
Definition projected_todo_002_packed_370 := projected_todo_002_chunk_370++projected_todo_002_packed_371.
Lemma projected_todo_002_equal_370 : projected_todo_002_rest_370=projected_todo_002_packed_370.
Proof. rewrite projected_todo_002_split_370 projected_todo_002_equal_371. reflexivity. Qed.
Definition projected_todo_002_packed_369 := projected_todo_002_chunk_369++projected_todo_002_packed_370.
Lemma projected_todo_002_equal_369 : projected_todo_002_rest_369=projected_todo_002_packed_369.
Proof. rewrite projected_todo_002_split_369 projected_todo_002_equal_370. reflexivity. Qed.
Definition projected_todo_002_packed_368 := projected_todo_002_chunk_368++projected_todo_002_packed_369.
Lemma projected_todo_002_equal_368 : projected_todo_002_rest_368=projected_todo_002_packed_368.
Proof. rewrite projected_todo_002_split_368 projected_todo_002_equal_369. reflexivity. Qed.
Definition projected_todo_002_packed_367 := projected_todo_002_chunk_367++projected_todo_002_packed_368.
Lemma projected_todo_002_equal_367 : projected_todo_002_rest_367=projected_todo_002_packed_367.
Proof. rewrite projected_todo_002_split_367 projected_todo_002_equal_368. reflexivity. Qed.
Definition projected_todo_002_packed_366 := projected_todo_002_chunk_366++projected_todo_002_packed_367.
Lemma projected_todo_002_equal_366 : projected_todo_002_rest_366=projected_todo_002_packed_366.
Proof. rewrite projected_todo_002_split_366 projected_todo_002_equal_367. reflexivity. Qed.
Definition projected_todo_002_packed_365 := projected_todo_002_chunk_365++projected_todo_002_packed_366.
Lemma projected_todo_002_equal_365 : projected_todo_002_rest_365=projected_todo_002_packed_365.
Proof. rewrite projected_todo_002_split_365 projected_todo_002_equal_366. reflexivity. Qed.
Definition projected_todo_002_packed_364 := projected_todo_002_chunk_364++projected_todo_002_packed_365.
Lemma projected_todo_002_equal_364 : projected_todo_002_rest_364=projected_todo_002_packed_364.
Proof. rewrite projected_todo_002_split_364 projected_todo_002_equal_365. reflexivity. Qed.
Definition projected_todo_002_packed_363 := projected_todo_002_chunk_363++projected_todo_002_packed_364.
Lemma projected_todo_002_equal_363 : projected_todo_002_rest_363=projected_todo_002_packed_363.
Proof. rewrite projected_todo_002_split_363 projected_todo_002_equal_364. reflexivity. Qed.
Definition projected_todo_002_packed_362 := projected_todo_002_chunk_362++projected_todo_002_packed_363.
Lemma projected_todo_002_equal_362 : projected_todo_002_rest_362=projected_todo_002_packed_362.
Proof. rewrite projected_todo_002_split_362 projected_todo_002_equal_363. reflexivity. Qed.
Definition projected_todo_002_packed_361 := projected_todo_002_chunk_361++projected_todo_002_packed_362.
Lemma projected_todo_002_equal_361 : projected_todo_002_rest_361=projected_todo_002_packed_361.
Proof. rewrite projected_todo_002_split_361 projected_todo_002_equal_362. reflexivity. Qed.
Definition projected_todo_002_packed_360 := projected_todo_002_chunk_360++projected_todo_002_packed_361.
Lemma projected_todo_002_equal_360 : projected_todo_002_rest_360=projected_todo_002_packed_360.
Proof. rewrite projected_todo_002_split_360 projected_todo_002_equal_361. reflexivity. Qed.
Definition projected_todo_002_packed_359 := projected_todo_002_chunk_359++projected_todo_002_packed_360.
Lemma projected_todo_002_equal_359 : projected_todo_002_rest_359=projected_todo_002_packed_359.
Proof. rewrite projected_todo_002_split_359 projected_todo_002_equal_360. reflexivity. Qed.
Definition projected_todo_002_packed_358 := projected_todo_002_chunk_358++projected_todo_002_packed_359.
Lemma projected_todo_002_equal_358 : projected_todo_002_rest_358=projected_todo_002_packed_358.
Proof. rewrite projected_todo_002_split_358 projected_todo_002_equal_359. reflexivity. Qed.
Definition projected_todo_002_packed_357 := projected_todo_002_chunk_357++projected_todo_002_packed_358.
Lemma projected_todo_002_equal_357 : projected_todo_002_rest_357=projected_todo_002_packed_357.
Proof. rewrite projected_todo_002_split_357 projected_todo_002_equal_358. reflexivity. Qed.
Definition projected_todo_002_packed_356 := projected_todo_002_chunk_356++projected_todo_002_packed_357.
Lemma projected_todo_002_equal_356 : projected_todo_002_rest_356=projected_todo_002_packed_356.
Proof. rewrite projected_todo_002_split_356 projected_todo_002_equal_357. reflexivity. Qed.
Definition projected_todo_002_packed_355 := projected_todo_002_chunk_355++projected_todo_002_packed_356.
Lemma projected_todo_002_equal_355 : projected_todo_002_rest_355=projected_todo_002_packed_355.
Proof. rewrite projected_todo_002_split_355 projected_todo_002_equal_356. reflexivity. Qed.
Definition projected_todo_002_packed_354 := projected_todo_002_chunk_354++projected_todo_002_packed_355.
Lemma projected_todo_002_equal_354 : projected_todo_002_rest_354=projected_todo_002_packed_354.
Proof. rewrite projected_todo_002_split_354 projected_todo_002_equal_355. reflexivity. Qed.
Definition projected_todo_002_packed_353 := projected_todo_002_chunk_353++projected_todo_002_packed_354.
Lemma projected_todo_002_equal_353 : projected_todo_002_rest_353=projected_todo_002_packed_353.
Proof. rewrite projected_todo_002_split_353 projected_todo_002_equal_354. reflexivity. Qed.
Definition projected_todo_002_packed_352 := projected_todo_002_chunk_352++projected_todo_002_packed_353.
Lemma projected_todo_002_equal_352 : projected_todo_002_rest_352=projected_todo_002_packed_352.
Proof. rewrite projected_todo_002_split_352 projected_todo_002_equal_353. reflexivity. Qed.
Definition projected_todo_002_packed_351 := projected_todo_002_chunk_351++projected_todo_002_packed_352.
Lemma projected_todo_002_equal_351 : projected_todo_002_rest_351=projected_todo_002_packed_351.
Proof. rewrite projected_todo_002_split_351 projected_todo_002_equal_352. reflexivity. Qed.
Definition projected_todo_002_packed_350 := projected_todo_002_chunk_350++projected_todo_002_packed_351.
Lemma projected_todo_002_equal_350 : projected_todo_002_rest_350=projected_todo_002_packed_350.
Proof. rewrite projected_todo_002_split_350 projected_todo_002_equal_351. reflexivity. Qed.
Definition projected_todo_002_packed_349 := projected_todo_002_chunk_349++projected_todo_002_packed_350.
Lemma projected_todo_002_equal_349 : projected_todo_002_rest_349=projected_todo_002_packed_349.
Proof. rewrite projected_todo_002_split_349 projected_todo_002_equal_350. reflexivity. Qed.
Definition projected_todo_002_packed_348 := projected_todo_002_chunk_348++projected_todo_002_packed_349.
Lemma projected_todo_002_equal_348 : projected_todo_002_rest_348=projected_todo_002_packed_348.
Proof. rewrite projected_todo_002_split_348 projected_todo_002_equal_349. reflexivity. Qed.
Definition projected_todo_002_packed_347 := projected_todo_002_chunk_347++projected_todo_002_packed_348.
Lemma projected_todo_002_equal_347 : projected_todo_002_rest_347=projected_todo_002_packed_347.
Proof. rewrite projected_todo_002_split_347 projected_todo_002_equal_348. reflexivity. Qed.
Definition projected_todo_002_packed_346 := projected_todo_002_chunk_346++projected_todo_002_packed_347.
Lemma projected_todo_002_equal_346 : projected_todo_002_rest_346=projected_todo_002_packed_346.
Proof. rewrite projected_todo_002_split_346 projected_todo_002_equal_347. reflexivity. Qed.
Definition projected_todo_002_packed_345 := projected_todo_002_chunk_345++projected_todo_002_packed_346.
Lemma projected_todo_002_equal_345 : projected_todo_002_rest_345=projected_todo_002_packed_345.
Proof. rewrite projected_todo_002_split_345 projected_todo_002_equal_346. reflexivity. Qed.
Definition projected_todo_002_packed_344 := projected_todo_002_chunk_344++projected_todo_002_packed_345.
Lemma projected_todo_002_equal_344 : projected_todo_002_rest_344=projected_todo_002_packed_344.
Proof. rewrite projected_todo_002_split_344 projected_todo_002_equal_345. reflexivity. Qed.
Definition projected_todo_002_packed_343 := projected_todo_002_chunk_343++projected_todo_002_packed_344.
Lemma projected_todo_002_equal_343 : projected_todo_002_rest_343=projected_todo_002_packed_343.
Proof. rewrite projected_todo_002_split_343 projected_todo_002_equal_344. reflexivity. Qed.
Definition projected_todo_002_packed_342 := projected_todo_002_chunk_342++projected_todo_002_packed_343.
Lemma projected_todo_002_equal_342 : projected_todo_002_rest_342=projected_todo_002_packed_342.
Proof. rewrite projected_todo_002_split_342 projected_todo_002_equal_343. reflexivity. Qed.
Definition projected_todo_002_packed_341 := projected_todo_002_chunk_341++projected_todo_002_packed_342.
Lemma projected_todo_002_equal_341 : projected_todo_002_rest_341=projected_todo_002_packed_341.
Proof. rewrite projected_todo_002_split_341 projected_todo_002_equal_342. reflexivity. Qed.
Definition projected_todo_002_packed_340 := projected_todo_002_chunk_340++projected_todo_002_packed_341.
Lemma projected_todo_002_equal_340 : projected_todo_002_rest_340=projected_todo_002_packed_340.
Proof. rewrite projected_todo_002_split_340 projected_todo_002_equal_341. reflexivity. Qed.
Definition projected_todo_002_packed_339 := projected_todo_002_chunk_339++projected_todo_002_packed_340.
Lemma projected_todo_002_equal_339 : projected_todo_002_rest_339=projected_todo_002_packed_339.
Proof. rewrite projected_todo_002_split_339 projected_todo_002_equal_340. reflexivity. Qed.
Definition projected_todo_002_packed_338 := projected_todo_002_chunk_338++projected_todo_002_packed_339.
Lemma projected_todo_002_equal_338 : projected_todo_002_rest_338=projected_todo_002_packed_338.
Proof. rewrite projected_todo_002_split_338 projected_todo_002_equal_339. reflexivity. Qed.
Definition projected_todo_002_packed_337 := projected_todo_002_chunk_337++projected_todo_002_packed_338.
Lemma projected_todo_002_equal_337 : projected_todo_002_rest_337=projected_todo_002_packed_337.
Proof. rewrite projected_todo_002_split_337 projected_todo_002_equal_338. reflexivity. Qed.
Definition projected_todo_002_packed_336 := projected_todo_002_chunk_336++projected_todo_002_packed_337.
Lemma projected_todo_002_equal_336 : projected_todo_002_rest_336=projected_todo_002_packed_336.
Proof. rewrite projected_todo_002_split_336 projected_todo_002_equal_337. reflexivity. Qed.
Definition projected_todo_002_packed_335 := projected_todo_002_chunk_335++projected_todo_002_packed_336.
Lemma projected_todo_002_equal_335 : projected_todo_002_rest_335=projected_todo_002_packed_335.
Proof. rewrite projected_todo_002_split_335 projected_todo_002_equal_336. reflexivity. Qed.
Definition projected_todo_002_packed_334 := projected_todo_002_chunk_334++projected_todo_002_packed_335.
Lemma projected_todo_002_equal_334 : projected_todo_002_rest_334=projected_todo_002_packed_334.
Proof. rewrite projected_todo_002_split_334 projected_todo_002_equal_335. reflexivity. Qed.
Definition projected_todo_002_packed_333 := projected_todo_002_chunk_333++projected_todo_002_packed_334.
Lemma projected_todo_002_equal_333 : projected_todo_002_rest_333=projected_todo_002_packed_333.
Proof. rewrite projected_todo_002_split_333 projected_todo_002_equal_334. reflexivity. Qed.
Definition projected_todo_002_packed_332 := projected_todo_002_chunk_332++projected_todo_002_packed_333.
Lemma projected_todo_002_equal_332 : projected_todo_002_rest_332=projected_todo_002_packed_332.
Proof. rewrite projected_todo_002_split_332 projected_todo_002_equal_333. reflexivity. Qed.
Definition projected_todo_002_packed_331 := projected_todo_002_chunk_331++projected_todo_002_packed_332.
Lemma projected_todo_002_equal_331 : projected_todo_002_rest_331=projected_todo_002_packed_331.
Proof. rewrite projected_todo_002_split_331 projected_todo_002_equal_332. reflexivity. Qed.
Definition projected_todo_002_packed_330 := projected_todo_002_chunk_330++projected_todo_002_packed_331.
Lemma projected_todo_002_equal_330 : projected_todo_002_rest_330=projected_todo_002_packed_330.
Proof. rewrite projected_todo_002_split_330 projected_todo_002_equal_331. reflexivity. Qed.
Definition projected_todo_002_packed_329 := projected_todo_002_chunk_329++projected_todo_002_packed_330.
Lemma projected_todo_002_equal_329 : projected_todo_002_rest_329=projected_todo_002_packed_329.
Proof. rewrite projected_todo_002_split_329 projected_todo_002_equal_330. reflexivity. Qed.
Definition projected_todo_002_packed_328 := projected_todo_002_chunk_328++projected_todo_002_packed_329.
Lemma projected_todo_002_equal_328 : projected_todo_002_rest_328=projected_todo_002_packed_328.
Proof. rewrite projected_todo_002_split_328 projected_todo_002_equal_329. reflexivity. Qed.
Definition projected_todo_002_packed_327 := projected_todo_002_chunk_327++projected_todo_002_packed_328.
Lemma projected_todo_002_equal_327 : projected_todo_002_rest_327=projected_todo_002_packed_327.
Proof. rewrite projected_todo_002_split_327 projected_todo_002_equal_328. reflexivity. Qed.
Definition projected_todo_002_packed_326 := projected_todo_002_chunk_326++projected_todo_002_packed_327.
Lemma projected_todo_002_equal_326 : projected_todo_002_rest_326=projected_todo_002_packed_326.
Proof. rewrite projected_todo_002_split_326 projected_todo_002_equal_327. reflexivity. Qed.
Definition projected_todo_002_packed_325 := projected_todo_002_chunk_325++projected_todo_002_packed_326.
Lemma projected_todo_002_equal_325 : projected_todo_002_rest_325=projected_todo_002_packed_325.
Proof. rewrite projected_todo_002_split_325 projected_todo_002_equal_326. reflexivity. Qed.
Definition projected_todo_002_packed_324 := projected_todo_002_chunk_324++projected_todo_002_packed_325.
Lemma projected_todo_002_equal_324 : projected_todo_002_rest_324=projected_todo_002_packed_324.
Proof. rewrite projected_todo_002_split_324 projected_todo_002_equal_325. reflexivity. Qed.
Definition projected_todo_002_packed_323 := projected_todo_002_chunk_323++projected_todo_002_packed_324.
Lemma projected_todo_002_equal_323 : projected_todo_002_rest_323=projected_todo_002_packed_323.
Proof. rewrite projected_todo_002_split_323 projected_todo_002_equal_324. reflexivity. Qed.
Definition projected_todo_002_packed_322 := projected_todo_002_chunk_322++projected_todo_002_packed_323.
Lemma projected_todo_002_equal_322 : projected_todo_002_rest_322=projected_todo_002_packed_322.
Proof. rewrite projected_todo_002_split_322 projected_todo_002_equal_323. reflexivity. Qed.
Definition projected_todo_002_packed_321 := projected_todo_002_chunk_321++projected_todo_002_packed_322.
Lemma projected_todo_002_equal_321 : projected_todo_002_rest_321=projected_todo_002_packed_321.
Proof. rewrite projected_todo_002_split_321 projected_todo_002_equal_322. reflexivity. Qed.
Definition projected_todo_002_packed_320 := projected_todo_002_chunk_320++projected_todo_002_packed_321.
Lemma projected_todo_002_equal_320 : projected_todo_002_rest_320=projected_todo_002_packed_320.
Proof. rewrite projected_todo_002_split_320 projected_todo_002_equal_321. reflexivity. Qed.
Definition projected_todo_002_packed_319 := projected_todo_002_chunk_319++projected_todo_002_packed_320.
Lemma projected_todo_002_equal_319 : projected_todo_002_rest_319=projected_todo_002_packed_319.
Proof. rewrite projected_todo_002_split_319 projected_todo_002_equal_320. reflexivity. Qed.
Definition projected_todo_002_packed_318 := projected_todo_002_chunk_318++projected_todo_002_packed_319.
Lemma projected_todo_002_equal_318 : projected_todo_002_rest_318=projected_todo_002_packed_318.
Proof. rewrite projected_todo_002_split_318 projected_todo_002_equal_319. reflexivity. Qed.
Definition projected_todo_002_packed_317 := projected_todo_002_chunk_317++projected_todo_002_packed_318.
Lemma projected_todo_002_equal_317 : projected_todo_002_rest_317=projected_todo_002_packed_317.
Proof. rewrite projected_todo_002_split_317 projected_todo_002_equal_318. reflexivity. Qed.
Definition projected_todo_002_packed_316 := projected_todo_002_chunk_316++projected_todo_002_packed_317.
Lemma projected_todo_002_equal_316 : projected_todo_002_rest_316=projected_todo_002_packed_316.
Proof. rewrite projected_todo_002_split_316 projected_todo_002_equal_317. reflexivity. Qed.
Definition projected_todo_002_packed_315 := projected_todo_002_chunk_315++projected_todo_002_packed_316.
Lemma projected_todo_002_equal_315 : projected_todo_002_rest_315=projected_todo_002_packed_315.
Proof. rewrite projected_todo_002_split_315 projected_todo_002_equal_316. reflexivity. Qed.
Definition projected_todo_002_packed_314 := projected_todo_002_chunk_314++projected_todo_002_packed_315.
Lemma projected_todo_002_equal_314 : projected_todo_002_rest_314=projected_todo_002_packed_314.
Proof. rewrite projected_todo_002_split_314 projected_todo_002_equal_315. reflexivity. Qed.
Definition projected_todo_002_packed_313 := projected_todo_002_chunk_313++projected_todo_002_packed_314.
Lemma projected_todo_002_equal_313 : projected_todo_002_rest_313=projected_todo_002_packed_313.
Proof. rewrite projected_todo_002_split_313 projected_todo_002_equal_314. reflexivity. Qed.
Definition projected_todo_002_packed_312 := projected_todo_002_chunk_312++projected_todo_002_packed_313.
Lemma projected_todo_002_equal_312 : projected_todo_002_rest_312=projected_todo_002_packed_312.
Proof. rewrite projected_todo_002_split_312 projected_todo_002_equal_313. reflexivity. Qed.
Definition projected_todo_002_packed_311 := projected_todo_002_chunk_311++projected_todo_002_packed_312.
Lemma projected_todo_002_equal_311 : projected_todo_002_rest_311=projected_todo_002_packed_311.
Proof. rewrite projected_todo_002_split_311 projected_todo_002_equal_312. reflexivity. Qed.
Definition projected_todo_002_packed_310 := projected_todo_002_chunk_310++projected_todo_002_packed_311.
Lemma projected_todo_002_equal_310 : projected_todo_002_rest_310=projected_todo_002_packed_310.
Proof. rewrite projected_todo_002_split_310 projected_todo_002_equal_311. reflexivity. Qed.
Definition projected_todo_002_packed_309 := projected_todo_002_chunk_309++projected_todo_002_packed_310.
Lemma projected_todo_002_equal_309 : projected_todo_002_rest_309=projected_todo_002_packed_309.
Proof. rewrite projected_todo_002_split_309 projected_todo_002_equal_310. reflexivity. Qed.
Definition projected_todo_002_packed_308 := projected_todo_002_chunk_308++projected_todo_002_packed_309.
Lemma projected_todo_002_equal_308 : projected_todo_002_rest_308=projected_todo_002_packed_308.
Proof. rewrite projected_todo_002_split_308 projected_todo_002_equal_309. reflexivity. Qed.
Definition projected_todo_002_packed_307 := projected_todo_002_chunk_307++projected_todo_002_packed_308.
Lemma projected_todo_002_equal_307 : projected_todo_002_rest_307=projected_todo_002_packed_307.
Proof. rewrite projected_todo_002_split_307 projected_todo_002_equal_308. reflexivity. Qed.
Definition projected_todo_002_packed_306 := projected_todo_002_chunk_306++projected_todo_002_packed_307.
Lemma projected_todo_002_equal_306 : projected_todo_002_rest_306=projected_todo_002_packed_306.
Proof. rewrite projected_todo_002_split_306 projected_todo_002_equal_307. reflexivity. Qed.
Definition projected_todo_002_packed_305 := projected_todo_002_chunk_305++projected_todo_002_packed_306.
Lemma projected_todo_002_equal_305 : projected_todo_002_rest_305=projected_todo_002_packed_305.
Proof. rewrite projected_todo_002_split_305 projected_todo_002_equal_306. reflexivity. Qed.
Definition projected_todo_002_packed_304 := projected_todo_002_chunk_304++projected_todo_002_packed_305.
Lemma projected_todo_002_equal_304 : projected_todo_002_rest_304=projected_todo_002_packed_304.
Proof. rewrite projected_todo_002_split_304 projected_todo_002_equal_305. reflexivity. Qed.
Definition projected_todo_002_packed_303 := projected_todo_002_chunk_303++projected_todo_002_packed_304.
Lemma projected_todo_002_equal_303 : projected_todo_002_rest_303=projected_todo_002_packed_303.
Proof. rewrite projected_todo_002_split_303 projected_todo_002_equal_304. reflexivity. Qed.
Definition projected_todo_002_packed_302 := projected_todo_002_chunk_302++projected_todo_002_packed_303.
Lemma projected_todo_002_equal_302 : projected_todo_002_rest_302=projected_todo_002_packed_302.
Proof. rewrite projected_todo_002_split_302 projected_todo_002_equal_303. reflexivity. Qed.
Definition projected_todo_002_packed_301 := projected_todo_002_chunk_301++projected_todo_002_packed_302.
Lemma projected_todo_002_equal_301 : projected_todo_002_rest_301=projected_todo_002_packed_301.
Proof. rewrite projected_todo_002_split_301 projected_todo_002_equal_302. reflexivity. Qed.
Definition projected_todo_002_packed_300 := projected_todo_002_chunk_300++projected_todo_002_packed_301.
Lemma projected_todo_002_equal_300 : projected_todo_002_rest_300=projected_todo_002_packed_300.
Proof. rewrite projected_todo_002_split_300 projected_todo_002_equal_301. reflexivity. Qed.
Definition projected_todo_002_packed_299 := projected_todo_002_chunk_299++projected_todo_002_packed_300.
Lemma projected_todo_002_equal_299 : projected_todo_002_rest_299=projected_todo_002_packed_299.
Proof. rewrite projected_todo_002_split_299 projected_todo_002_equal_300. reflexivity. Qed.
Definition projected_todo_002_packed_298 := projected_todo_002_chunk_298++projected_todo_002_packed_299.
Lemma projected_todo_002_equal_298 : projected_todo_002_rest_298=projected_todo_002_packed_298.
Proof. rewrite projected_todo_002_split_298 projected_todo_002_equal_299. reflexivity. Qed.
Definition projected_todo_002_packed_297 := projected_todo_002_chunk_297++projected_todo_002_packed_298.
Lemma projected_todo_002_equal_297 : projected_todo_002_rest_297=projected_todo_002_packed_297.
Proof. rewrite projected_todo_002_split_297 projected_todo_002_equal_298. reflexivity. Qed.
Definition projected_todo_002_packed_296 := projected_todo_002_chunk_296++projected_todo_002_packed_297.
Lemma projected_todo_002_equal_296 : projected_todo_002_rest_296=projected_todo_002_packed_296.
Proof. rewrite projected_todo_002_split_296 projected_todo_002_equal_297. reflexivity. Qed.
Definition projected_todo_002_packed_295 := projected_todo_002_chunk_295++projected_todo_002_packed_296.
Lemma projected_todo_002_equal_295 : projected_todo_002_rest_295=projected_todo_002_packed_295.
Proof. rewrite projected_todo_002_split_295 projected_todo_002_equal_296. reflexivity. Qed.
Definition projected_todo_002_packed_294 := projected_todo_002_chunk_294++projected_todo_002_packed_295.
Lemma projected_todo_002_equal_294 : projected_todo_002_rest_294=projected_todo_002_packed_294.
Proof. rewrite projected_todo_002_split_294 projected_todo_002_equal_295. reflexivity. Qed.
Definition projected_todo_002_packed_293 := projected_todo_002_chunk_293++projected_todo_002_packed_294.
Lemma projected_todo_002_equal_293 : projected_todo_002_rest_293=projected_todo_002_packed_293.
Proof. rewrite projected_todo_002_split_293 projected_todo_002_equal_294. reflexivity. Qed.
Definition projected_todo_002_packed_292 := projected_todo_002_chunk_292++projected_todo_002_packed_293.
Lemma projected_todo_002_equal_292 : projected_todo_002_rest_292=projected_todo_002_packed_292.
Proof. rewrite projected_todo_002_split_292 projected_todo_002_equal_293. reflexivity. Qed.
Definition projected_todo_002_packed_291 := projected_todo_002_chunk_291++projected_todo_002_packed_292.
Lemma projected_todo_002_equal_291 : projected_todo_002_rest_291=projected_todo_002_packed_291.
Proof. rewrite projected_todo_002_split_291 projected_todo_002_equal_292. reflexivity. Qed.
Definition projected_todo_002_packed_290 := projected_todo_002_chunk_290++projected_todo_002_packed_291.
Lemma projected_todo_002_equal_290 : projected_todo_002_rest_290=projected_todo_002_packed_290.
Proof. rewrite projected_todo_002_split_290 projected_todo_002_equal_291. reflexivity. Qed.
Definition projected_todo_002_packed_289 := projected_todo_002_chunk_289++projected_todo_002_packed_290.
Lemma projected_todo_002_equal_289 : projected_todo_002_rest_289=projected_todo_002_packed_289.
Proof. rewrite projected_todo_002_split_289 projected_todo_002_equal_290. reflexivity. Qed.
Definition projected_todo_002_packed_288 := projected_todo_002_chunk_288++projected_todo_002_packed_289.
Lemma projected_todo_002_equal_288 : projected_todo_002_rest_288=projected_todo_002_packed_288.
Proof. rewrite projected_todo_002_split_288 projected_todo_002_equal_289. reflexivity. Qed.
Definition projected_todo_002_packed_287 := projected_todo_002_chunk_287++projected_todo_002_packed_288.
Lemma projected_todo_002_equal_287 : projected_todo_002_rest_287=projected_todo_002_packed_287.
Proof. rewrite projected_todo_002_split_287 projected_todo_002_equal_288. reflexivity. Qed.
Definition projected_todo_002_packed_286 := projected_todo_002_chunk_286++projected_todo_002_packed_287.
Lemma projected_todo_002_equal_286 : projected_todo_002_rest_286=projected_todo_002_packed_286.
Proof. rewrite projected_todo_002_split_286 projected_todo_002_equal_287. reflexivity. Qed.
Definition projected_todo_002_packed_285 := projected_todo_002_chunk_285++projected_todo_002_packed_286.
Lemma projected_todo_002_equal_285 : projected_todo_002_rest_285=projected_todo_002_packed_285.
Proof. rewrite projected_todo_002_split_285 projected_todo_002_equal_286. reflexivity. Qed.
Definition projected_todo_002_packed_284 := projected_todo_002_chunk_284++projected_todo_002_packed_285.
Lemma projected_todo_002_equal_284 : projected_todo_002_rest_284=projected_todo_002_packed_284.
Proof. rewrite projected_todo_002_split_284 projected_todo_002_equal_285. reflexivity. Qed.
Definition projected_todo_002_packed_283 := projected_todo_002_chunk_283++projected_todo_002_packed_284.
Lemma projected_todo_002_equal_283 : projected_todo_002_rest_283=projected_todo_002_packed_283.
Proof. rewrite projected_todo_002_split_283 projected_todo_002_equal_284. reflexivity. Qed.
Definition projected_todo_002_packed_282 := projected_todo_002_chunk_282++projected_todo_002_packed_283.
Lemma projected_todo_002_equal_282 : projected_todo_002_rest_282=projected_todo_002_packed_282.
Proof. rewrite projected_todo_002_split_282 projected_todo_002_equal_283. reflexivity. Qed.
Definition projected_todo_002_packed_281 := projected_todo_002_chunk_281++projected_todo_002_packed_282.
Lemma projected_todo_002_equal_281 : projected_todo_002_rest_281=projected_todo_002_packed_281.
Proof. rewrite projected_todo_002_split_281 projected_todo_002_equal_282. reflexivity. Qed.
Definition projected_todo_002_packed_280 := projected_todo_002_chunk_280++projected_todo_002_packed_281.
Lemma projected_todo_002_equal_280 : projected_todo_002_rest_280=projected_todo_002_packed_280.
Proof. rewrite projected_todo_002_split_280 projected_todo_002_equal_281. reflexivity. Qed.
Definition projected_todo_002_packed_279 := projected_todo_002_chunk_279++projected_todo_002_packed_280.
Lemma projected_todo_002_equal_279 : projected_todo_002_rest_279=projected_todo_002_packed_279.
Proof. rewrite projected_todo_002_split_279 projected_todo_002_equal_280. reflexivity. Qed.
Definition projected_todo_002_packed_278 := projected_todo_002_chunk_278++projected_todo_002_packed_279.
Lemma projected_todo_002_equal_278 : projected_todo_002_rest_278=projected_todo_002_packed_278.
Proof. rewrite projected_todo_002_split_278 projected_todo_002_equal_279. reflexivity. Qed.
Definition projected_todo_002_packed_277 := projected_todo_002_chunk_277++projected_todo_002_packed_278.
Lemma projected_todo_002_equal_277 : projected_todo_002_rest_277=projected_todo_002_packed_277.
Proof. rewrite projected_todo_002_split_277 projected_todo_002_equal_278. reflexivity. Qed.
Definition projected_todo_002_packed_276 := projected_todo_002_chunk_276++projected_todo_002_packed_277.
Lemma projected_todo_002_equal_276 : projected_todo_002_rest_276=projected_todo_002_packed_276.
Proof. rewrite projected_todo_002_split_276 projected_todo_002_equal_277. reflexivity. Qed.
Definition projected_todo_002_packed_275 := projected_todo_002_chunk_275++projected_todo_002_packed_276.
Lemma projected_todo_002_equal_275 : projected_todo_002_rest_275=projected_todo_002_packed_275.
Proof. rewrite projected_todo_002_split_275 projected_todo_002_equal_276. reflexivity. Qed.
Definition projected_todo_002_packed_274 := projected_todo_002_chunk_274++projected_todo_002_packed_275.
Lemma projected_todo_002_equal_274 : projected_todo_002_rest_274=projected_todo_002_packed_274.
Proof. rewrite projected_todo_002_split_274 projected_todo_002_equal_275. reflexivity. Qed.
Definition projected_todo_002_packed_273 := projected_todo_002_chunk_273++projected_todo_002_packed_274.
Lemma projected_todo_002_equal_273 : projected_todo_002_rest_273=projected_todo_002_packed_273.
Proof. rewrite projected_todo_002_split_273 projected_todo_002_equal_274. reflexivity. Qed.
Definition projected_todo_002_packed_272 := projected_todo_002_chunk_272++projected_todo_002_packed_273.
Lemma projected_todo_002_equal_272 : projected_todo_002_rest_272=projected_todo_002_packed_272.
Proof. rewrite projected_todo_002_split_272 projected_todo_002_equal_273. reflexivity. Qed.
Definition projected_todo_002_packed_271 := projected_todo_002_chunk_271++projected_todo_002_packed_272.
Lemma projected_todo_002_equal_271 : projected_todo_002_rest_271=projected_todo_002_packed_271.
Proof. rewrite projected_todo_002_split_271 projected_todo_002_equal_272. reflexivity. Qed.
Definition projected_todo_002_packed_270 := projected_todo_002_chunk_270++projected_todo_002_packed_271.
Lemma projected_todo_002_equal_270 : projected_todo_002_rest_270=projected_todo_002_packed_270.
Proof. rewrite projected_todo_002_split_270 projected_todo_002_equal_271. reflexivity. Qed.
Definition projected_todo_002_packed_269 := projected_todo_002_chunk_269++projected_todo_002_packed_270.
Lemma projected_todo_002_equal_269 : projected_todo_002_rest_269=projected_todo_002_packed_269.
Proof. rewrite projected_todo_002_split_269 projected_todo_002_equal_270. reflexivity. Qed.
Definition projected_todo_002_packed_268 := projected_todo_002_chunk_268++projected_todo_002_packed_269.
Lemma projected_todo_002_equal_268 : projected_todo_002_rest_268=projected_todo_002_packed_268.
Proof. rewrite projected_todo_002_split_268 projected_todo_002_equal_269. reflexivity. Qed.
Definition projected_todo_002_packed_267 := projected_todo_002_chunk_267++projected_todo_002_packed_268.
Lemma projected_todo_002_equal_267 : projected_todo_002_rest_267=projected_todo_002_packed_267.
Proof. rewrite projected_todo_002_split_267 projected_todo_002_equal_268. reflexivity. Qed.
Definition projected_todo_002_packed_266 := projected_todo_002_chunk_266++projected_todo_002_packed_267.
Lemma projected_todo_002_equal_266 : projected_todo_002_rest_266=projected_todo_002_packed_266.
Proof. rewrite projected_todo_002_split_266 projected_todo_002_equal_267. reflexivity. Qed.
Definition projected_todo_002_packed_265 := projected_todo_002_chunk_265++projected_todo_002_packed_266.
Lemma projected_todo_002_equal_265 : projected_todo_002_rest_265=projected_todo_002_packed_265.
Proof. rewrite projected_todo_002_split_265 projected_todo_002_equal_266. reflexivity. Qed.
Definition projected_todo_002_packed_264 := projected_todo_002_chunk_264++projected_todo_002_packed_265.
Lemma projected_todo_002_equal_264 : projected_todo_002_rest_264=projected_todo_002_packed_264.
Proof. rewrite projected_todo_002_split_264 projected_todo_002_equal_265. reflexivity. Qed.
Definition projected_todo_002_packed_263 := projected_todo_002_chunk_263++projected_todo_002_packed_264.
Lemma projected_todo_002_equal_263 : projected_todo_002_rest_263=projected_todo_002_packed_263.
Proof. rewrite projected_todo_002_split_263 projected_todo_002_equal_264. reflexivity. Qed.
Definition projected_todo_002_packed_262 := projected_todo_002_chunk_262++projected_todo_002_packed_263.
Lemma projected_todo_002_equal_262 : projected_todo_002_rest_262=projected_todo_002_packed_262.
Proof. rewrite projected_todo_002_split_262 projected_todo_002_equal_263. reflexivity. Qed.
Definition projected_todo_002_packed_261 := projected_todo_002_chunk_261++projected_todo_002_packed_262.
Lemma projected_todo_002_equal_261 : projected_todo_002_rest_261=projected_todo_002_packed_261.
Proof. rewrite projected_todo_002_split_261 projected_todo_002_equal_262. reflexivity. Qed.
Definition projected_todo_002_packed_260 := projected_todo_002_chunk_260++projected_todo_002_packed_261.
Lemma projected_todo_002_equal_260 : projected_todo_002_rest_260=projected_todo_002_packed_260.
Proof. rewrite projected_todo_002_split_260 projected_todo_002_equal_261. reflexivity. Qed.
Definition projected_todo_002_packed_259 := projected_todo_002_chunk_259++projected_todo_002_packed_260.
Lemma projected_todo_002_equal_259 : projected_todo_002_rest_259=projected_todo_002_packed_259.
Proof. rewrite projected_todo_002_split_259 projected_todo_002_equal_260. reflexivity. Qed.
Definition projected_todo_002_packed_258 := projected_todo_002_chunk_258++projected_todo_002_packed_259.
Lemma projected_todo_002_equal_258 : projected_todo_002_rest_258=projected_todo_002_packed_258.
Proof. rewrite projected_todo_002_split_258 projected_todo_002_equal_259. reflexivity. Qed.
Definition projected_todo_002_packed_257 := projected_todo_002_chunk_257++projected_todo_002_packed_258.
Lemma projected_todo_002_equal_257 : projected_todo_002_rest_257=projected_todo_002_packed_257.
Proof. rewrite projected_todo_002_split_257 projected_todo_002_equal_258. reflexivity. Qed.
Definition projected_todo_002_packed_256 := projected_todo_002_chunk_256++projected_todo_002_packed_257.
Lemma projected_todo_002_equal_256 : projected_todo_002_rest_256=projected_todo_002_packed_256.
Proof. rewrite projected_todo_002_split_256 projected_todo_002_equal_257. reflexivity. Qed.
Definition projected_todo_002_packed_255 := projected_todo_002_chunk_255++projected_todo_002_packed_256.
Lemma projected_todo_002_equal_255 : projected_todo_002_rest_255=projected_todo_002_packed_255.
Proof. rewrite projected_todo_002_split_255 projected_todo_002_equal_256. reflexivity. Qed.
Definition projected_todo_002_packed_254 := projected_todo_002_chunk_254++projected_todo_002_packed_255.
Lemma projected_todo_002_equal_254 : projected_todo_002_rest_254=projected_todo_002_packed_254.
Proof. rewrite projected_todo_002_split_254 projected_todo_002_equal_255. reflexivity. Qed.
Definition projected_todo_002_packed_253 := projected_todo_002_chunk_253++projected_todo_002_packed_254.
Lemma projected_todo_002_equal_253 : projected_todo_002_rest_253=projected_todo_002_packed_253.
Proof. rewrite projected_todo_002_split_253 projected_todo_002_equal_254. reflexivity. Qed.
Definition projected_todo_002_packed_252 := projected_todo_002_chunk_252++projected_todo_002_packed_253.
Lemma projected_todo_002_equal_252 : projected_todo_002_rest_252=projected_todo_002_packed_252.
Proof. rewrite projected_todo_002_split_252 projected_todo_002_equal_253. reflexivity. Qed.
Definition projected_todo_002_packed_251 := projected_todo_002_chunk_251++projected_todo_002_packed_252.
Lemma projected_todo_002_equal_251 : projected_todo_002_rest_251=projected_todo_002_packed_251.
Proof. rewrite projected_todo_002_split_251 projected_todo_002_equal_252. reflexivity. Qed.
Definition projected_todo_002_packed_250 := projected_todo_002_chunk_250++projected_todo_002_packed_251.
Lemma projected_todo_002_equal_250 : projected_todo_002_rest_250=projected_todo_002_packed_250.
Proof. rewrite projected_todo_002_split_250 projected_todo_002_equal_251. reflexivity. Qed.
Definition projected_todo_002_packed_249 := projected_todo_002_chunk_249++projected_todo_002_packed_250.
Lemma projected_todo_002_equal_249 : projected_todo_002_rest_249=projected_todo_002_packed_249.
Proof. rewrite projected_todo_002_split_249 projected_todo_002_equal_250. reflexivity. Qed.
Definition projected_todo_002_packed_248 := projected_todo_002_chunk_248++projected_todo_002_packed_249.
Lemma projected_todo_002_equal_248 : projected_todo_002_rest_248=projected_todo_002_packed_248.
Proof. rewrite projected_todo_002_split_248 projected_todo_002_equal_249. reflexivity. Qed.
Definition projected_todo_002_packed_247 := projected_todo_002_chunk_247++projected_todo_002_packed_248.
Lemma projected_todo_002_equal_247 : projected_todo_002_rest_247=projected_todo_002_packed_247.
Proof. rewrite projected_todo_002_split_247 projected_todo_002_equal_248. reflexivity. Qed.
Definition projected_todo_002_packed_246 := projected_todo_002_chunk_246++projected_todo_002_packed_247.
Lemma projected_todo_002_equal_246 : projected_todo_002_rest_246=projected_todo_002_packed_246.
Proof. rewrite projected_todo_002_split_246 projected_todo_002_equal_247. reflexivity. Qed.
Definition projected_todo_002_packed_245 := projected_todo_002_chunk_245++projected_todo_002_packed_246.
Lemma projected_todo_002_equal_245 : projected_todo_002_rest_245=projected_todo_002_packed_245.
Proof. rewrite projected_todo_002_split_245 projected_todo_002_equal_246. reflexivity. Qed.
Definition projected_todo_002_packed_244 := projected_todo_002_chunk_244++projected_todo_002_packed_245.
Lemma projected_todo_002_equal_244 : projected_todo_002_rest_244=projected_todo_002_packed_244.
Proof. rewrite projected_todo_002_split_244 projected_todo_002_equal_245. reflexivity. Qed.
Definition projected_todo_002_packed_243 := projected_todo_002_chunk_243++projected_todo_002_packed_244.
Lemma projected_todo_002_equal_243 : projected_todo_002_rest_243=projected_todo_002_packed_243.
Proof. rewrite projected_todo_002_split_243 projected_todo_002_equal_244. reflexivity. Qed.
Definition projected_todo_002_packed_242 := projected_todo_002_chunk_242++projected_todo_002_packed_243.
Lemma projected_todo_002_equal_242 : projected_todo_002_rest_242=projected_todo_002_packed_242.
Proof. rewrite projected_todo_002_split_242 projected_todo_002_equal_243. reflexivity. Qed.
Definition projected_todo_002_packed_241 := projected_todo_002_chunk_241++projected_todo_002_packed_242.
Lemma projected_todo_002_equal_241 : projected_todo_002_rest_241=projected_todo_002_packed_241.
Proof. rewrite projected_todo_002_split_241 projected_todo_002_equal_242. reflexivity. Qed.
Definition projected_todo_002_packed_240 := projected_todo_002_chunk_240++projected_todo_002_packed_241.
Lemma projected_todo_002_equal_240 : projected_todo_002_rest_240=projected_todo_002_packed_240.
Proof. rewrite projected_todo_002_split_240 projected_todo_002_equal_241. reflexivity. Qed.
Definition projected_todo_002_packed_239 := projected_todo_002_chunk_239++projected_todo_002_packed_240.
Lemma projected_todo_002_equal_239 : projected_todo_002_rest_239=projected_todo_002_packed_239.
Proof. rewrite projected_todo_002_split_239 projected_todo_002_equal_240. reflexivity. Qed.
Definition projected_todo_002_packed_238 := projected_todo_002_chunk_238++projected_todo_002_packed_239.
Lemma projected_todo_002_equal_238 : projected_todo_002_rest_238=projected_todo_002_packed_238.
Proof. rewrite projected_todo_002_split_238 projected_todo_002_equal_239. reflexivity. Qed.
Definition projected_todo_002_packed_237 := projected_todo_002_chunk_237++projected_todo_002_packed_238.
Lemma projected_todo_002_equal_237 : projected_todo_002_rest_237=projected_todo_002_packed_237.
Proof. rewrite projected_todo_002_split_237 projected_todo_002_equal_238. reflexivity. Qed.
Definition projected_todo_002_packed_236 := projected_todo_002_chunk_236++projected_todo_002_packed_237.
Lemma projected_todo_002_equal_236 : projected_todo_002_rest_236=projected_todo_002_packed_236.
Proof. rewrite projected_todo_002_split_236 projected_todo_002_equal_237. reflexivity. Qed.
Definition projected_todo_002_packed_235 := projected_todo_002_chunk_235++projected_todo_002_packed_236.
Lemma projected_todo_002_equal_235 : projected_todo_002_rest_235=projected_todo_002_packed_235.
Proof. rewrite projected_todo_002_split_235 projected_todo_002_equal_236. reflexivity. Qed.
Definition projected_todo_002_packed_234 := projected_todo_002_chunk_234++projected_todo_002_packed_235.
Lemma projected_todo_002_equal_234 : projected_todo_002_rest_234=projected_todo_002_packed_234.
Proof. rewrite projected_todo_002_split_234 projected_todo_002_equal_235. reflexivity. Qed.
Definition projected_todo_002_packed_233 := projected_todo_002_chunk_233++projected_todo_002_packed_234.
Lemma projected_todo_002_equal_233 : projected_todo_002_rest_233=projected_todo_002_packed_233.
Proof. rewrite projected_todo_002_split_233 projected_todo_002_equal_234. reflexivity. Qed.
Definition projected_todo_002_packed_232 := projected_todo_002_chunk_232++projected_todo_002_packed_233.
Lemma projected_todo_002_equal_232 : projected_todo_002_rest_232=projected_todo_002_packed_232.
Proof. rewrite projected_todo_002_split_232 projected_todo_002_equal_233. reflexivity. Qed.
Definition projected_todo_002_packed_231 := projected_todo_002_chunk_231++projected_todo_002_packed_232.
Lemma projected_todo_002_equal_231 : projected_todo_002_rest_231=projected_todo_002_packed_231.
Proof. rewrite projected_todo_002_split_231 projected_todo_002_equal_232. reflexivity. Qed.
Definition projected_todo_002_packed_230 := projected_todo_002_chunk_230++projected_todo_002_packed_231.
Lemma projected_todo_002_equal_230 : projected_todo_002_rest_230=projected_todo_002_packed_230.
Proof. rewrite projected_todo_002_split_230 projected_todo_002_equal_231. reflexivity. Qed.
Definition projected_todo_002_packed_229 := projected_todo_002_chunk_229++projected_todo_002_packed_230.
Lemma projected_todo_002_equal_229 : projected_todo_002_rest_229=projected_todo_002_packed_229.
Proof. rewrite projected_todo_002_split_229 projected_todo_002_equal_230. reflexivity. Qed.
Definition projected_todo_002_packed_228 := projected_todo_002_chunk_228++projected_todo_002_packed_229.
Lemma projected_todo_002_equal_228 : projected_todo_002_rest_228=projected_todo_002_packed_228.
Proof. rewrite projected_todo_002_split_228 projected_todo_002_equal_229. reflexivity. Qed.
Definition projected_todo_002_packed_227 := projected_todo_002_chunk_227++projected_todo_002_packed_228.
Lemma projected_todo_002_equal_227 : projected_todo_002_rest_227=projected_todo_002_packed_227.
Proof. rewrite projected_todo_002_split_227 projected_todo_002_equal_228. reflexivity. Qed.
Definition projected_todo_002_packed_226 := projected_todo_002_chunk_226++projected_todo_002_packed_227.
Lemma projected_todo_002_equal_226 : projected_todo_002_rest_226=projected_todo_002_packed_226.
Proof. rewrite projected_todo_002_split_226 projected_todo_002_equal_227. reflexivity. Qed.
Definition projected_todo_002_packed_225 := projected_todo_002_chunk_225++projected_todo_002_packed_226.
Lemma projected_todo_002_equal_225 : projected_todo_002_rest_225=projected_todo_002_packed_225.
Proof. rewrite projected_todo_002_split_225 projected_todo_002_equal_226. reflexivity. Qed.
Definition projected_todo_002_packed_224 := projected_todo_002_chunk_224++projected_todo_002_packed_225.
Lemma projected_todo_002_equal_224 : projected_todo_002_rest_224=projected_todo_002_packed_224.
Proof. rewrite projected_todo_002_split_224 projected_todo_002_equal_225. reflexivity. Qed.
Definition projected_todo_002_packed_223 := projected_todo_002_chunk_223++projected_todo_002_packed_224.
Lemma projected_todo_002_equal_223 : projected_todo_002_rest_223=projected_todo_002_packed_223.
Proof. rewrite projected_todo_002_split_223 projected_todo_002_equal_224. reflexivity. Qed.
Definition projected_todo_002_packed_222 := projected_todo_002_chunk_222++projected_todo_002_packed_223.
Lemma projected_todo_002_equal_222 : projected_todo_002_rest_222=projected_todo_002_packed_222.
Proof. rewrite projected_todo_002_split_222 projected_todo_002_equal_223. reflexivity. Qed.
Definition projected_todo_002_packed_221 := projected_todo_002_chunk_221++projected_todo_002_packed_222.
Lemma projected_todo_002_equal_221 : projected_todo_002_rest_221=projected_todo_002_packed_221.
Proof. rewrite projected_todo_002_split_221 projected_todo_002_equal_222. reflexivity. Qed.
Definition projected_todo_002_packed_220 := projected_todo_002_chunk_220++projected_todo_002_packed_221.
Lemma projected_todo_002_equal_220 : projected_todo_002_rest_220=projected_todo_002_packed_220.
Proof. rewrite projected_todo_002_split_220 projected_todo_002_equal_221. reflexivity. Qed.
Definition projected_todo_002_packed_219 := projected_todo_002_chunk_219++projected_todo_002_packed_220.
Lemma projected_todo_002_equal_219 : projected_todo_002_rest_219=projected_todo_002_packed_219.
Proof. rewrite projected_todo_002_split_219 projected_todo_002_equal_220. reflexivity. Qed.
Definition projected_todo_002_packed_218 := projected_todo_002_chunk_218++projected_todo_002_packed_219.
Lemma projected_todo_002_equal_218 : projected_todo_002_rest_218=projected_todo_002_packed_218.
Proof. rewrite projected_todo_002_split_218 projected_todo_002_equal_219. reflexivity. Qed.
Definition projected_todo_002_packed_217 := projected_todo_002_chunk_217++projected_todo_002_packed_218.
Lemma projected_todo_002_equal_217 : projected_todo_002_rest_217=projected_todo_002_packed_217.
Proof. rewrite projected_todo_002_split_217 projected_todo_002_equal_218. reflexivity. Qed.
Definition projected_todo_002_packed_216 := projected_todo_002_chunk_216++projected_todo_002_packed_217.
Lemma projected_todo_002_equal_216 : projected_todo_002_rest_216=projected_todo_002_packed_216.
Proof. rewrite projected_todo_002_split_216 projected_todo_002_equal_217. reflexivity. Qed.
Definition projected_todo_002_packed_215 := projected_todo_002_chunk_215++projected_todo_002_packed_216.
Lemma projected_todo_002_equal_215 : projected_todo_002_rest_215=projected_todo_002_packed_215.
Proof. rewrite projected_todo_002_split_215 projected_todo_002_equal_216. reflexivity. Qed.
Definition projected_todo_002_packed_214 := projected_todo_002_chunk_214++projected_todo_002_packed_215.
Lemma projected_todo_002_equal_214 : projected_todo_002_rest_214=projected_todo_002_packed_214.
Proof. rewrite projected_todo_002_split_214 projected_todo_002_equal_215. reflexivity. Qed.
Definition projected_todo_002_packed_213 := projected_todo_002_chunk_213++projected_todo_002_packed_214.
Lemma projected_todo_002_equal_213 : projected_todo_002_rest_213=projected_todo_002_packed_213.
Proof. rewrite projected_todo_002_split_213 projected_todo_002_equal_214. reflexivity. Qed.
Definition projected_todo_002_packed_212 := projected_todo_002_chunk_212++projected_todo_002_packed_213.
Lemma projected_todo_002_equal_212 : projected_todo_002_rest_212=projected_todo_002_packed_212.
Proof. rewrite projected_todo_002_split_212 projected_todo_002_equal_213. reflexivity. Qed.
Definition projected_todo_002_packed_211 := projected_todo_002_chunk_211++projected_todo_002_packed_212.
Lemma projected_todo_002_equal_211 : projected_todo_002_rest_211=projected_todo_002_packed_211.
Proof. rewrite projected_todo_002_split_211 projected_todo_002_equal_212. reflexivity. Qed.
Definition projected_todo_002_packed_210 := projected_todo_002_chunk_210++projected_todo_002_packed_211.
Lemma projected_todo_002_equal_210 : projected_todo_002_rest_210=projected_todo_002_packed_210.
Proof. rewrite projected_todo_002_split_210 projected_todo_002_equal_211. reflexivity. Qed.
Definition projected_todo_002_packed_209 := projected_todo_002_chunk_209++projected_todo_002_packed_210.
Lemma projected_todo_002_equal_209 : projected_todo_002_rest_209=projected_todo_002_packed_209.
Proof. rewrite projected_todo_002_split_209 projected_todo_002_equal_210. reflexivity. Qed.
Definition projected_todo_002_packed_208 := projected_todo_002_chunk_208++projected_todo_002_packed_209.
Lemma projected_todo_002_equal_208 : projected_todo_002_rest_208=projected_todo_002_packed_208.
Proof. rewrite projected_todo_002_split_208 projected_todo_002_equal_209. reflexivity. Qed.
Definition projected_todo_002_packed_207 := projected_todo_002_chunk_207++projected_todo_002_packed_208.
Lemma projected_todo_002_equal_207 : projected_todo_002_rest_207=projected_todo_002_packed_207.
Proof. rewrite projected_todo_002_split_207 projected_todo_002_equal_208. reflexivity. Qed.
Definition projected_todo_002_packed_206 := projected_todo_002_chunk_206++projected_todo_002_packed_207.
Lemma projected_todo_002_equal_206 : projected_todo_002_rest_206=projected_todo_002_packed_206.
Proof. rewrite projected_todo_002_split_206 projected_todo_002_equal_207. reflexivity. Qed.
Definition projected_todo_002_packed_205 := projected_todo_002_chunk_205++projected_todo_002_packed_206.
Lemma projected_todo_002_equal_205 : projected_todo_002_rest_205=projected_todo_002_packed_205.
Proof. rewrite projected_todo_002_split_205 projected_todo_002_equal_206. reflexivity. Qed.
Definition projected_todo_002_packed_204 := projected_todo_002_chunk_204++projected_todo_002_packed_205.
Lemma projected_todo_002_equal_204 : projected_todo_002_rest_204=projected_todo_002_packed_204.
Proof. rewrite projected_todo_002_split_204 projected_todo_002_equal_205. reflexivity. Qed.
Definition projected_todo_002_packed_203 := projected_todo_002_chunk_203++projected_todo_002_packed_204.
Lemma projected_todo_002_equal_203 : projected_todo_002_rest_203=projected_todo_002_packed_203.
Proof. rewrite projected_todo_002_split_203 projected_todo_002_equal_204. reflexivity. Qed.
Definition projected_todo_002_packed_202 := projected_todo_002_chunk_202++projected_todo_002_packed_203.
Lemma projected_todo_002_equal_202 : projected_todo_002_rest_202=projected_todo_002_packed_202.
Proof. rewrite projected_todo_002_split_202 projected_todo_002_equal_203. reflexivity. Qed.
Definition projected_todo_002_packed_201 := projected_todo_002_chunk_201++projected_todo_002_packed_202.
Lemma projected_todo_002_equal_201 : projected_todo_002_rest_201=projected_todo_002_packed_201.
Proof. rewrite projected_todo_002_split_201 projected_todo_002_equal_202. reflexivity. Qed.
Definition projected_todo_002_packed_200 := projected_todo_002_chunk_200++projected_todo_002_packed_201.
Lemma projected_todo_002_equal_200 : projected_todo_002_rest_200=projected_todo_002_packed_200.
Proof. rewrite projected_todo_002_split_200 projected_todo_002_equal_201. reflexivity. Qed.
Definition projected_todo_002_packed_199 := projected_todo_002_chunk_199++projected_todo_002_packed_200.
Lemma projected_todo_002_equal_199 : projected_todo_002_rest_199=projected_todo_002_packed_199.
Proof. rewrite projected_todo_002_split_199 projected_todo_002_equal_200. reflexivity. Qed.
Definition projected_todo_002_packed_198 := projected_todo_002_chunk_198++projected_todo_002_packed_199.
Lemma projected_todo_002_equal_198 : projected_todo_002_rest_198=projected_todo_002_packed_198.
Proof. rewrite projected_todo_002_split_198 projected_todo_002_equal_199. reflexivity. Qed.
Definition projected_todo_002_packed_197 := projected_todo_002_chunk_197++projected_todo_002_packed_198.
Lemma projected_todo_002_equal_197 : projected_todo_002_rest_197=projected_todo_002_packed_197.
Proof. rewrite projected_todo_002_split_197 projected_todo_002_equal_198. reflexivity. Qed.
Definition projected_todo_002_packed_196 := projected_todo_002_chunk_196++projected_todo_002_packed_197.
Lemma projected_todo_002_equal_196 : projected_todo_002_rest_196=projected_todo_002_packed_196.
Proof. rewrite projected_todo_002_split_196 projected_todo_002_equal_197. reflexivity. Qed.
Definition projected_todo_002_packed_195 := projected_todo_002_chunk_195++projected_todo_002_packed_196.
Lemma projected_todo_002_equal_195 : projected_todo_002_rest_195=projected_todo_002_packed_195.
Proof. rewrite projected_todo_002_split_195 projected_todo_002_equal_196. reflexivity. Qed.
Definition projected_todo_002_packed_194 := projected_todo_002_chunk_194++projected_todo_002_packed_195.
Lemma projected_todo_002_equal_194 : projected_todo_002_rest_194=projected_todo_002_packed_194.
Proof. rewrite projected_todo_002_split_194 projected_todo_002_equal_195. reflexivity. Qed.
Definition projected_todo_002_packed_193 := projected_todo_002_chunk_193++projected_todo_002_packed_194.
Lemma projected_todo_002_equal_193 : projected_todo_002_rest_193=projected_todo_002_packed_193.
Proof. rewrite projected_todo_002_split_193 projected_todo_002_equal_194. reflexivity. Qed.
Definition projected_todo_002_packed_192 := projected_todo_002_chunk_192++projected_todo_002_packed_193.
Lemma projected_todo_002_equal_192 : projected_todo_002_rest_192=projected_todo_002_packed_192.
Proof. rewrite projected_todo_002_split_192 projected_todo_002_equal_193. reflexivity. Qed.
Definition projected_todo_002_packed_191 := projected_todo_002_chunk_191++projected_todo_002_packed_192.
Lemma projected_todo_002_equal_191 : projected_todo_002_rest_191=projected_todo_002_packed_191.
Proof. rewrite projected_todo_002_split_191 projected_todo_002_equal_192. reflexivity. Qed.
Definition projected_todo_002_packed_190 := projected_todo_002_chunk_190++projected_todo_002_packed_191.
Lemma projected_todo_002_equal_190 : projected_todo_002_rest_190=projected_todo_002_packed_190.
Proof. rewrite projected_todo_002_split_190 projected_todo_002_equal_191. reflexivity. Qed.
Definition projected_todo_002_packed_189 := projected_todo_002_chunk_189++projected_todo_002_packed_190.
Lemma projected_todo_002_equal_189 : projected_todo_002_rest_189=projected_todo_002_packed_189.
Proof. rewrite projected_todo_002_split_189 projected_todo_002_equal_190. reflexivity. Qed.
Definition projected_todo_002_packed_188 := projected_todo_002_chunk_188++projected_todo_002_packed_189.
Lemma projected_todo_002_equal_188 : projected_todo_002_rest_188=projected_todo_002_packed_188.
Proof. rewrite projected_todo_002_split_188 projected_todo_002_equal_189. reflexivity. Qed.
Definition projected_todo_002_packed_187 := projected_todo_002_chunk_187++projected_todo_002_packed_188.
Lemma projected_todo_002_equal_187 : projected_todo_002_rest_187=projected_todo_002_packed_187.
Proof. rewrite projected_todo_002_split_187 projected_todo_002_equal_188. reflexivity. Qed.
Definition projected_todo_002_packed_186 := projected_todo_002_chunk_186++projected_todo_002_packed_187.
Lemma projected_todo_002_equal_186 : projected_todo_002_rest_186=projected_todo_002_packed_186.
Proof. rewrite projected_todo_002_split_186 projected_todo_002_equal_187. reflexivity. Qed.
Definition projected_todo_002_packed_185 := projected_todo_002_chunk_185++projected_todo_002_packed_186.
Lemma projected_todo_002_equal_185 : projected_todo_002_rest_185=projected_todo_002_packed_185.
Proof. rewrite projected_todo_002_split_185 projected_todo_002_equal_186. reflexivity. Qed.
Definition projected_todo_002_packed_184 := projected_todo_002_chunk_184++projected_todo_002_packed_185.
Lemma projected_todo_002_equal_184 : projected_todo_002_rest_184=projected_todo_002_packed_184.
Proof. rewrite projected_todo_002_split_184 projected_todo_002_equal_185. reflexivity. Qed.
Definition projected_todo_002_packed_183 := projected_todo_002_chunk_183++projected_todo_002_packed_184.
Lemma projected_todo_002_equal_183 : projected_todo_002_rest_183=projected_todo_002_packed_183.
Proof. rewrite projected_todo_002_split_183 projected_todo_002_equal_184. reflexivity. Qed.
Definition projected_todo_002_packed_182 := projected_todo_002_chunk_182++projected_todo_002_packed_183.
Lemma projected_todo_002_equal_182 : projected_todo_002_rest_182=projected_todo_002_packed_182.
Proof. rewrite projected_todo_002_split_182 projected_todo_002_equal_183. reflexivity. Qed.
Definition projected_todo_002_packed_181 := projected_todo_002_chunk_181++projected_todo_002_packed_182.
Lemma projected_todo_002_equal_181 : projected_todo_002_rest_181=projected_todo_002_packed_181.
Proof. rewrite projected_todo_002_split_181 projected_todo_002_equal_182. reflexivity. Qed.
Definition projected_todo_002_packed_180 := projected_todo_002_chunk_180++projected_todo_002_packed_181.
Lemma projected_todo_002_equal_180 : projected_todo_002_rest_180=projected_todo_002_packed_180.
Proof. rewrite projected_todo_002_split_180 projected_todo_002_equal_181. reflexivity. Qed.
Definition projected_todo_002_packed_179 := projected_todo_002_chunk_179++projected_todo_002_packed_180.
Lemma projected_todo_002_equal_179 : projected_todo_002_rest_179=projected_todo_002_packed_179.
Proof. rewrite projected_todo_002_split_179 projected_todo_002_equal_180. reflexivity. Qed.
Definition projected_todo_002_packed_178 := projected_todo_002_chunk_178++projected_todo_002_packed_179.
Lemma projected_todo_002_equal_178 : projected_todo_002_rest_178=projected_todo_002_packed_178.
Proof. rewrite projected_todo_002_split_178 projected_todo_002_equal_179. reflexivity. Qed.
Definition projected_todo_002_packed_177 := projected_todo_002_chunk_177++projected_todo_002_packed_178.
Lemma projected_todo_002_equal_177 : projected_todo_002_rest_177=projected_todo_002_packed_177.
Proof. rewrite projected_todo_002_split_177 projected_todo_002_equal_178. reflexivity. Qed.
Definition projected_todo_002_packed_176 := projected_todo_002_chunk_176++projected_todo_002_packed_177.
Lemma projected_todo_002_equal_176 : projected_todo_002_rest_176=projected_todo_002_packed_176.
Proof. rewrite projected_todo_002_split_176 projected_todo_002_equal_177. reflexivity. Qed.
Definition projected_todo_002_packed_175 := projected_todo_002_chunk_175++projected_todo_002_packed_176.
Lemma projected_todo_002_equal_175 : projected_todo_002_rest_175=projected_todo_002_packed_175.
Proof. rewrite projected_todo_002_split_175 projected_todo_002_equal_176. reflexivity. Qed.
Definition projected_todo_002_packed_174 := projected_todo_002_chunk_174++projected_todo_002_packed_175.
Lemma projected_todo_002_equal_174 : projected_todo_002_rest_174=projected_todo_002_packed_174.
Proof. rewrite projected_todo_002_split_174 projected_todo_002_equal_175. reflexivity. Qed.
Definition projected_todo_002_packed_173 := projected_todo_002_chunk_173++projected_todo_002_packed_174.
Lemma projected_todo_002_equal_173 : projected_todo_002_rest_173=projected_todo_002_packed_173.
Proof. rewrite projected_todo_002_split_173 projected_todo_002_equal_174. reflexivity. Qed.
Definition projected_todo_002_packed_172 := projected_todo_002_chunk_172++projected_todo_002_packed_173.
Lemma projected_todo_002_equal_172 : projected_todo_002_rest_172=projected_todo_002_packed_172.
Proof. rewrite projected_todo_002_split_172 projected_todo_002_equal_173. reflexivity. Qed.
Definition projected_todo_002_packed_171 := projected_todo_002_chunk_171++projected_todo_002_packed_172.
Lemma projected_todo_002_equal_171 : projected_todo_002_rest_171=projected_todo_002_packed_171.
Proof. rewrite projected_todo_002_split_171 projected_todo_002_equal_172. reflexivity. Qed.
Definition projected_todo_002_packed_170 := projected_todo_002_chunk_170++projected_todo_002_packed_171.
Lemma projected_todo_002_equal_170 : projected_todo_002_rest_170=projected_todo_002_packed_170.
Proof. rewrite projected_todo_002_split_170 projected_todo_002_equal_171. reflexivity. Qed.
Definition projected_todo_002_packed_169 := projected_todo_002_chunk_169++projected_todo_002_packed_170.
Lemma projected_todo_002_equal_169 : projected_todo_002_rest_169=projected_todo_002_packed_169.
Proof. rewrite projected_todo_002_split_169 projected_todo_002_equal_170. reflexivity. Qed.
Definition projected_todo_002_packed_168 := projected_todo_002_chunk_168++projected_todo_002_packed_169.
Lemma projected_todo_002_equal_168 : projected_todo_002_rest_168=projected_todo_002_packed_168.
Proof. rewrite projected_todo_002_split_168 projected_todo_002_equal_169. reflexivity. Qed.
Definition projected_todo_002_packed_167 := projected_todo_002_chunk_167++projected_todo_002_packed_168.
Lemma projected_todo_002_equal_167 : projected_todo_002_rest_167=projected_todo_002_packed_167.
Proof. rewrite projected_todo_002_split_167 projected_todo_002_equal_168. reflexivity. Qed.
Definition projected_todo_002_packed_166 := projected_todo_002_chunk_166++projected_todo_002_packed_167.
Lemma projected_todo_002_equal_166 : projected_todo_002_rest_166=projected_todo_002_packed_166.
Proof. rewrite projected_todo_002_split_166 projected_todo_002_equal_167. reflexivity. Qed.
Definition projected_todo_002_packed_165 := projected_todo_002_chunk_165++projected_todo_002_packed_166.
Lemma projected_todo_002_equal_165 : projected_todo_002_rest_165=projected_todo_002_packed_165.
Proof. rewrite projected_todo_002_split_165 projected_todo_002_equal_166. reflexivity. Qed.
Definition projected_todo_002_packed_164 := projected_todo_002_chunk_164++projected_todo_002_packed_165.
Lemma projected_todo_002_equal_164 : projected_todo_002_rest_164=projected_todo_002_packed_164.
Proof. rewrite projected_todo_002_split_164 projected_todo_002_equal_165. reflexivity. Qed.
Definition projected_todo_002_packed_163 := projected_todo_002_chunk_163++projected_todo_002_packed_164.
Lemma projected_todo_002_equal_163 : projected_todo_002_rest_163=projected_todo_002_packed_163.
Proof. rewrite projected_todo_002_split_163 projected_todo_002_equal_164. reflexivity. Qed.
Definition projected_todo_002_packed_162 := projected_todo_002_chunk_162++projected_todo_002_packed_163.
Lemma projected_todo_002_equal_162 : projected_todo_002_rest_162=projected_todo_002_packed_162.
Proof. rewrite projected_todo_002_split_162 projected_todo_002_equal_163. reflexivity. Qed.
Definition projected_todo_002_packed_161 := projected_todo_002_chunk_161++projected_todo_002_packed_162.
Lemma projected_todo_002_equal_161 : projected_todo_002_rest_161=projected_todo_002_packed_161.
Proof. rewrite projected_todo_002_split_161 projected_todo_002_equal_162. reflexivity. Qed.
Definition projected_todo_002_packed_160 := projected_todo_002_chunk_160++projected_todo_002_packed_161.
Lemma projected_todo_002_equal_160 : projected_todo_002_rest_160=projected_todo_002_packed_160.
Proof. rewrite projected_todo_002_split_160 projected_todo_002_equal_161. reflexivity. Qed.
Definition projected_todo_002_packed_159 := projected_todo_002_chunk_159++projected_todo_002_packed_160.
Lemma projected_todo_002_equal_159 : projected_todo_002_rest_159=projected_todo_002_packed_159.
Proof. rewrite projected_todo_002_split_159 projected_todo_002_equal_160. reflexivity. Qed.
Definition projected_todo_002_packed_158 := projected_todo_002_chunk_158++projected_todo_002_packed_159.
Lemma projected_todo_002_equal_158 : projected_todo_002_rest_158=projected_todo_002_packed_158.
Proof. rewrite projected_todo_002_split_158 projected_todo_002_equal_159. reflexivity. Qed.
Definition projected_todo_002_packed_157 := projected_todo_002_chunk_157++projected_todo_002_packed_158.
Lemma projected_todo_002_equal_157 : projected_todo_002_rest_157=projected_todo_002_packed_157.
Proof. rewrite projected_todo_002_split_157 projected_todo_002_equal_158. reflexivity. Qed.
Definition projected_todo_002_packed_156 := projected_todo_002_chunk_156++projected_todo_002_packed_157.
Lemma projected_todo_002_equal_156 : projected_todo_002_rest_156=projected_todo_002_packed_156.
Proof. rewrite projected_todo_002_split_156 projected_todo_002_equal_157. reflexivity. Qed.
Definition projected_todo_002_packed_155 := projected_todo_002_chunk_155++projected_todo_002_packed_156.
Lemma projected_todo_002_equal_155 : projected_todo_002_rest_155=projected_todo_002_packed_155.
Proof. rewrite projected_todo_002_split_155 projected_todo_002_equal_156. reflexivity. Qed.
Definition projected_todo_002_packed_154 := projected_todo_002_chunk_154++projected_todo_002_packed_155.
Lemma projected_todo_002_equal_154 : projected_todo_002_rest_154=projected_todo_002_packed_154.
Proof. rewrite projected_todo_002_split_154 projected_todo_002_equal_155. reflexivity. Qed.
Definition projected_todo_002_packed_153 := projected_todo_002_chunk_153++projected_todo_002_packed_154.
Lemma projected_todo_002_equal_153 : projected_todo_002_rest_153=projected_todo_002_packed_153.
Proof. rewrite projected_todo_002_split_153 projected_todo_002_equal_154. reflexivity. Qed.
Definition projected_todo_002_packed_152 := projected_todo_002_chunk_152++projected_todo_002_packed_153.
Lemma projected_todo_002_equal_152 : projected_todo_002_rest_152=projected_todo_002_packed_152.
Proof. rewrite projected_todo_002_split_152 projected_todo_002_equal_153. reflexivity. Qed.
Definition projected_todo_002_packed_151 := projected_todo_002_chunk_151++projected_todo_002_packed_152.
Lemma projected_todo_002_equal_151 : projected_todo_002_rest_151=projected_todo_002_packed_151.
Proof. rewrite projected_todo_002_split_151 projected_todo_002_equal_152. reflexivity. Qed.
Definition projected_todo_002_packed_150 := projected_todo_002_chunk_150++projected_todo_002_packed_151.
Lemma projected_todo_002_equal_150 : projected_todo_002_rest_150=projected_todo_002_packed_150.
Proof. rewrite projected_todo_002_split_150 projected_todo_002_equal_151. reflexivity. Qed.
Definition projected_todo_002_packed_149 := projected_todo_002_chunk_149++projected_todo_002_packed_150.
Lemma projected_todo_002_equal_149 : projected_todo_002_rest_149=projected_todo_002_packed_149.
Proof. rewrite projected_todo_002_split_149 projected_todo_002_equal_150. reflexivity. Qed.
Definition projected_todo_002_packed_148 := projected_todo_002_chunk_148++projected_todo_002_packed_149.
Lemma projected_todo_002_equal_148 : projected_todo_002_rest_148=projected_todo_002_packed_148.
Proof. rewrite projected_todo_002_split_148 projected_todo_002_equal_149. reflexivity. Qed.
Definition projected_todo_002_packed_147 := projected_todo_002_chunk_147++projected_todo_002_packed_148.
Lemma projected_todo_002_equal_147 : projected_todo_002_rest_147=projected_todo_002_packed_147.
Proof. rewrite projected_todo_002_split_147 projected_todo_002_equal_148. reflexivity. Qed.
Definition projected_todo_002_packed_146 := projected_todo_002_chunk_146++projected_todo_002_packed_147.
Lemma projected_todo_002_equal_146 : projected_todo_002_rest_146=projected_todo_002_packed_146.
Proof. rewrite projected_todo_002_split_146 projected_todo_002_equal_147. reflexivity. Qed.
Definition projected_todo_002_packed_145 := projected_todo_002_chunk_145++projected_todo_002_packed_146.
Lemma projected_todo_002_equal_145 : projected_todo_002_rest_145=projected_todo_002_packed_145.
Proof. rewrite projected_todo_002_split_145 projected_todo_002_equal_146. reflexivity. Qed.
Definition projected_todo_002_packed_144 := projected_todo_002_chunk_144++projected_todo_002_packed_145.
Lemma projected_todo_002_equal_144 : projected_todo_002_rest_144=projected_todo_002_packed_144.
Proof. rewrite projected_todo_002_split_144 projected_todo_002_equal_145. reflexivity. Qed.
Definition projected_todo_002_packed_143 := projected_todo_002_chunk_143++projected_todo_002_packed_144.
Lemma projected_todo_002_equal_143 : projected_todo_002_rest_143=projected_todo_002_packed_143.
Proof. rewrite projected_todo_002_split_143 projected_todo_002_equal_144. reflexivity. Qed.
Definition projected_todo_002_packed_142 := projected_todo_002_chunk_142++projected_todo_002_packed_143.
Lemma projected_todo_002_equal_142 : projected_todo_002_rest_142=projected_todo_002_packed_142.
Proof. rewrite projected_todo_002_split_142 projected_todo_002_equal_143. reflexivity. Qed.
Definition projected_todo_002_packed_141 := projected_todo_002_chunk_141++projected_todo_002_packed_142.
Lemma projected_todo_002_equal_141 : projected_todo_002_rest_141=projected_todo_002_packed_141.
Proof. rewrite projected_todo_002_split_141 projected_todo_002_equal_142. reflexivity. Qed.
Definition projected_todo_002_packed_140 := projected_todo_002_chunk_140++projected_todo_002_packed_141.
Lemma projected_todo_002_equal_140 : projected_todo_002_rest_140=projected_todo_002_packed_140.
Proof. rewrite projected_todo_002_split_140 projected_todo_002_equal_141. reflexivity. Qed.
Definition projected_todo_002_packed_139 := projected_todo_002_chunk_139++projected_todo_002_packed_140.
Lemma projected_todo_002_equal_139 : projected_todo_002_rest_139=projected_todo_002_packed_139.
Proof. rewrite projected_todo_002_split_139 projected_todo_002_equal_140. reflexivity. Qed.
Definition projected_todo_002_packed_138 := projected_todo_002_chunk_138++projected_todo_002_packed_139.
Lemma projected_todo_002_equal_138 : projected_todo_002_rest_138=projected_todo_002_packed_138.
Proof. rewrite projected_todo_002_split_138 projected_todo_002_equal_139. reflexivity. Qed.
Definition projected_todo_002_packed_137 := projected_todo_002_chunk_137++projected_todo_002_packed_138.
Lemma projected_todo_002_equal_137 : projected_todo_002_rest_137=projected_todo_002_packed_137.
Proof. rewrite projected_todo_002_split_137 projected_todo_002_equal_138. reflexivity. Qed.
Definition projected_todo_002_packed_136 := projected_todo_002_chunk_136++projected_todo_002_packed_137.
Lemma projected_todo_002_equal_136 : projected_todo_002_rest_136=projected_todo_002_packed_136.
Proof. rewrite projected_todo_002_split_136 projected_todo_002_equal_137. reflexivity. Qed.
Definition projected_todo_002_packed_135 := projected_todo_002_chunk_135++projected_todo_002_packed_136.
Lemma projected_todo_002_equal_135 : projected_todo_002_rest_135=projected_todo_002_packed_135.
Proof. rewrite projected_todo_002_split_135 projected_todo_002_equal_136. reflexivity. Qed.
Definition projected_todo_002_packed_134 := projected_todo_002_chunk_134++projected_todo_002_packed_135.
Lemma projected_todo_002_equal_134 : projected_todo_002_rest_134=projected_todo_002_packed_134.
Proof. rewrite projected_todo_002_split_134 projected_todo_002_equal_135. reflexivity. Qed.
Definition projected_todo_002_packed_133 := projected_todo_002_chunk_133++projected_todo_002_packed_134.
Lemma projected_todo_002_equal_133 : projected_todo_002_rest_133=projected_todo_002_packed_133.
Proof. rewrite projected_todo_002_split_133 projected_todo_002_equal_134. reflexivity. Qed.
Definition projected_todo_002_packed_132 := projected_todo_002_chunk_132++projected_todo_002_packed_133.
Lemma projected_todo_002_equal_132 : projected_todo_002_rest_132=projected_todo_002_packed_132.
Proof. rewrite projected_todo_002_split_132 projected_todo_002_equal_133. reflexivity. Qed.
Definition projected_todo_002_packed_131 := projected_todo_002_chunk_131++projected_todo_002_packed_132.
Lemma projected_todo_002_equal_131 : projected_todo_002_rest_131=projected_todo_002_packed_131.
Proof. rewrite projected_todo_002_split_131 projected_todo_002_equal_132. reflexivity. Qed.
Definition projected_todo_002_packed_130 := projected_todo_002_chunk_130++projected_todo_002_packed_131.
Lemma projected_todo_002_equal_130 : projected_todo_002_rest_130=projected_todo_002_packed_130.
Proof. rewrite projected_todo_002_split_130 projected_todo_002_equal_131. reflexivity. Qed.
Definition projected_todo_002_packed_129 := projected_todo_002_chunk_129++projected_todo_002_packed_130.
Lemma projected_todo_002_equal_129 : projected_todo_002_rest_129=projected_todo_002_packed_129.
Proof. rewrite projected_todo_002_split_129 projected_todo_002_equal_130. reflexivity. Qed.
Definition projected_todo_002_packed_128 := projected_todo_002_chunk_128++projected_todo_002_packed_129.
Lemma projected_todo_002_equal_128 : projected_todo_002_rest_128=projected_todo_002_packed_128.
Proof. rewrite projected_todo_002_split_128 projected_todo_002_equal_129. reflexivity. Qed.
Definition projected_todo_002_packed_127 := projected_todo_002_chunk_127++projected_todo_002_packed_128.
Lemma projected_todo_002_equal_127 : projected_todo_002_rest_127=projected_todo_002_packed_127.
Proof. rewrite projected_todo_002_split_127 projected_todo_002_equal_128. reflexivity. Qed.
Definition projected_todo_002_packed_126 := projected_todo_002_chunk_126++projected_todo_002_packed_127.
Lemma projected_todo_002_equal_126 : projected_todo_002_rest_126=projected_todo_002_packed_126.
Proof. rewrite projected_todo_002_split_126 projected_todo_002_equal_127. reflexivity. Qed.
Definition projected_todo_002_packed_125 := projected_todo_002_chunk_125++projected_todo_002_packed_126.
Lemma projected_todo_002_equal_125 : projected_todo_002_rest_125=projected_todo_002_packed_125.
Proof. rewrite projected_todo_002_split_125 projected_todo_002_equal_126. reflexivity. Qed.
Definition projected_todo_002_packed_124 := projected_todo_002_chunk_124++projected_todo_002_packed_125.
Lemma projected_todo_002_equal_124 : projected_todo_002_rest_124=projected_todo_002_packed_124.
Proof. rewrite projected_todo_002_split_124 projected_todo_002_equal_125. reflexivity. Qed.
Definition projected_todo_002_packed_123 := projected_todo_002_chunk_123++projected_todo_002_packed_124.
Lemma projected_todo_002_equal_123 : projected_todo_002_rest_123=projected_todo_002_packed_123.
Proof. rewrite projected_todo_002_split_123 projected_todo_002_equal_124. reflexivity. Qed.
Definition projected_todo_002_packed_122 := projected_todo_002_chunk_122++projected_todo_002_packed_123.
Lemma projected_todo_002_equal_122 : projected_todo_002_rest_122=projected_todo_002_packed_122.
Proof. rewrite projected_todo_002_split_122 projected_todo_002_equal_123. reflexivity. Qed.
Definition projected_todo_002_packed_121 := projected_todo_002_chunk_121++projected_todo_002_packed_122.
Lemma projected_todo_002_equal_121 : projected_todo_002_rest_121=projected_todo_002_packed_121.
Proof. rewrite projected_todo_002_split_121 projected_todo_002_equal_122. reflexivity. Qed.
Definition projected_todo_002_packed_120 := projected_todo_002_chunk_120++projected_todo_002_packed_121.
Lemma projected_todo_002_equal_120 : projected_todo_002_rest_120=projected_todo_002_packed_120.
Proof. rewrite projected_todo_002_split_120 projected_todo_002_equal_121. reflexivity. Qed.
Definition projected_todo_002_packed_119 := projected_todo_002_chunk_119++projected_todo_002_packed_120.
Lemma projected_todo_002_equal_119 : projected_todo_002_rest_119=projected_todo_002_packed_119.
Proof. rewrite projected_todo_002_split_119 projected_todo_002_equal_120. reflexivity. Qed.
Definition projected_todo_002_packed_118 := projected_todo_002_chunk_118++projected_todo_002_packed_119.
Lemma projected_todo_002_equal_118 : projected_todo_002_rest_118=projected_todo_002_packed_118.
Proof. rewrite projected_todo_002_split_118 projected_todo_002_equal_119. reflexivity. Qed.
Definition projected_todo_002_packed_117 := projected_todo_002_chunk_117++projected_todo_002_packed_118.
Lemma projected_todo_002_equal_117 : projected_todo_002_rest_117=projected_todo_002_packed_117.
Proof. rewrite projected_todo_002_split_117 projected_todo_002_equal_118. reflexivity. Qed.
Definition projected_todo_002_packed_116 := projected_todo_002_chunk_116++projected_todo_002_packed_117.
Lemma projected_todo_002_equal_116 : projected_todo_002_rest_116=projected_todo_002_packed_116.
Proof. rewrite projected_todo_002_split_116 projected_todo_002_equal_117. reflexivity. Qed.
Definition projected_todo_002_packed_115 := projected_todo_002_chunk_115++projected_todo_002_packed_116.
Lemma projected_todo_002_equal_115 : projected_todo_002_rest_115=projected_todo_002_packed_115.
Proof. rewrite projected_todo_002_split_115 projected_todo_002_equal_116. reflexivity. Qed.
Definition projected_todo_002_packed_114 := projected_todo_002_chunk_114++projected_todo_002_packed_115.
Lemma projected_todo_002_equal_114 : projected_todo_002_rest_114=projected_todo_002_packed_114.
Proof. rewrite projected_todo_002_split_114 projected_todo_002_equal_115. reflexivity. Qed.
Definition projected_todo_002_packed_113 := projected_todo_002_chunk_113++projected_todo_002_packed_114.
Lemma projected_todo_002_equal_113 : projected_todo_002_rest_113=projected_todo_002_packed_113.
Proof. rewrite projected_todo_002_split_113 projected_todo_002_equal_114. reflexivity. Qed.
Definition projected_todo_002_packed_112 := projected_todo_002_chunk_112++projected_todo_002_packed_113.
Lemma projected_todo_002_equal_112 : projected_todo_002_rest_112=projected_todo_002_packed_112.
Proof. rewrite projected_todo_002_split_112 projected_todo_002_equal_113. reflexivity. Qed.
Definition projected_todo_002_packed_111 := projected_todo_002_chunk_111++projected_todo_002_packed_112.
Lemma projected_todo_002_equal_111 : projected_todo_002_rest_111=projected_todo_002_packed_111.
Proof. rewrite projected_todo_002_split_111 projected_todo_002_equal_112. reflexivity. Qed.
Definition projected_todo_002_packed_110 := projected_todo_002_chunk_110++projected_todo_002_packed_111.
Lemma projected_todo_002_equal_110 : projected_todo_002_rest_110=projected_todo_002_packed_110.
Proof. rewrite projected_todo_002_split_110 projected_todo_002_equal_111. reflexivity. Qed.
Definition projected_todo_002_packed_109 := projected_todo_002_chunk_109++projected_todo_002_packed_110.
Lemma projected_todo_002_equal_109 : projected_todo_002_rest_109=projected_todo_002_packed_109.
Proof. rewrite projected_todo_002_split_109 projected_todo_002_equal_110. reflexivity. Qed.
Definition projected_todo_002_packed_108 := projected_todo_002_chunk_108++projected_todo_002_packed_109.
Lemma projected_todo_002_equal_108 : projected_todo_002_rest_108=projected_todo_002_packed_108.
Proof. rewrite projected_todo_002_split_108 projected_todo_002_equal_109. reflexivity. Qed.
Definition projected_todo_002_packed_107 := projected_todo_002_chunk_107++projected_todo_002_packed_108.
Lemma projected_todo_002_equal_107 : projected_todo_002_rest_107=projected_todo_002_packed_107.
Proof. rewrite projected_todo_002_split_107 projected_todo_002_equal_108. reflexivity. Qed.
Definition projected_todo_002_packed_106 := projected_todo_002_chunk_106++projected_todo_002_packed_107.
Lemma projected_todo_002_equal_106 : projected_todo_002_rest_106=projected_todo_002_packed_106.
Proof. rewrite projected_todo_002_split_106 projected_todo_002_equal_107. reflexivity. Qed.
Definition projected_todo_002_packed_105 := projected_todo_002_chunk_105++projected_todo_002_packed_106.
Lemma projected_todo_002_equal_105 : projected_todo_002_rest_105=projected_todo_002_packed_105.
Proof. rewrite projected_todo_002_split_105 projected_todo_002_equal_106. reflexivity. Qed.
Definition projected_todo_002_packed_104 := projected_todo_002_chunk_104++projected_todo_002_packed_105.
Lemma projected_todo_002_equal_104 : projected_todo_002_rest_104=projected_todo_002_packed_104.
Proof. rewrite projected_todo_002_split_104 projected_todo_002_equal_105. reflexivity. Qed.
Definition projected_todo_002_packed_103 := projected_todo_002_chunk_103++projected_todo_002_packed_104.
Lemma projected_todo_002_equal_103 : projected_todo_002_rest_103=projected_todo_002_packed_103.
Proof. rewrite projected_todo_002_split_103 projected_todo_002_equal_104. reflexivity. Qed.
Definition projected_todo_002_packed_102 := projected_todo_002_chunk_102++projected_todo_002_packed_103.
Lemma projected_todo_002_equal_102 : projected_todo_002_rest_102=projected_todo_002_packed_102.
Proof. rewrite projected_todo_002_split_102 projected_todo_002_equal_103. reflexivity. Qed.
Definition projected_todo_002_packed_101 := projected_todo_002_chunk_101++projected_todo_002_packed_102.
Lemma projected_todo_002_equal_101 : projected_todo_002_rest_101=projected_todo_002_packed_101.
Proof. rewrite projected_todo_002_split_101 projected_todo_002_equal_102. reflexivity. Qed.
Definition projected_todo_002_packed_100 := projected_todo_002_chunk_100++projected_todo_002_packed_101.
Lemma projected_todo_002_equal_100 : projected_todo_002_rest_100=projected_todo_002_packed_100.
Proof. rewrite projected_todo_002_split_100 projected_todo_002_equal_101. reflexivity. Qed.
Definition projected_todo_002_packed_99 := projected_todo_002_chunk_99++projected_todo_002_packed_100.
Lemma projected_todo_002_equal_99 : projected_todo_002_rest_99=projected_todo_002_packed_99.
Proof. rewrite projected_todo_002_split_99 projected_todo_002_equal_100. reflexivity. Qed.
Definition projected_todo_002_packed_98 := projected_todo_002_chunk_98++projected_todo_002_packed_99.
Lemma projected_todo_002_equal_98 : projected_todo_002_rest_98=projected_todo_002_packed_98.
Proof. rewrite projected_todo_002_split_98 projected_todo_002_equal_99. reflexivity. Qed.
Definition projected_todo_002_packed_97 := projected_todo_002_chunk_97++projected_todo_002_packed_98.
Lemma projected_todo_002_equal_97 : projected_todo_002_rest_97=projected_todo_002_packed_97.
Proof. rewrite projected_todo_002_split_97 projected_todo_002_equal_98. reflexivity. Qed.
Definition projected_todo_002_packed_96 := projected_todo_002_chunk_96++projected_todo_002_packed_97.
Lemma projected_todo_002_equal_96 : projected_todo_002_rest_96=projected_todo_002_packed_96.
Proof. rewrite projected_todo_002_split_96 projected_todo_002_equal_97. reflexivity. Qed.
Definition projected_todo_002_packed_95 := projected_todo_002_chunk_95++projected_todo_002_packed_96.
Lemma projected_todo_002_equal_95 : projected_todo_002_rest_95=projected_todo_002_packed_95.
Proof. rewrite projected_todo_002_split_95 projected_todo_002_equal_96. reflexivity. Qed.
Definition projected_todo_002_packed_94 := projected_todo_002_chunk_94++projected_todo_002_packed_95.
Lemma projected_todo_002_equal_94 : projected_todo_002_rest_94=projected_todo_002_packed_94.
Proof. rewrite projected_todo_002_split_94 projected_todo_002_equal_95. reflexivity. Qed.
Definition projected_todo_002_packed_93 := projected_todo_002_chunk_93++projected_todo_002_packed_94.
Lemma projected_todo_002_equal_93 : projected_todo_002_rest_93=projected_todo_002_packed_93.
Proof. rewrite projected_todo_002_split_93 projected_todo_002_equal_94. reflexivity. Qed.
Definition projected_todo_002_packed_92 := projected_todo_002_chunk_92++projected_todo_002_packed_93.
Lemma projected_todo_002_equal_92 : projected_todo_002_rest_92=projected_todo_002_packed_92.
Proof. rewrite projected_todo_002_split_92 projected_todo_002_equal_93. reflexivity. Qed.
Definition projected_todo_002_packed_91 := projected_todo_002_chunk_91++projected_todo_002_packed_92.
Lemma projected_todo_002_equal_91 : projected_todo_002_rest_91=projected_todo_002_packed_91.
Proof. rewrite projected_todo_002_split_91 projected_todo_002_equal_92. reflexivity. Qed.
Definition projected_todo_002_packed_90 := projected_todo_002_chunk_90++projected_todo_002_packed_91.
Lemma projected_todo_002_equal_90 : projected_todo_002_rest_90=projected_todo_002_packed_90.
Proof. rewrite projected_todo_002_split_90 projected_todo_002_equal_91. reflexivity. Qed.
Definition projected_todo_002_packed_89 := projected_todo_002_chunk_89++projected_todo_002_packed_90.
Lemma projected_todo_002_equal_89 : projected_todo_002_rest_89=projected_todo_002_packed_89.
Proof. rewrite projected_todo_002_split_89 projected_todo_002_equal_90. reflexivity. Qed.
Definition projected_todo_002_packed_88 := projected_todo_002_chunk_88++projected_todo_002_packed_89.
Lemma projected_todo_002_equal_88 : projected_todo_002_rest_88=projected_todo_002_packed_88.
Proof. rewrite projected_todo_002_split_88 projected_todo_002_equal_89. reflexivity. Qed.
Definition projected_todo_002_packed_87 := projected_todo_002_chunk_87++projected_todo_002_packed_88.
Lemma projected_todo_002_equal_87 : projected_todo_002_rest_87=projected_todo_002_packed_87.
Proof. rewrite projected_todo_002_split_87 projected_todo_002_equal_88. reflexivity. Qed.
Definition projected_todo_002_packed_86 := projected_todo_002_chunk_86++projected_todo_002_packed_87.
Lemma projected_todo_002_equal_86 : projected_todo_002_rest_86=projected_todo_002_packed_86.
Proof. rewrite projected_todo_002_split_86 projected_todo_002_equal_87. reflexivity. Qed.
Definition projected_todo_002_packed_85 := projected_todo_002_chunk_85++projected_todo_002_packed_86.
Lemma projected_todo_002_equal_85 : projected_todo_002_rest_85=projected_todo_002_packed_85.
Proof. rewrite projected_todo_002_split_85 projected_todo_002_equal_86. reflexivity. Qed.
Definition projected_todo_002_packed_84 := projected_todo_002_chunk_84++projected_todo_002_packed_85.
Lemma projected_todo_002_equal_84 : projected_todo_002_rest_84=projected_todo_002_packed_84.
Proof. rewrite projected_todo_002_split_84 projected_todo_002_equal_85. reflexivity. Qed.
Definition projected_todo_002_packed_83 := projected_todo_002_chunk_83++projected_todo_002_packed_84.
Lemma projected_todo_002_equal_83 : projected_todo_002_rest_83=projected_todo_002_packed_83.
Proof. rewrite projected_todo_002_split_83 projected_todo_002_equal_84. reflexivity. Qed.
Definition projected_todo_002_packed_82 := projected_todo_002_chunk_82++projected_todo_002_packed_83.
Lemma projected_todo_002_equal_82 : projected_todo_002_rest_82=projected_todo_002_packed_82.
Proof. rewrite projected_todo_002_split_82 projected_todo_002_equal_83. reflexivity. Qed.
Definition projected_todo_002_packed_81 := projected_todo_002_chunk_81++projected_todo_002_packed_82.
Lemma projected_todo_002_equal_81 : projected_todo_002_rest_81=projected_todo_002_packed_81.
Proof. rewrite projected_todo_002_split_81 projected_todo_002_equal_82. reflexivity. Qed.
Definition projected_todo_002_packed_80 := projected_todo_002_chunk_80++projected_todo_002_packed_81.
Lemma projected_todo_002_equal_80 : projected_todo_002_rest_80=projected_todo_002_packed_80.
Proof. rewrite projected_todo_002_split_80 projected_todo_002_equal_81. reflexivity. Qed.
Definition projected_todo_002_packed_79 := projected_todo_002_chunk_79++projected_todo_002_packed_80.
Lemma projected_todo_002_equal_79 : projected_todo_002_rest_79=projected_todo_002_packed_79.
Proof. rewrite projected_todo_002_split_79 projected_todo_002_equal_80. reflexivity. Qed.
Definition projected_todo_002_packed_78 := projected_todo_002_chunk_78++projected_todo_002_packed_79.
Lemma projected_todo_002_equal_78 : projected_todo_002_rest_78=projected_todo_002_packed_78.
Proof. rewrite projected_todo_002_split_78 projected_todo_002_equal_79. reflexivity. Qed.
Definition projected_todo_002_packed_77 := projected_todo_002_chunk_77++projected_todo_002_packed_78.
Lemma projected_todo_002_equal_77 : projected_todo_002_rest_77=projected_todo_002_packed_77.
Proof. rewrite projected_todo_002_split_77 projected_todo_002_equal_78. reflexivity. Qed.
Definition projected_todo_002_packed_76 := projected_todo_002_chunk_76++projected_todo_002_packed_77.
Lemma projected_todo_002_equal_76 : projected_todo_002_rest_76=projected_todo_002_packed_76.
Proof. rewrite projected_todo_002_split_76 projected_todo_002_equal_77. reflexivity. Qed.
Definition projected_todo_002_packed_75 := projected_todo_002_chunk_75++projected_todo_002_packed_76.
Lemma projected_todo_002_equal_75 : projected_todo_002_rest_75=projected_todo_002_packed_75.
Proof. rewrite projected_todo_002_split_75 projected_todo_002_equal_76. reflexivity. Qed.
Definition projected_todo_002_packed_74 := projected_todo_002_chunk_74++projected_todo_002_packed_75.
Lemma projected_todo_002_equal_74 : projected_todo_002_rest_74=projected_todo_002_packed_74.
Proof. rewrite projected_todo_002_split_74 projected_todo_002_equal_75. reflexivity. Qed.
Definition projected_todo_002_packed_73 := projected_todo_002_chunk_73++projected_todo_002_packed_74.
Lemma projected_todo_002_equal_73 : projected_todo_002_rest_73=projected_todo_002_packed_73.
Proof. rewrite projected_todo_002_split_73 projected_todo_002_equal_74. reflexivity. Qed.
Definition projected_todo_002_packed_72 := projected_todo_002_chunk_72++projected_todo_002_packed_73.
Lemma projected_todo_002_equal_72 : projected_todo_002_rest_72=projected_todo_002_packed_72.
Proof. rewrite projected_todo_002_split_72 projected_todo_002_equal_73. reflexivity. Qed.
Definition projected_todo_002_packed_71 := projected_todo_002_chunk_71++projected_todo_002_packed_72.
Lemma projected_todo_002_equal_71 : projected_todo_002_rest_71=projected_todo_002_packed_71.
Proof. rewrite projected_todo_002_split_71 projected_todo_002_equal_72. reflexivity. Qed.
Definition projected_todo_002_packed_70 := projected_todo_002_chunk_70++projected_todo_002_packed_71.
Lemma projected_todo_002_equal_70 : projected_todo_002_rest_70=projected_todo_002_packed_70.
Proof. rewrite projected_todo_002_split_70 projected_todo_002_equal_71. reflexivity. Qed.
Definition projected_todo_002_packed_69 := projected_todo_002_chunk_69++projected_todo_002_packed_70.
Lemma projected_todo_002_equal_69 : projected_todo_002_rest_69=projected_todo_002_packed_69.
Proof. rewrite projected_todo_002_split_69 projected_todo_002_equal_70. reflexivity. Qed.
Definition projected_todo_002_packed_68 := projected_todo_002_chunk_68++projected_todo_002_packed_69.
Lemma projected_todo_002_equal_68 : projected_todo_002_rest_68=projected_todo_002_packed_68.
Proof. rewrite projected_todo_002_split_68 projected_todo_002_equal_69. reflexivity. Qed.
Definition projected_todo_002_packed_67 := projected_todo_002_chunk_67++projected_todo_002_packed_68.
Lemma projected_todo_002_equal_67 : projected_todo_002_rest_67=projected_todo_002_packed_67.
Proof. rewrite projected_todo_002_split_67 projected_todo_002_equal_68. reflexivity. Qed.
Definition projected_todo_002_packed_66 := projected_todo_002_chunk_66++projected_todo_002_packed_67.
Lemma projected_todo_002_equal_66 : projected_todo_002_rest_66=projected_todo_002_packed_66.
Proof. rewrite projected_todo_002_split_66 projected_todo_002_equal_67. reflexivity. Qed.
Definition projected_todo_002_packed_65 := projected_todo_002_chunk_65++projected_todo_002_packed_66.
Lemma projected_todo_002_equal_65 : projected_todo_002_rest_65=projected_todo_002_packed_65.
Proof. rewrite projected_todo_002_split_65 projected_todo_002_equal_66. reflexivity. Qed.
Definition projected_todo_002_packed_64 := projected_todo_002_chunk_64++projected_todo_002_packed_65.
Lemma projected_todo_002_equal_64 : projected_todo_002_rest_64=projected_todo_002_packed_64.
Proof. rewrite projected_todo_002_split_64 projected_todo_002_equal_65. reflexivity. Qed.
Definition projected_todo_002_packed_63 := projected_todo_002_chunk_63++projected_todo_002_packed_64.
Lemma projected_todo_002_equal_63 : projected_todo_002_rest_63=projected_todo_002_packed_63.
Proof. rewrite projected_todo_002_split_63 projected_todo_002_equal_64. reflexivity. Qed.
Definition projected_todo_002_packed_62 := projected_todo_002_chunk_62++projected_todo_002_packed_63.
Lemma projected_todo_002_equal_62 : projected_todo_002_rest_62=projected_todo_002_packed_62.
Proof. rewrite projected_todo_002_split_62 projected_todo_002_equal_63. reflexivity. Qed.
Definition projected_todo_002_packed_61 := projected_todo_002_chunk_61++projected_todo_002_packed_62.
Lemma projected_todo_002_equal_61 : projected_todo_002_rest_61=projected_todo_002_packed_61.
Proof. rewrite projected_todo_002_split_61 projected_todo_002_equal_62. reflexivity. Qed.
Definition projected_todo_002_packed_60 := projected_todo_002_chunk_60++projected_todo_002_packed_61.
Lemma projected_todo_002_equal_60 : projected_todo_002_rest_60=projected_todo_002_packed_60.
Proof. rewrite projected_todo_002_split_60 projected_todo_002_equal_61. reflexivity. Qed.
Definition projected_todo_002_packed_59 := projected_todo_002_chunk_59++projected_todo_002_packed_60.
Lemma projected_todo_002_equal_59 : projected_todo_002_rest_59=projected_todo_002_packed_59.
Proof. rewrite projected_todo_002_split_59 projected_todo_002_equal_60. reflexivity. Qed.
Definition projected_todo_002_packed_58 := projected_todo_002_chunk_58++projected_todo_002_packed_59.
Lemma projected_todo_002_equal_58 : projected_todo_002_rest_58=projected_todo_002_packed_58.
Proof. rewrite projected_todo_002_split_58 projected_todo_002_equal_59. reflexivity. Qed.
Definition projected_todo_002_packed_57 := projected_todo_002_chunk_57++projected_todo_002_packed_58.
Lemma projected_todo_002_equal_57 : projected_todo_002_rest_57=projected_todo_002_packed_57.
Proof. rewrite projected_todo_002_split_57 projected_todo_002_equal_58. reflexivity. Qed.
Definition projected_todo_002_packed_56 := projected_todo_002_chunk_56++projected_todo_002_packed_57.
Lemma projected_todo_002_equal_56 : projected_todo_002_rest_56=projected_todo_002_packed_56.
Proof. rewrite projected_todo_002_split_56 projected_todo_002_equal_57. reflexivity. Qed.
Definition projected_todo_002_packed_55 := projected_todo_002_chunk_55++projected_todo_002_packed_56.
Lemma projected_todo_002_equal_55 : projected_todo_002_rest_55=projected_todo_002_packed_55.
Proof. rewrite projected_todo_002_split_55 projected_todo_002_equal_56. reflexivity. Qed.
Definition projected_todo_002_packed_54 := projected_todo_002_chunk_54++projected_todo_002_packed_55.
Lemma projected_todo_002_equal_54 : projected_todo_002_rest_54=projected_todo_002_packed_54.
Proof. rewrite projected_todo_002_split_54 projected_todo_002_equal_55. reflexivity. Qed.
Definition projected_todo_002_packed_53 := projected_todo_002_chunk_53++projected_todo_002_packed_54.
Lemma projected_todo_002_equal_53 : projected_todo_002_rest_53=projected_todo_002_packed_53.
Proof. rewrite projected_todo_002_split_53 projected_todo_002_equal_54. reflexivity. Qed.
Definition projected_todo_002_packed_52 := projected_todo_002_chunk_52++projected_todo_002_packed_53.
Lemma projected_todo_002_equal_52 : projected_todo_002_rest_52=projected_todo_002_packed_52.
Proof. rewrite projected_todo_002_split_52 projected_todo_002_equal_53. reflexivity. Qed.
Definition projected_todo_002_packed_51 := projected_todo_002_chunk_51++projected_todo_002_packed_52.
Lemma projected_todo_002_equal_51 : projected_todo_002_rest_51=projected_todo_002_packed_51.
Proof. rewrite projected_todo_002_split_51 projected_todo_002_equal_52. reflexivity. Qed.
Definition projected_todo_002_packed_50 := projected_todo_002_chunk_50++projected_todo_002_packed_51.
Lemma projected_todo_002_equal_50 : projected_todo_002_rest_50=projected_todo_002_packed_50.
Proof. rewrite projected_todo_002_split_50 projected_todo_002_equal_51. reflexivity. Qed.
Definition projected_todo_002_packed_49 := projected_todo_002_chunk_49++projected_todo_002_packed_50.
Lemma projected_todo_002_equal_49 : projected_todo_002_rest_49=projected_todo_002_packed_49.
Proof. rewrite projected_todo_002_split_49 projected_todo_002_equal_50. reflexivity. Qed.
Definition projected_todo_002_packed_48 := projected_todo_002_chunk_48++projected_todo_002_packed_49.
Lemma projected_todo_002_equal_48 : projected_todo_002_rest_48=projected_todo_002_packed_48.
Proof. rewrite projected_todo_002_split_48 projected_todo_002_equal_49. reflexivity. Qed.
Definition projected_todo_002_packed_47 := projected_todo_002_chunk_47++projected_todo_002_packed_48.
Lemma projected_todo_002_equal_47 : projected_todo_002_rest_47=projected_todo_002_packed_47.
Proof. rewrite projected_todo_002_split_47 projected_todo_002_equal_48. reflexivity. Qed.
Definition projected_todo_002_packed_46 := projected_todo_002_chunk_46++projected_todo_002_packed_47.
Lemma projected_todo_002_equal_46 : projected_todo_002_rest_46=projected_todo_002_packed_46.
Proof. rewrite projected_todo_002_split_46 projected_todo_002_equal_47. reflexivity. Qed.
Definition projected_todo_002_packed_45 := projected_todo_002_chunk_45++projected_todo_002_packed_46.
Lemma projected_todo_002_equal_45 : projected_todo_002_rest_45=projected_todo_002_packed_45.
Proof. rewrite projected_todo_002_split_45 projected_todo_002_equal_46. reflexivity. Qed.
Definition projected_todo_002_packed_44 := projected_todo_002_chunk_44++projected_todo_002_packed_45.
Lemma projected_todo_002_equal_44 : projected_todo_002_rest_44=projected_todo_002_packed_44.
Proof. rewrite projected_todo_002_split_44 projected_todo_002_equal_45. reflexivity. Qed.
Definition projected_todo_002_packed_43 := projected_todo_002_chunk_43++projected_todo_002_packed_44.
Lemma projected_todo_002_equal_43 : projected_todo_002_rest_43=projected_todo_002_packed_43.
Proof. rewrite projected_todo_002_split_43 projected_todo_002_equal_44. reflexivity. Qed.
Definition projected_todo_002_packed_42 := projected_todo_002_chunk_42++projected_todo_002_packed_43.
Lemma projected_todo_002_equal_42 : projected_todo_002_rest_42=projected_todo_002_packed_42.
Proof. rewrite projected_todo_002_split_42 projected_todo_002_equal_43. reflexivity. Qed.
Definition projected_todo_002_packed_41 := projected_todo_002_chunk_41++projected_todo_002_packed_42.
Lemma projected_todo_002_equal_41 : projected_todo_002_rest_41=projected_todo_002_packed_41.
Proof. rewrite projected_todo_002_split_41 projected_todo_002_equal_42. reflexivity. Qed.
Definition projected_todo_002_packed_40 := projected_todo_002_chunk_40++projected_todo_002_packed_41.
Lemma projected_todo_002_equal_40 : projected_todo_002_rest_40=projected_todo_002_packed_40.
Proof. rewrite projected_todo_002_split_40 projected_todo_002_equal_41. reflexivity. Qed.
Definition projected_todo_002_packed_39 := projected_todo_002_chunk_39++projected_todo_002_packed_40.
Lemma projected_todo_002_equal_39 : projected_todo_002_rest_39=projected_todo_002_packed_39.
Proof. rewrite projected_todo_002_split_39 projected_todo_002_equal_40. reflexivity. Qed.
Definition projected_todo_002_packed_38 := projected_todo_002_chunk_38++projected_todo_002_packed_39.
Lemma projected_todo_002_equal_38 : projected_todo_002_rest_38=projected_todo_002_packed_38.
Proof. rewrite projected_todo_002_split_38 projected_todo_002_equal_39. reflexivity. Qed.
Definition projected_todo_002_packed_37 := projected_todo_002_chunk_37++projected_todo_002_packed_38.
Lemma projected_todo_002_equal_37 : projected_todo_002_rest_37=projected_todo_002_packed_37.
Proof. rewrite projected_todo_002_split_37 projected_todo_002_equal_38. reflexivity. Qed.
Definition projected_todo_002_packed_36 := projected_todo_002_chunk_36++projected_todo_002_packed_37.
Lemma projected_todo_002_equal_36 : projected_todo_002_rest_36=projected_todo_002_packed_36.
Proof. rewrite projected_todo_002_split_36 projected_todo_002_equal_37. reflexivity. Qed.
Definition projected_todo_002_packed_35 := projected_todo_002_chunk_35++projected_todo_002_packed_36.
Lemma projected_todo_002_equal_35 : projected_todo_002_rest_35=projected_todo_002_packed_35.
Proof. rewrite projected_todo_002_split_35 projected_todo_002_equal_36. reflexivity. Qed.
Definition projected_todo_002_packed_34 := projected_todo_002_chunk_34++projected_todo_002_packed_35.
Lemma projected_todo_002_equal_34 : projected_todo_002_rest_34=projected_todo_002_packed_34.
Proof. rewrite projected_todo_002_split_34 projected_todo_002_equal_35. reflexivity. Qed.
Definition projected_todo_002_packed_33 := projected_todo_002_chunk_33++projected_todo_002_packed_34.
Lemma projected_todo_002_equal_33 : projected_todo_002_rest_33=projected_todo_002_packed_33.
Proof. rewrite projected_todo_002_split_33 projected_todo_002_equal_34. reflexivity. Qed.
Definition projected_todo_002_packed_32 := projected_todo_002_chunk_32++projected_todo_002_packed_33.
Lemma projected_todo_002_equal_32 : projected_todo_002_rest_32=projected_todo_002_packed_32.
Proof. rewrite projected_todo_002_split_32 projected_todo_002_equal_33. reflexivity. Qed.
Definition projected_todo_002_packed_31 := projected_todo_002_chunk_31++projected_todo_002_packed_32.
Lemma projected_todo_002_equal_31 : projected_todo_002_rest_31=projected_todo_002_packed_31.
Proof. rewrite projected_todo_002_split_31 projected_todo_002_equal_32. reflexivity. Qed.
Definition projected_todo_002_packed_30 := projected_todo_002_chunk_30++projected_todo_002_packed_31.
Lemma projected_todo_002_equal_30 : projected_todo_002_rest_30=projected_todo_002_packed_30.
Proof. rewrite projected_todo_002_split_30 projected_todo_002_equal_31. reflexivity. Qed.
Definition projected_todo_002_packed_29 := projected_todo_002_chunk_29++projected_todo_002_packed_30.
Lemma projected_todo_002_equal_29 : projected_todo_002_rest_29=projected_todo_002_packed_29.
Proof. rewrite projected_todo_002_split_29 projected_todo_002_equal_30. reflexivity. Qed.
Definition projected_todo_002_packed_28 := projected_todo_002_chunk_28++projected_todo_002_packed_29.
Lemma projected_todo_002_equal_28 : projected_todo_002_rest_28=projected_todo_002_packed_28.
Proof. rewrite projected_todo_002_split_28 projected_todo_002_equal_29. reflexivity. Qed.
Definition projected_todo_002_packed_27 := projected_todo_002_chunk_27++projected_todo_002_packed_28.
Lemma projected_todo_002_equal_27 : projected_todo_002_rest_27=projected_todo_002_packed_27.
Proof. rewrite projected_todo_002_split_27 projected_todo_002_equal_28. reflexivity. Qed.
Definition projected_todo_002_packed_26 := projected_todo_002_chunk_26++projected_todo_002_packed_27.
Lemma projected_todo_002_equal_26 : projected_todo_002_rest_26=projected_todo_002_packed_26.
Proof. rewrite projected_todo_002_split_26 projected_todo_002_equal_27. reflexivity. Qed.
Definition projected_todo_002_packed_25 := projected_todo_002_chunk_25++projected_todo_002_packed_26.
Lemma projected_todo_002_equal_25 : projected_todo_002_rest_25=projected_todo_002_packed_25.
Proof. rewrite projected_todo_002_split_25 projected_todo_002_equal_26. reflexivity. Qed.
Definition projected_todo_002_packed_24 := projected_todo_002_chunk_24++projected_todo_002_packed_25.
Lemma projected_todo_002_equal_24 : projected_todo_002_rest_24=projected_todo_002_packed_24.
Proof. rewrite projected_todo_002_split_24 projected_todo_002_equal_25. reflexivity. Qed.
Definition projected_todo_002_packed_23 := projected_todo_002_chunk_23++projected_todo_002_packed_24.
Lemma projected_todo_002_equal_23 : projected_todo_002_rest_23=projected_todo_002_packed_23.
Proof. rewrite projected_todo_002_split_23 projected_todo_002_equal_24. reflexivity. Qed.
Definition projected_todo_002_packed_22 := projected_todo_002_chunk_22++projected_todo_002_packed_23.
Lemma projected_todo_002_equal_22 : projected_todo_002_rest_22=projected_todo_002_packed_22.
Proof. rewrite projected_todo_002_split_22 projected_todo_002_equal_23. reflexivity. Qed.
Definition projected_todo_002_packed_21 := projected_todo_002_chunk_21++projected_todo_002_packed_22.
Lemma projected_todo_002_equal_21 : projected_todo_002_rest_21=projected_todo_002_packed_21.
Proof. rewrite projected_todo_002_split_21 projected_todo_002_equal_22. reflexivity. Qed.
Definition projected_todo_002_packed_20 := projected_todo_002_chunk_20++projected_todo_002_packed_21.
Lemma projected_todo_002_equal_20 : projected_todo_002_rest_20=projected_todo_002_packed_20.
Proof. rewrite projected_todo_002_split_20 projected_todo_002_equal_21. reflexivity. Qed.
Definition projected_todo_002_packed_19 := projected_todo_002_chunk_19++projected_todo_002_packed_20.
Lemma projected_todo_002_equal_19 : projected_todo_002_rest_19=projected_todo_002_packed_19.
Proof. rewrite projected_todo_002_split_19 projected_todo_002_equal_20. reflexivity. Qed.
Definition projected_todo_002_packed_18 := projected_todo_002_chunk_18++projected_todo_002_packed_19.
Lemma projected_todo_002_equal_18 : projected_todo_002_rest_18=projected_todo_002_packed_18.
Proof. rewrite projected_todo_002_split_18 projected_todo_002_equal_19. reflexivity. Qed.
Definition projected_todo_002_packed_17 := projected_todo_002_chunk_17++projected_todo_002_packed_18.
Lemma projected_todo_002_equal_17 : projected_todo_002_rest_17=projected_todo_002_packed_17.
Proof. rewrite projected_todo_002_split_17 projected_todo_002_equal_18. reflexivity. Qed.
Definition projected_todo_002_packed_16 := projected_todo_002_chunk_16++projected_todo_002_packed_17.
Lemma projected_todo_002_equal_16 : projected_todo_002_rest_16=projected_todo_002_packed_16.
Proof. rewrite projected_todo_002_split_16 projected_todo_002_equal_17. reflexivity. Qed.
Definition projected_todo_002_packed_15 := projected_todo_002_chunk_15++projected_todo_002_packed_16.
Lemma projected_todo_002_equal_15 : projected_todo_002_rest_15=projected_todo_002_packed_15.
Proof. rewrite projected_todo_002_split_15 projected_todo_002_equal_16. reflexivity. Qed.
Definition projected_todo_002_packed_14 := projected_todo_002_chunk_14++projected_todo_002_packed_15.
Lemma projected_todo_002_equal_14 : projected_todo_002_rest_14=projected_todo_002_packed_14.
Proof. rewrite projected_todo_002_split_14 projected_todo_002_equal_15. reflexivity. Qed.
Definition projected_todo_002_packed_13 := projected_todo_002_chunk_13++projected_todo_002_packed_14.
Lemma projected_todo_002_equal_13 : projected_todo_002_rest_13=projected_todo_002_packed_13.
Proof. rewrite projected_todo_002_split_13 projected_todo_002_equal_14. reflexivity. Qed.
Definition projected_todo_002_packed_12 := projected_todo_002_chunk_12++projected_todo_002_packed_13.
Lemma projected_todo_002_equal_12 : projected_todo_002_rest_12=projected_todo_002_packed_12.
Proof. rewrite projected_todo_002_split_12 projected_todo_002_equal_13. reflexivity. Qed.
Definition projected_todo_002_packed_11 := projected_todo_002_chunk_11++projected_todo_002_packed_12.
Lemma projected_todo_002_equal_11 : projected_todo_002_rest_11=projected_todo_002_packed_11.
Proof. rewrite projected_todo_002_split_11 projected_todo_002_equal_12. reflexivity. Qed.
Definition projected_todo_002_packed_10 := projected_todo_002_chunk_10++projected_todo_002_packed_11.
Lemma projected_todo_002_equal_10 : projected_todo_002_rest_10=projected_todo_002_packed_10.
Proof. rewrite projected_todo_002_split_10 projected_todo_002_equal_11. reflexivity. Qed.
Definition projected_todo_002_packed_9 := projected_todo_002_chunk_9++projected_todo_002_packed_10.
Lemma projected_todo_002_equal_9 : projected_todo_002_rest_9=projected_todo_002_packed_9.
Proof. rewrite projected_todo_002_split_9 projected_todo_002_equal_10. reflexivity. Qed.
Definition projected_todo_002_packed_8 := projected_todo_002_chunk_8++projected_todo_002_packed_9.
Lemma projected_todo_002_equal_8 : projected_todo_002_rest_8=projected_todo_002_packed_8.
Proof. rewrite projected_todo_002_split_8 projected_todo_002_equal_9. reflexivity. Qed.
Definition projected_todo_002_packed_7 := projected_todo_002_chunk_7++projected_todo_002_packed_8.
Lemma projected_todo_002_equal_7 : projected_todo_002_rest_7=projected_todo_002_packed_7.
Proof. rewrite projected_todo_002_split_7 projected_todo_002_equal_8. reflexivity. Qed.
Definition projected_todo_002_packed_6 := projected_todo_002_chunk_6++projected_todo_002_packed_7.
Lemma projected_todo_002_equal_6 : projected_todo_002_rest_6=projected_todo_002_packed_6.
Proof. rewrite projected_todo_002_split_6 projected_todo_002_equal_7. reflexivity. Qed.
Definition projected_todo_002_packed_5 := projected_todo_002_chunk_5++projected_todo_002_packed_6.
Lemma projected_todo_002_equal_5 : projected_todo_002_rest_5=projected_todo_002_packed_5.
Proof. rewrite projected_todo_002_split_5 projected_todo_002_equal_6. reflexivity. Qed.
Definition projected_todo_002_packed_4 := projected_todo_002_chunk_4++projected_todo_002_packed_5.
Lemma projected_todo_002_equal_4 : projected_todo_002_rest_4=projected_todo_002_packed_4.
Proof. rewrite projected_todo_002_split_4 projected_todo_002_equal_5. reflexivity. Qed.
Definition projected_todo_002_packed_3 := projected_todo_002_chunk_3++projected_todo_002_packed_4.
Lemma projected_todo_002_equal_3 : projected_todo_002_rest_3=projected_todo_002_packed_3.
Proof. rewrite projected_todo_002_split_3 projected_todo_002_equal_4. reflexivity. Qed.
Definition projected_todo_002_packed_2 := projected_todo_002_chunk_2++projected_todo_002_packed_3.
Lemma projected_todo_002_equal_2 : projected_todo_002_rest_2=projected_todo_002_packed_2.
Proof. rewrite projected_todo_002_split_2 projected_todo_002_equal_3. reflexivity. Qed.
Definition projected_todo_002_packed_1 := projected_todo_002_chunk_1++projected_todo_002_packed_2.
Lemma projected_todo_002_equal_1 : projected_todo_002_rest_1=projected_todo_002_packed_1.
Proof. rewrite projected_todo_002_split_1 projected_todo_002_equal_2. reflexivity. Qed.
Definition projected_todo_002_packed_0 := projected_todo_002_chunk_0++projected_todo_002_packed_1.
Lemma projected_todo_002_equal_0 : projected_todo_002_rest_0=projected_todo_002_packed_0.
Proof. rewrite projected_todo_002_split_0 projected_todo_002_equal_1. reflexivity. Qed.
Definition checkpoint_todo_002 := projected_todo_002_packed_0.
Theorem checkpoint_todo_002_correct : view_todo nut_segment_view_002=checkpoint_todo_002.
Proof. exact projected_todo_002_equal_0. Qed.
Definition projected_known_002_rest_0 : seq VarOrder.T := view_known nut_segment_view_002.
Definition projected_known_002_rest_1 := drop 128 projected_known_002_rest_0.
Definition projected_known_002_chunk_0 := Eval lazy in take 128 projected_known_002_rest_0.
Lemma projected_known_002_head_0 : take 128 projected_known_002_rest_0=projected_known_002_chunk_0.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_0 : projected_known_002_rest_0=projected_known_002_chunk_0++projected_known_002_rest_1.
Proof. rewrite -projected_known_002_head_0. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_0)). Qed.
Definition projected_known_002_rest_2 := drop 128 projected_known_002_rest_1.
Definition projected_known_002_chunk_1 := Eval lazy in take 128 projected_known_002_rest_1.
Lemma projected_known_002_head_1 : take 128 projected_known_002_rest_1=projected_known_002_chunk_1.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_1 : projected_known_002_rest_1=projected_known_002_chunk_1++projected_known_002_rest_2.
Proof. rewrite -projected_known_002_head_1. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_1)). Qed.
Definition projected_known_002_rest_3 := drop 128 projected_known_002_rest_2.
Definition projected_known_002_chunk_2 := Eval lazy in take 128 projected_known_002_rest_2.
Lemma projected_known_002_head_2 : take 128 projected_known_002_rest_2=projected_known_002_chunk_2.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_2 : projected_known_002_rest_2=projected_known_002_chunk_2++projected_known_002_rest_3.
Proof. rewrite -projected_known_002_head_2. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_2)). Qed.
Definition projected_known_002_rest_4 := drop 128 projected_known_002_rest_3.
Definition projected_known_002_chunk_3 := Eval lazy in take 128 projected_known_002_rest_3.
Lemma projected_known_002_head_3 : take 128 projected_known_002_rest_3=projected_known_002_chunk_3.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_3 : projected_known_002_rest_3=projected_known_002_chunk_3++projected_known_002_rest_4.
Proof. rewrite -projected_known_002_head_3. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_3)). Qed.
Definition projected_known_002_rest_5 := drop 128 projected_known_002_rest_4.
Definition projected_known_002_chunk_4 := Eval lazy in take 128 projected_known_002_rest_4.
Lemma projected_known_002_head_4 : take 128 projected_known_002_rest_4=projected_known_002_chunk_4.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_4 : projected_known_002_rest_4=projected_known_002_chunk_4++projected_known_002_rest_5.
Proof. rewrite -projected_known_002_head_4. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_4)). Qed.
Definition projected_known_002_rest_6 := drop 128 projected_known_002_rest_5.
Definition projected_known_002_chunk_5 := Eval lazy in take 128 projected_known_002_rest_5.
Lemma projected_known_002_head_5 : take 128 projected_known_002_rest_5=projected_known_002_chunk_5.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_5 : projected_known_002_rest_5=projected_known_002_chunk_5++projected_known_002_rest_6.
Proof. rewrite -projected_known_002_head_5. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_5)). Qed.
Definition projected_known_002_rest_7 := drop 128 projected_known_002_rest_6.
Definition projected_known_002_chunk_6 := Eval lazy in take 128 projected_known_002_rest_6.
Lemma projected_known_002_head_6 : take 128 projected_known_002_rest_6=projected_known_002_chunk_6.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_6 : projected_known_002_rest_6=projected_known_002_chunk_6++projected_known_002_rest_7.
Proof. rewrite -projected_known_002_head_6. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_6)). Qed.
Definition projected_known_002_rest_8 := drop 128 projected_known_002_rest_7.
Definition projected_known_002_chunk_7 := Eval lazy in take 128 projected_known_002_rest_7.
Lemma projected_known_002_head_7 : take 128 projected_known_002_rest_7=projected_known_002_chunk_7.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_7 : projected_known_002_rest_7=projected_known_002_chunk_7++projected_known_002_rest_8.
Proof. rewrite -projected_known_002_head_7. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_7)). Qed.
Definition projected_known_002_rest_9 := drop 128 projected_known_002_rest_8.
Definition projected_known_002_chunk_8 := Eval lazy in take 128 projected_known_002_rest_8.
Lemma projected_known_002_head_8 : take 128 projected_known_002_rest_8=projected_known_002_chunk_8.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_8 : projected_known_002_rest_8=projected_known_002_chunk_8++projected_known_002_rest_9.
Proof. rewrite -projected_known_002_head_8. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_8)). Qed.
Definition projected_known_002_rest_10 := drop 128 projected_known_002_rest_9.
Definition projected_known_002_chunk_9 := Eval lazy in take 128 projected_known_002_rest_9.
Lemma projected_known_002_head_9 : take 128 projected_known_002_rest_9=projected_known_002_chunk_9.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_9 : projected_known_002_rest_9=projected_known_002_chunk_9++projected_known_002_rest_10.
Proof. rewrite -projected_known_002_head_9. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_9)). Qed.
Definition projected_known_002_rest_11 := drop 128 projected_known_002_rest_10.
Definition projected_known_002_chunk_10 := Eval lazy in take 128 projected_known_002_rest_10.
Lemma projected_known_002_head_10 : take 128 projected_known_002_rest_10=projected_known_002_chunk_10.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_10 : projected_known_002_rest_10=projected_known_002_chunk_10++projected_known_002_rest_11.
Proof. rewrite -projected_known_002_head_10. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_10)). Qed.
Definition projected_known_002_rest_12 := drop 128 projected_known_002_rest_11.
Definition projected_known_002_chunk_11 := Eval lazy in take 128 projected_known_002_rest_11.
Lemma projected_known_002_head_11 : take 128 projected_known_002_rest_11=projected_known_002_chunk_11.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_11 : projected_known_002_rest_11=projected_known_002_chunk_11++projected_known_002_rest_12.
Proof. rewrite -projected_known_002_head_11. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_11)). Qed.
Definition projected_known_002_rest_13 := drop 128 projected_known_002_rest_12.
Definition projected_known_002_chunk_12 := Eval lazy in take 128 projected_known_002_rest_12.
Lemma projected_known_002_head_12 : take 128 projected_known_002_rest_12=projected_known_002_chunk_12.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_12 : projected_known_002_rest_12=projected_known_002_chunk_12++projected_known_002_rest_13.
Proof. rewrite -projected_known_002_head_12. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_12)). Qed.
Definition projected_known_002_rest_14 := drop 128 projected_known_002_rest_13.
Definition projected_known_002_chunk_13 := Eval lazy in take 128 projected_known_002_rest_13.
Lemma projected_known_002_head_13 : take 128 projected_known_002_rest_13=projected_known_002_chunk_13.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_13 : projected_known_002_rest_13=projected_known_002_chunk_13++projected_known_002_rest_14.
Proof. rewrite -projected_known_002_head_13. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_13)). Qed.
Definition projected_known_002_rest_15 := drop 128 projected_known_002_rest_14.
Definition projected_known_002_chunk_14 := Eval lazy in take 128 projected_known_002_rest_14.
Lemma projected_known_002_head_14 : take 128 projected_known_002_rest_14=projected_known_002_chunk_14.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_14 : projected_known_002_rest_14=projected_known_002_chunk_14++projected_known_002_rest_15.
Proof. rewrite -projected_known_002_head_14. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_14)). Qed.
Definition projected_known_002_rest_16 := drop 128 projected_known_002_rest_15.
Definition projected_known_002_chunk_15 := Eval lazy in take 128 projected_known_002_rest_15.
Lemma projected_known_002_head_15 : take 128 projected_known_002_rest_15=projected_known_002_chunk_15.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_15 : projected_known_002_rest_15=projected_known_002_chunk_15++projected_known_002_rest_16.
Proof. rewrite -projected_known_002_head_15. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_15)). Qed.
Definition projected_known_002_rest_17 := drop 128 projected_known_002_rest_16.
Definition projected_known_002_chunk_16 := Eval lazy in take 128 projected_known_002_rest_16.
Lemma projected_known_002_head_16 : take 128 projected_known_002_rest_16=projected_known_002_chunk_16.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_16 : projected_known_002_rest_16=projected_known_002_chunk_16++projected_known_002_rest_17.
Proof. rewrite -projected_known_002_head_16. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_16)). Qed.
Definition projected_known_002_rest_18 := drop 128 projected_known_002_rest_17.
Definition projected_known_002_chunk_17 := Eval lazy in take 128 projected_known_002_rest_17.
Lemma projected_known_002_head_17 : take 128 projected_known_002_rest_17=projected_known_002_chunk_17.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_17 : projected_known_002_rest_17=projected_known_002_chunk_17++projected_known_002_rest_18.
Proof. rewrite -projected_known_002_head_17. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_17)). Qed.
Definition projected_known_002_rest_19 := drop 128 projected_known_002_rest_18.
Definition projected_known_002_chunk_18 := Eval lazy in take 128 projected_known_002_rest_18.
Lemma projected_known_002_head_18 : take 128 projected_known_002_rest_18=projected_known_002_chunk_18.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_18 : projected_known_002_rest_18=projected_known_002_chunk_18++projected_known_002_rest_19.
Proof. rewrite -projected_known_002_head_18. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_18)). Qed.
Definition projected_known_002_rest_20 := drop 128 projected_known_002_rest_19.
Definition projected_known_002_chunk_19 := Eval lazy in take 128 projected_known_002_rest_19.
Lemma projected_known_002_head_19 : take 128 projected_known_002_rest_19=projected_known_002_chunk_19.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_19 : projected_known_002_rest_19=projected_known_002_chunk_19++projected_known_002_rest_20.
Proof. rewrite -projected_known_002_head_19. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_19)). Qed.
Definition projected_known_002_rest_21 := drop 128 projected_known_002_rest_20.
Definition projected_known_002_chunk_20 := Eval lazy in take 128 projected_known_002_rest_20.
Lemma projected_known_002_head_20 : take 128 projected_known_002_rest_20=projected_known_002_chunk_20.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_20 : projected_known_002_rest_20=projected_known_002_chunk_20++projected_known_002_rest_21.
Proof. rewrite -projected_known_002_head_20. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_20)). Qed.
Definition projected_known_002_rest_22 := drop 128 projected_known_002_rest_21.
Definition projected_known_002_chunk_21 := Eval lazy in take 128 projected_known_002_rest_21.
Lemma projected_known_002_head_21 : take 128 projected_known_002_rest_21=projected_known_002_chunk_21.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_21 : projected_known_002_rest_21=projected_known_002_chunk_21++projected_known_002_rest_22.
Proof. rewrite -projected_known_002_head_21. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_21)). Qed.
Definition projected_known_002_rest_23 := drop 128 projected_known_002_rest_22.
Definition projected_known_002_chunk_22 := Eval lazy in take 128 projected_known_002_rest_22.
Lemma projected_known_002_head_22 : take 128 projected_known_002_rest_22=projected_known_002_chunk_22.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_22 : projected_known_002_rest_22=projected_known_002_chunk_22++projected_known_002_rest_23.
Proof. rewrite -projected_known_002_head_22. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_22)). Qed.
Definition projected_known_002_rest_24 := drop 128 projected_known_002_rest_23.
Definition projected_known_002_chunk_23 := Eval lazy in take 128 projected_known_002_rest_23.
Lemma projected_known_002_head_23 : take 128 projected_known_002_rest_23=projected_known_002_chunk_23.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_23 : projected_known_002_rest_23=projected_known_002_chunk_23++projected_known_002_rest_24.
Proof. rewrite -projected_known_002_head_23. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_23)). Qed.
Definition projected_known_002_rest_25 := drop 128 projected_known_002_rest_24.
Definition projected_known_002_chunk_24 := Eval lazy in take 128 projected_known_002_rest_24.
Lemma projected_known_002_head_24 : take 128 projected_known_002_rest_24=projected_known_002_chunk_24.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_24 : projected_known_002_rest_24=projected_known_002_chunk_24++projected_known_002_rest_25.
Proof. rewrite -projected_known_002_head_24. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_24)). Qed.
Definition projected_known_002_rest_26 := drop 128 projected_known_002_rest_25.
Definition projected_known_002_chunk_25 := Eval lazy in take 128 projected_known_002_rest_25.
Lemma projected_known_002_head_25 : take 128 projected_known_002_rest_25=projected_known_002_chunk_25.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_25 : projected_known_002_rest_25=projected_known_002_chunk_25++projected_known_002_rest_26.
Proof. rewrite -projected_known_002_head_25. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_25)). Qed.
Definition projected_known_002_rest_27 := drop 128 projected_known_002_rest_26.
Definition projected_known_002_chunk_26 := Eval lazy in take 128 projected_known_002_rest_26.
Lemma projected_known_002_head_26 : take 128 projected_known_002_rest_26=projected_known_002_chunk_26.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_26 : projected_known_002_rest_26=projected_known_002_chunk_26++projected_known_002_rest_27.
Proof. rewrite -projected_known_002_head_26. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_26)). Qed.
Definition projected_known_002_rest_28 := drop 128 projected_known_002_rest_27.
Definition projected_known_002_chunk_27 := Eval lazy in take 128 projected_known_002_rest_27.
Lemma projected_known_002_head_27 : take 128 projected_known_002_rest_27=projected_known_002_chunk_27.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_27 : projected_known_002_rest_27=projected_known_002_chunk_27++projected_known_002_rest_28.
Proof. rewrite -projected_known_002_head_27. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_27)). Qed.
Definition projected_known_002_rest_29 := drop 128 projected_known_002_rest_28.
Definition projected_known_002_chunk_28 := Eval lazy in take 128 projected_known_002_rest_28.
Lemma projected_known_002_head_28 : take 128 projected_known_002_rest_28=projected_known_002_chunk_28.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_28 : projected_known_002_rest_28=projected_known_002_chunk_28++projected_known_002_rest_29.
Proof. rewrite -projected_known_002_head_28. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_28)). Qed.
Definition projected_known_002_rest_30 := drop 128 projected_known_002_rest_29.
Definition projected_known_002_chunk_29 := Eval lazy in take 128 projected_known_002_rest_29.
Lemma projected_known_002_head_29 : take 128 projected_known_002_rest_29=projected_known_002_chunk_29.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_29 : projected_known_002_rest_29=projected_known_002_chunk_29++projected_known_002_rest_30.
Proof. rewrite -projected_known_002_head_29. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_29)). Qed.
Definition projected_known_002_rest_31 := drop 128 projected_known_002_rest_30.
Definition projected_known_002_chunk_30 := Eval lazy in take 128 projected_known_002_rest_30.
Lemma projected_known_002_head_30 : take 128 projected_known_002_rest_30=projected_known_002_chunk_30.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_30 : projected_known_002_rest_30=projected_known_002_chunk_30++projected_known_002_rest_31.
Proof. rewrite -projected_known_002_head_30. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_30)). Qed.
Definition projected_known_002_rest_32 := drop 128 projected_known_002_rest_31.
Definition projected_known_002_chunk_31 := Eval lazy in take 128 projected_known_002_rest_31.
Lemma projected_known_002_head_31 : take 128 projected_known_002_rest_31=projected_known_002_chunk_31.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_31 : projected_known_002_rest_31=projected_known_002_chunk_31++projected_known_002_rest_32.
Proof. rewrite -projected_known_002_head_31. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_31)). Qed.
Definition projected_known_002_rest_33 := drop 128 projected_known_002_rest_32.
Definition projected_known_002_chunk_32 := Eval lazy in take 128 projected_known_002_rest_32.
Lemma projected_known_002_head_32 : take 128 projected_known_002_rest_32=projected_known_002_chunk_32.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_32 : projected_known_002_rest_32=projected_known_002_chunk_32++projected_known_002_rest_33.
Proof. rewrite -projected_known_002_head_32. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_32)). Qed.
Definition projected_known_002_rest_34 := drop 128 projected_known_002_rest_33.
Definition projected_known_002_chunk_33 := Eval lazy in take 128 projected_known_002_rest_33.
Lemma projected_known_002_head_33 : take 128 projected_known_002_rest_33=projected_known_002_chunk_33.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_33 : projected_known_002_rest_33=projected_known_002_chunk_33++projected_known_002_rest_34.
Proof. rewrite -projected_known_002_head_33. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_33)). Qed.
Definition projected_known_002_rest_35 := drop 128 projected_known_002_rest_34.
Definition projected_known_002_chunk_34 := Eval lazy in take 128 projected_known_002_rest_34.
Lemma projected_known_002_head_34 : take 128 projected_known_002_rest_34=projected_known_002_chunk_34.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_34 : projected_known_002_rest_34=projected_known_002_chunk_34++projected_known_002_rest_35.
Proof. rewrite -projected_known_002_head_34. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_34)). Qed.
Definition projected_known_002_rest_36 := drop 128 projected_known_002_rest_35.
Definition projected_known_002_chunk_35 := Eval lazy in take 128 projected_known_002_rest_35.
Lemma projected_known_002_head_35 : take 128 projected_known_002_rest_35=projected_known_002_chunk_35.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_35 : projected_known_002_rest_35=projected_known_002_chunk_35++projected_known_002_rest_36.
Proof. rewrite -projected_known_002_head_35. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_35)). Qed.
Definition projected_known_002_rest_37 := drop 128 projected_known_002_rest_36.
Definition projected_known_002_chunk_36 := Eval lazy in take 128 projected_known_002_rest_36.
Lemma projected_known_002_head_36 : take 128 projected_known_002_rest_36=projected_known_002_chunk_36.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_36 : projected_known_002_rest_36=projected_known_002_chunk_36++projected_known_002_rest_37.
Proof. rewrite -projected_known_002_head_36. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_36)). Qed.
Definition projected_known_002_rest_38 := drop 128 projected_known_002_rest_37.
Definition projected_known_002_chunk_37 := Eval lazy in take 128 projected_known_002_rest_37.
Lemma projected_known_002_head_37 : take 128 projected_known_002_rest_37=projected_known_002_chunk_37.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_37 : projected_known_002_rest_37=projected_known_002_chunk_37++projected_known_002_rest_38.
Proof. rewrite -projected_known_002_head_37. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_37)). Qed.
Definition projected_known_002_rest_39 := drop 128 projected_known_002_rest_38.
Definition projected_known_002_chunk_38 := Eval lazy in take 128 projected_known_002_rest_38.
Lemma projected_known_002_head_38 : take 128 projected_known_002_rest_38=projected_known_002_chunk_38.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_38 : projected_known_002_rest_38=projected_known_002_chunk_38++projected_known_002_rest_39.
Proof. rewrite -projected_known_002_head_38. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_38)). Qed.
Definition projected_known_002_rest_40 := drop 128 projected_known_002_rest_39.
Definition projected_known_002_chunk_39 := Eval lazy in take 128 projected_known_002_rest_39.
Lemma projected_known_002_head_39 : take 128 projected_known_002_rest_39=projected_known_002_chunk_39.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_39 : projected_known_002_rest_39=projected_known_002_chunk_39++projected_known_002_rest_40.
Proof. rewrite -projected_known_002_head_39. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_39)). Qed.
Definition projected_known_002_rest_41 := drop 128 projected_known_002_rest_40.
Definition projected_known_002_chunk_40 := Eval lazy in take 128 projected_known_002_rest_40.
Lemma projected_known_002_head_40 : take 128 projected_known_002_rest_40=projected_known_002_chunk_40.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_40 : projected_known_002_rest_40=projected_known_002_chunk_40++projected_known_002_rest_41.
Proof. rewrite -projected_known_002_head_40. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_40)). Qed.
Definition projected_known_002_rest_42 := drop 128 projected_known_002_rest_41.
Definition projected_known_002_chunk_41 := Eval lazy in take 128 projected_known_002_rest_41.
Lemma projected_known_002_head_41 : take 128 projected_known_002_rest_41=projected_known_002_chunk_41.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_41 : projected_known_002_rest_41=projected_known_002_chunk_41++projected_known_002_rest_42.
Proof. rewrite -projected_known_002_head_41. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_41)). Qed.
Definition projected_known_002_rest_43 := drop 128 projected_known_002_rest_42.
Definition projected_known_002_chunk_42 := Eval lazy in take 128 projected_known_002_rest_42.
Lemma projected_known_002_head_42 : take 128 projected_known_002_rest_42=projected_known_002_chunk_42.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_42 : projected_known_002_rest_42=projected_known_002_chunk_42++projected_known_002_rest_43.
Proof. rewrite -projected_known_002_head_42. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_42)). Qed.
Definition projected_known_002_rest_44 := drop 128 projected_known_002_rest_43.
Definition projected_known_002_chunk_43 := Eval lazy in take 128 projected_known_002_rest_43.
Lemma projected_known_002_head_43 : take 128 projected_known_002_rest_43=projected_known_002_chunk_43.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_43 : projected_known_002_rest_43=projected_known_002_chunk_43++projected_known_002_rest_44.
Proof. rewrite -projected_known_002_head_43. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_43)). Qed.
Definition projected_known_002_rest_45 := drop 128 projected_known_002_rest_44.
Definition projected_known_002_chunk_44 := Eval lazy in take 128 projected_known_002_rest_44.
Lemma projected_known_002_head_44 : take 128 projected_known_002_rest_44=projected_known_002_chunk_44.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_44 : projected_known_002_rest_44=projected_known_002_chunk_44++projected_known_002_rest_45.
Proof. rewrite -projected_known_002_head_44. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_44)). Qed.
Definition projected_known_002_rest_46 := drop 128 projected_known_002_rest_45.
Definition projected_known_002_chunk_45 := Eval lazy in take 128 projected_known_002_rest_45.
Lemma projected_known_002_head_45 : take 128 projected_known_002_rest_45=projected_known_002_chunk_45.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_45 : projected_known_002_rest_45=projected_known_002_chunk_45++projected_known_002_rest_46.
Proof. rewrite -projected_known_002_head_45. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_45)). Qed.
Definition projected_known_002_rest_47 := drop 128 projected_known_002_rest_46.
Definition projected_known_002_chunk_46 := Eval lazy in take 128 projected_known_002_rest_46.
Lemma projected_known_002_head_46 : take 128 projected_known_002_rest_46=projected_known_002_chunk_46.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_46 : projected_known_002_rest_46=projected_known_002_chunk_46++projected_known_002_rest_47.
Proof. rewrite -projected_known_002_head_46. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_46)). Qed.
Definition projected_known_002_rest_48 := drop 128 projected_known_002_rest_47.
Definition projected_known_002_chunk_47 := Eval lazy in take 128 projected_known_002_rest_47.
Lemma projected_known_002_head_47 : take 128 projected_known_002_rest_47=projected_known_002_chunk_47.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_47 : projected_known_002_rest_47=projected_known_002_chunk_47++projected_known_002_rest_48.
Proof. rewrite -projected_known_002_head_47. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_47)). Qed.
Definition projected_known_002_rest_49 := drop 128 projected_known_002_rest_48.
Definition projected_known_002_chunk_48 := Eval lazy in take 128 projected_known_002_rest_48.
Lemma projected_known_002_head_48 : take 128 projected_known_002_rest_48=projected_known_002_chunk_48.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_48 : projected_known_002_rest_48=projected_known_002_chunk_48++projected_known_002_rest_49.
Proof. rewrite -projected_known_002_head_48. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_48)). Qed.
Definition projected_known_002_rest_50 := drop 128 projected_known_002_rest_49.
Definition projected_known_002_chunk_49 := Eval lazy in take 128 projected_known_002_rest_49.
Lemma projected_known_002_head_49 : take 128 projected_known_002_rest_49=projected_known_002_chunk_49.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_49 : projected_known_002_rest_49=projected_known_002_chunk_49++projected_known_002_rest_50.
Proof. rewrite -projected_known_002_head_49. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_49)). Qed.
Definition projected_known_002_rest_51 := drop 128 projected_known_002_rest_50.
Definition projected_known_002_chunk_50 := Eval lazy in take 128 projected_known_002_rest_50.
Lemma projected_known_002_head_50 : take 128 projected_known_002_rest_50=projected_known_002_chunk_50.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_50 : projected_known_002_rest_50=projected_known_002_chunk_50++projected_known_002_rest_51.
Proof. rewrite -projected_known_002_head_50. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_50)). Qed.
Definition projected_known_002_rest_52 := drop 128 projected_known_002_rest_51.
Definition projected_known_002_chunk_51 := Eval lazy in take 128 projected_known_002_rest_51.
Lemma projected_known_002_head_51 : take 128 projected_known_002_rest_51=projected_known_002_chunk_51.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_51 : projected_known_002_rest_51=projected_known_002_chunk_51++projected_known_002_rest_52.
Proof. rewrite -projected_known_002_head_51. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_51)). Qed.
Definition projected_known_002_rest_53 := drop 128 projected_known_002_rest_52.
Definition projected_known_002_chunk_52 := Eval lazy in take 128 projected_known_002_rest_52.
Lemma projected_known_002_head_52 : take 128 projected_known_002_rest_52=projected_known_002_chunk_52.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_52 : projected_known_002_rest_52=projected_known_002_chunk_52++projected_known_002_rest_53.
Proof. rewrite -projected_known_002_head_52. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_52)). Qed.
Definition projected_known_002_rest_54 := drop 128 projected_known_002_rest_53.
Definition projected_known_002_chunk_53 := Eval lazy in take 128 projected_known_002_rest_53.
Lemma projected_known_002_head_53 : take 128 projected_known_002_rest_53=projected_known_002_chunk_53.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_53 : projected_known_002_rest_53=projected_known_002_chunk_53++projected_known_002_rest_54.
Proof. rewrite -projected_known_002_head_53. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_53)). Qed.
Definition projected_known_002_rest_55 := drop 128 projected_known_002_rest_54.
Definition projected_known_002_chunk_54 := Eval lazy in take 128 projected_known_002_rest_54.
Lemma projected_known_002_head_54 : take 128 projected_known_002_rest_54=projected_known_002_chunk_54.
Proof. reflexivity. Qed.
Lemma projected_known_002_split_54 : projected_known_002_rest_54=projected_known_002_chunk_54++projected_known_002_rest_55.
Proof. rewrite -projected_known_002_head_54. exact(Logic.eq_sym(cat_take_drop 128 projected_known_002_rest_54)). Qed.
Lemma projected_known_002_end : projected_known_002_rest_55=[::].
Proof. reflexivity. Qed.
Definition projected_known_002_packed_55 : seq VarOrder.T := [::].
Lemma projected_known_002_equal_55 : projected_known_002_rest_55=projected_known_002_packed_55.
Proof. exact projected_known_002_end. Qed.
Definition projected_known_002_packed_54 := projected_known_002_chunk_54++projected_known_002_packed_55.
Lemma projected_known_002_equal_54 : projected_known_002_rest_54=projected_known_002_packed_54.
Proof. rewrite projected_known_002_split_54 projected_known_002_equal_55. reflexivity. Qed.
Definition projected_known_002_packed_53 := projected_known_002_chunk_53++projected_known_002_packed_54.
Lemma projected_known_002_equal_53 : projected_known_002_rest_53=projected_known_002_packed_53.
Proof. rewrite projected_known_002_split_53 projected_known_002_equal_54. reflexivity. Qed.
Definition projected_known_002_packed_52 := projected_known_002_chunk_52++projected_known_002_packed_53.
Lemma projected_known_002_equal_52 : projected_known_002_rest_52=projected_known_002_packed_52.
Proof. rewrite projected_known_002_split_52 projected_known_002_equal_53. reflexivity. Qed.
Definition projected_known_002_packed_51 := projected_known_002_chunk_51++projected_known_002_packed_52.
Lemma projected_known_002_equal_51 : projected_known_002_rest_51=projected_known_002_packed_51.
Proof. rewrite projected_known_002_split_51 projected_known_002_equal_52. reflexivity. Qed.
Definition projected_known_002_packed_50 := projected_known_002_chunk_50++projected_known_002_packed_51.
Lemma projected_known_002_equal_50 : projected_known_002_rest_50=projected_known_002_packed_50.
Proof. rewrite projected_known_002_split_50 projected_known_002_equal_51. reflexivity. Qed.
Definition projected_known_002_packed_49 := projected_known_002_chunk_49++projected_known_002_packed_50.
Lemma projected_known_002_equal_49 : projected_known_002_rest_49=projected_known_002_packed_49.
Proof. rewrite projected_known_002_split_49 projected_known_002_equal_50. reflexivity. Qed.
Definition projected_known_002_packed_48 := projected_known_002_chunk_48++projected_known_002_packed_49.
Lemma projected_known_002_equal_48 : projected_known_002_rest_48=projected_known_002_packed_48.
Proof. rewrite projected_known_002_split_48 projected_known_002_equal_49. reflexivity. Qed.
Definition projected_known_002_packed_47 := projected_known_002_chunk_47++projected_known_002_packed_48.
Lemma projected_known_002_equal_47 : projected_known_002_rest_47=projected_known_002_packed_47.
Proof. rewrite projected_known_002_split_47 projected_known_002_equal_48. reflexivity. Qed.
Definition projected_known_002_packed_46 := projected_known_002_chunk_46++projected_known_002_packed_47.
Lemma projected_known_002_equal_46 : projected_known_002_rest_46=projected_known_002_packed_46.
Proof. rewrite projected_known_002_split_46 projected_known_002_equal_47. reflexivity. Qed.
Definition projected_known_002_packed_45 := projected_known_002_chunk_45++projected_known_002_packed_46.
Lemma projected_known_002_equal_45 : projected_known_002_rest_45=projected_known_002_packed_45.
Proof. rewrite projected_known_002_split_45 projected_known_002_equal_46. reflexivity. Qed.
Definition projected_known_002_packed_44 := projected_known_002_chunk_44++projected_known_002_packed_45.
Lemma projected_known_002_equal_44 : projected_known_002_rest_44=projected_known_002_packed_44.
Proof. rewrite projected_known_002_split_44 projected_known_002_equal_45. reflexivity. Qed.
Definition projected_known_002_packed_43 := projected_known_002_chunk_43++projected_known_002_packed_44.
Lemma projected_known_002_equal_43 : projected_known_002_rest_43=projected_known_002_packed_43.
Proof. rewrite projected_known_002_split_43 projected_known_002_equal_44. reflexivity. Qed.
Definition projected_known_002_packed_42 := projected_known_002_chunk_42++projected_known_002_packed_43.
Lemma projected_known_002_equal_42 : projected_known_002_rest_42=projected_known_002_packed_42.
Proof. rewrite projected_known_002_split_42 projected_known_002_equal_43. reflexivity. Qed.
Definition projected_known_002_packed_41 := projected_known_002_chunk_41++projected_known_002_packed_42.
Lemma projected_known_002_equal_41 : projected_known_002_rest_41=projected_known_002_packed_41.
Proof. rewrite projected_known_002_split_41 projected_known_002_equal_42. reflexivity. Qed.
Definition projected_known_002_packed_40 := projected_known_002_chunk_40++projected_known_002_packed_41.
Lemma projected_known_002_equal_40 : projected_known_002_rest_40=projected_known_002_packed_40.
Proof. rewrite projected_known_002_split_40 projected_known_002_equal_41. reflexivity. Qed.
Definition projected_known_002_packed_39 := projected_known_002_chunk_39++projected_known_002_packed_40.
Lemma projected_known_002_equal_39 : projected_known_002_rest_39=projected_known_002_packed_39.
Proof. rewrite projected_known_002_split_39 projected_known_002_equal_40. reflexivity. Qed.
Definition projected_known_002_packed_38 := projected_known_002_chunk_38++projected_known_002_packed_39.
Lemma projected_known_002_equal_38 : projected_known_002_rest_38=projected_known_002_packed_38.
Proof. rewrite projected_known_002_split_38 projected_known_002_equal_39. reflexivity. Qed.
Definition projected_known_002_packed_37 := projected_known_002_chunk_37++projected_known_002_packed_38.
Lemma projected_known_002_equal_37 : projected_known_002_rest_37=projected_known_002_packed_37.
Proof. rewrite projected_known_002_split_37 projected_known_002_equal_38. reflexivity. Qed.
Definition projected_known_002_packed_36 := projected_known_002_chunk_36++projected_known_002_packed_37.
Lemma projected_known_002_equal_36 : projected_known_002_rest_36=projected_known_002_packed_36.
Proof. rewrite projected_known_002_split_36 projected_known_002_equal_37. reflexivity. Qed.
Definition projected_known_002_packed_35 := projected_known_002_chunk_35++projected_known_002_packed_36.
Lemma projected_known_002_equal_35 : projected_known_002_rest_35=projected_known_002_packed_35.
Proof. rewrite projected_known_002_split_35 projected_known_002_equal_36. reflexivity. Qed.
Definition projected_known_002_packed_34 := projected_known_002_chunk_34++projected_known_002_packed_35.
Lemma projected_known_002_equal_34 : projected_known_002_rest_34=projected_known_002_packed_34.
Proof. rewrite projected_known_002_split_34 projected_known_002_equal_35. reflexivity. Qed.
Definition projected_known_002_packed_33 := projected_known_002_chunk_33++projected_known_002_packed_34.
Lemma projected_known_002_equal_33 : projected_known_002_rest_33=projected_known_002_packed_33.
Proof. rewrite projected_known_002_split_33 projected_known_002_equal_34. reflexivity. Qed.
Definition projected_known_002_packed_32 := projected_known_002_chunk_32++projected_known_002_packed_33.
Lemma projected_known_002_equal_32 : projected_known_002_rest_32=projected_known_002_packed_32.
Proof. rewrite projected_known_002_split_32 projected_known_002_equal_33. reflexivity. Qed.
Definition projected_known_002_packed_31 := projected_known_002_chunk_31++projected_known_002_packed_32.
Lemma projected_known_002_equal_31 : projected_known_002_rest_31=projected_known_002_packed_31.
Proof. rewrite projected_known_002_split_31 projected_known_002_equal_32. reflexivity. Qed.
Definition projected_known_002_packed_30 := projected_known_002_chunk_30++projected_known_002_packed_31.
Lemma projected_known_002_equal_30 : projected_known_002_rest_30=projected_known_002_packed_30.
Proof. rewrite projected_known_002_split_30 projected_known_002_equal_31. reflexivity. Qed.
Definition projected_known_002_packed_29 := projected_known_002_chunk_29++projected_known_002_packed_30.
Lemma projected_known_002_equal_29 : projected_known_002_rest_29=projected_known_002_packed_29.
Proof. rewrite projected_known_002_split_29 projected_known_002_equal_30. reflexivity. Qed.
Definition projected_known_002_packed_28 := projected_known_002_chunk_28++projected_known_002_packed_29.
Lemma projected_known_002_equal_28 : projected_known_002_rest_28=projected_known_002_packed_28.
Proof. rewrite projected_known_002_split_28 projected_known_002_equal_29. reflexivity. Qed.
Definition projected_known_002_packed_27 := projected_known_002_chunk_27++projected_known_002_packed_28.
Lemma projected_known_002_equal_27 : projected_known_002_rest_27=projected_known_002_packed_27.
Proof. rewrite projected_known_002_split_27 projected_known_002_equal_28. reflexivity. Qed.
Definition projected_known_002_packed_26 := projected_known_002_chunk_26++projected_known_002_packed_27.
Lemma projected_known_002_equal_26 : projected_known_002_rest_26=projected_known_002_packed_26.
Proof. rewrite projected_known_002_split_26 projected_known_002_equal_27. reflexivity. Qed.
Definition projected_known_002_packed_25 := projected_known_002_chunk_25++projected_known_002_packed_26.
Lemma projected_known_002_equal_25 : projected_known_002_rest_25=projected_known_002_packed_25.
Proof. rewrite projected_known_002_split_25 projected_known_002_equal_26. reflexivity. Qed.
Definition projected_known_002_packed_24 := projected_known_002_chunk_24++projected_known_002_packed_25.
Lemma projected_known_002_equal_24 : projected_known_002_rest_24=projected_known_002_packed_24.
Proof. rewrite projected_known_002_split_24 projected_known_002_equal_25. reflexivity. Qed.
Definition projected_known_002_packed_23 := projected_known_002_chunk_23++projected_known_002_packed_24.
Lemma projected_known_002_equal_23 : projected_known_002_rest_23=projected_known_002_packed_23.
Proof. rewrite projected_known_002_split_23 projected_known_002_equal_24. reflexivity. Qed.
Definition projected_known_002_packed_22 := projected_known_002_chunk_22++projected_known_002_packed_23.
Lemma projected_known_002_equal_22 : projected_known_002_rest_22=projected_known_002_packed_22.
Proof. rewrite projected_known_002_split_22 projected_known_002_equal_23. reflexivity. Qed.
Definition projected_known_002_packed_21 := projected_known_002_chunk_21++projected_known_002_packed_22.
Lemma projected_known_002_equal_21 : projected_known_002_rest_21=projected_known_002_packed_21.
Proof. rewrite projected_known_002_split_21 projected_known_002_equal_22. reflexivity. Qed.
Definition projected_known_002_packed_20 := projected_known_002_chunk_20++projected_known_002_packed_21.
Lemma projected_known_002_equal_20 : projected_known_002_rest_20=projected_known_002_packed_20.
Proof. rewrite projected_known_002_split_20 projected_known_002_equal_21. reflexivity. Qed.
Definition projected_known_002_packed_19 := projected_known_002_chunk_19++projected_known_002_packed_20.
Lemma projected_known_002_equal_19 : projected_known_002_rest_19=projected_known_002_packed_19.
Proof. rewrite projected_known_002_split_19 projected_known_002_equal_20. reflexivity. Qed.
Definition projected_known_002_packed_18 := projected_known_002_chunk_18++projected_known_002_packed_19.
Lemma projected_known_002_equal_18 : projected_known_002_rest_18=projected_known_002_packed_18.
Proof. rewrite projected_known_002_split_18 projected_known_002_equal_19. reflexivity. Qed.
Definition projected_known_002_packed_17 := projected_known_002_chunk_17++projected_known_002_packed_18.
Lemma projected_known_002_equal_17 : projected_known_002_rest_17=projected_known_002_packed_17.
Proof. rewrite projected_known_002_split_17 projected_known_002_equal_18. reflexivity. Qed.
Definition projected_known_002_packed_16 := projected_known_002_chunk_16++projected_known_002_packed_17.
Lemma projected_known_002_equal_16 : projected_known_002_rest_16=projected_known_002_packed_16.
Proof. rewrite projected_known_002_split_16 projected_known_002_equal_17. reflexivity. Qed.
Definition projected_known_002_packed_15 := projected_known_002_chunk_15++projected_known_002_packed_16.
Lemma projected_known_002_equal_15 : projected_known_002_rest_15=projected_known_002_packed_15.
Proof. rewrite projected_known_002_split_15 projected_known_002_equal_16. reflexivity. Qed.
Definition projected_known_002_packed_14 := projected_known_002_chunk_14++projected_known_002_packed_15.
Lemma projected_known_002_equal_14 : projected_known_002_rest_14=projected_known_002_packed_14.
Proof. rewrite projected_known_002_split_14 projected_known_002_equal_15. reflexivity. Qed.
Definition projected_known_002_packed_13 := projected_known_002_chunk_13++projected_known_002_packed_14.
Lemma projected_known_002_equal_13 : projected_known_002_rest_13=projected_known_002_packed_13.
Proof. rewrite projected_known_002_split_13 projected_known_002_equal_14. reflexivity. Qed.
Definition projected_known_002_packed_12 := projected_known_002_chunk_12++projected_known_002_packed_13.
Lemma projected_known_002_equal_12 : projected_known_002_rest_12=projected_known_002_packed_12.
Proof. rewrite projected_known_002_split_12 projected_known_002_equal_13. reflexivity. Qed.
Definition projected_known_002_packed_11 := projected_known_002_chunk_11++projected_known_002_packed_12.
Lemma projected_known_002_equal_11 : projected_known_002_rest_11=projected_known_002_packed_11.
Proof. rewrite projected_known_002_split_11 projected_known_002_equal_12. reflexivity. Qed.
Definition projected_known_002_packed_10 := projected_known_002_chunk_10++projected_known_002_packed_11.
Lemma projected_known_002_equal_10 : projected_known_002_rest_10=projected_known_002_packed_10.
Proof. rewrite projected_known_002_split_10 projected_known_002_equal_11. reflexivity. Qed.
Definition projected_known_002_packed_9 := projected_known_002_chunk_9++projected_known_002_packed_10.
Lemma projected_known_002_equal_9 : projected_known_002_rest_9=projected_known_002_packed_9.
Proof. rewrite projected_known_002_split_9 projected_known_002_equal_10. reflexivity. Qed.
Definition projected_known_002_packed_8 := projected_known_002_chunk_8++projected_known_002_packed_9.
Lemma projected_known_002_equal_8 : projected_known_002_rest_8=projected_known_002_packed_8.
Proof. rewrite projected_known_002_split_8 projected_known_002_equal_9. reflexivity. Qed.
Definition projected_known_002_packed_7 := projected_known_002_chunk_7++projected_known_002_packed_8.
Lemma projected_known_002_equal_7 : projected_known_002_rest_7=projected_known_002_packed_7.
Proof. rewrite projected_known_002_split_7 projected_known_002_equal_8. reflexivity. Qed.
Definition projected_known_002_packed_6 := projected_known_002_chunk_6++projected_known_002_packed_7.
Lemma projected_known_002_equal_6 : projected_known_002_rest_6=projected_known_002_packed_6.
Proof. rewrite projected_known_002_split_6 projected_known_002_equal_7. reflexivity. Qed.
Definition projected_known_002_packed_5 := projected_known_002_chunk_5++projected_known_002_packed_6.
Lemma projected_known_002_equal_5 : projected_known_002_rest_5=projected_known_002_packed_5.
Proof. rewrite projected_known_002_split_5 projected_known_002_equal_6. reflexivity. Qed.
Definition projected_known_002_packed_4 := projected_known_002_chunk_4++projected_known_002_packed_5.
Lemma projected_known_002_equal_4 : projected_known_002_rest_4=projected_known_002_packed_4.
Proof. rewrite projected_known_002_split_4 projected_known_002_equal_5. reflexivity. Qed.
Definition projected_known_002_packed_3 := projected_known_002_chunk_3++projected_known_002_packed_4.
Lemma projected_known_002_equal_3 : projected_known_002_rest_3=projected_known_002_packed_3.
Proof. rewrite projected_known_002_split_3 projected_known_002_equal_4. reflexivity. Qed.
Definition projected_known_002_packed_2 := projected_known_002_chunk_2++projected_known_002_packed_3.
Lemma projected_known_002_equal_2 : projected_known_002_rest_2=projected_known_002_packed_2.
Proof. rewrite projected_known_002_split_2 projected_known_002_equal_3. reflexivity. Qed.
Definition projected_known_002_packed_1 := projected_known_002_chunk_1++projected_known_002_packed_2.
Lemma projected_known_002_equal_1 : projected_known_002_rest_1=projected_known_002_packed_1.
Proof. rewrite projected_known_002_split_1 projected_known_002_equal_2. reflexivity. Qed.
Definition projected_known_002_packed_0 := projected_known_002_chunk_0++projected_known_002_packed_1.
Lemma projected_known_002_equal_0 : projected_known_002_rest_0=projected_known_002_packed_0.
Proof. rewrite projected_known_002_split_0 projected_known_002_equal_1. reflexivity. Qed.
Definition checkpoint_known_002 := projected_known_002_packed_0.
Theorem checkpoint_known_002_correct : view_known nut_segment_view_002=checkpoint_known_002.
Proof. exact projected_known_002_equal_0. Qed.
