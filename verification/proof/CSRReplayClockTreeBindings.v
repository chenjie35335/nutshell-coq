From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel FastLoEvaluation CSRReplayMemoryControlTypes.
Module CSRReplayClockTreeBindings.
Definition rows : seq (VarOrder.T * VarOrder.T * nat) := [::(61%num,60%num,65074);(108%num,60%num,65049);(158%num,60%num,65023);(206%num,60%num,64997);(272%num,60%num,64963);(310%num,60%num,64943);(1298%num,60%num,64558);(1344%num,60%num,64533);(3587%num,108%num,61574);(3624%num,108%num,61541);(5730%num,206%num,59022);(5767%num,206%num,58988);(7224%num,272%num,57262);(7357%num,310%num,57007);(7923%num,1298%num,56553);(8011%num,1298%num,56472);(8145%num,1298%num,56348);(8605%num,7923%num,55873);(8903%num,8605%num,55675);(8828%num,8605%num,55726);(9213%num,8828%num,55228);(8840%num,8605%num,55719);(9296%num,8840%num,55117);(8872%num,8605%num,55700);(9379%num,8872%num,55006);(8880%num,8605%num,55693);(9463%num,8880%num,54895);(8888%num,8605%num,55686);(9547%num,8888%num,54784);(41420%num,8011%num,22058);(41545%num,8011%num,21967);(41553%num,8011%num,21960);(41575%num,8011%num,21941);(41623%num,8011%num,21894);(44394%num,41553%num,18702);(44404%num,41553%num,18695);(44961%num,41575%num,18097);(46400%num,1344%num,15724);(46486%num,1344%num,15638);(46572%num,1344%num,15594);(46595%num,1344%num,15572);(48348%num,46486%num,13480);(48393%num,46486%num,13435);(51581%num,46595%num,9598);(53296%num,51581%num,8904)].
Definition sink (row : VarOrder.T * VarOrder.T * nat) := row.1.1.
Definition source (row : VarOrder.T * VarOrder.T * nat) := row.1.2.
Definition position (row : VarOrder.T * VarOrder.T * nat) := row.2.
Definition statement row := @Sfcnct VarOrder.T (sink row) (@Eref VarOrder.T (source row)).
Definition clock_ids := 60%num :: map sink rows.
Definition row_checked row := (position row < size NutCoreModel.lo_module_0_stmts) &&
 (TE.find (sink row) CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types == Some Fclock) &&
 (sink row \notin LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts).
Lemma actual_selection : map (fun row => nth (@Sskip VarOrder.T) NutCoreModel.lo_module_0_stmts (position row)) rows = map statement rows.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_rows_checked : all row_checked rows = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_register_clock_inventory : all (fun (st : fstmt VarOrder.T) => match st with Sreg r => clock r \in clock_ids | _ => true end) NutCoreModel.lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Fixpoint ordered rows known := match rows with [::] => true | row::tail => (source row \in known) && ordered tail (sink row::known) end.
Lemma actual_ordered : ordered rows [::60%num] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nth_member (A : Type) (default : A) xs : forall n, n < size xs -> List.In (nth default xs n) xs.
Proof.
 induction xs as [|head tail IH]; intros n Bound; first discriminate.
 destruct n as [|n]; first (left; reflexivity). right. apply IH. exact Bound.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts rows CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_clock_row row : List.In row rows ->
 List.In (statement row) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) /\
 TE.find (sink row) CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types = Some Fclock.
Proof.
 intro Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_rows_checked Member.
 move/andP:Check=>[/andP[Bound /eqP Typ] NotRegister].
 have ModelMember : List.In (statement row) NutCoreModel.lo_module_0_stmts.
 { have Selected : List.In (statement row) (map statement rows) := List.in_map statement rows row Member.
   rewrite <- actual_selection in Selected. apply List.in_map_iff in Selected.
   destruct Selected as [other [Equal Other]]. rewrite <- Equal.
   apply nth_member.
   have C:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_rows_checked Other.
   move/andP:C=>[/andP[OtherBound _] _]. exact OtherBound. }
 split; last exact Typ.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact ModelMember.
 change ((sink row \notin LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) = true). exact NotRegister.
Qed.
Print Assumptions actual_clock_row.
Print Assumptions actual_register_clock_inventory.
End CSRReplayClockTreeBindings.
