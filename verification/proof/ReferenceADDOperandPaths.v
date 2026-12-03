From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone LoSelectedPath.
Definition reference_add_operand2_edges : seq selected_edge := [::RefNode (33906%num) (20102%num);
MuxNode (20102%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; true; true]) (@Eref VarOrder.T (21679%num))) (14721%num) (40150%num) false;
MuxNode (40150%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; true; true]) (@Eref VarOrder.T (21679%num))) (14723%num) (40151%num) false;
MuxNode (40151%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; true; true]) (@Eref VarOrder.T (21679%num))) (14725%num) (40152%num) false;
MuxNode (40152%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; true; true]) (@Eref VarOrder.T (21679%num))) (14727%num) (40153%num) false;
MuxNode (40153%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; true; true]) (@Eref VarOrder.T (21679%num))) (14729%num) (40154%num) false;
MuxNode (40154%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; true; true]) (@Eref VarOrder.T (21679%num))) (14731%num) (40155%num) false;
MuxNode (40155%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; true; true]) (@Eref VarOrder.T (21679%num))) (14733%num) (40156%num) false;
MuxNode (40156%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; true; true]) (@Eref VarOrder.T (21679%num))) (14735%num) (40157%num) false;
MuxNode (40157%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; false; true]) (@Eref VarOrder.T (21679%num))) (14737%num) (40158%num) false;
MuxNode (40158%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; false; true]) (@Eref VarOrder.T (21679%num))) (14739%num) (40159%num) false;
MuxNode (40159%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; false; true]) (@Eref VarOrder.T (21679%num))) (14741%num) (40160%num) false;
MuxNode (40160%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; false; true]) (@Eref VarOrder.T (21679%num))) (14743%num) (40161%num) false;
MuxNode (40161%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; false; true]) (@Eref VarOrder.T (21679%num))) (14745%num) (40162%num) false;
MuxNode (40162%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; false; true]) (@Eref VarOrder.T (21679%num))) (14747%num) (40163%num) false;
MuxNode (40163%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; false; true]) (@Eref VarOrder.T (21679%num))) (14749%num) (40164%num) false;
MuxNode (40164%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (21679%num))) (14751%num) (40165%num) false;
MuxNode (40165%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (21679%num))) (14753%num) (40166%num) false;
MuxNode (40166%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; true; true]) (@Eref VarOrder.T (21679%num))) (14755%num) (40167%num) false;
MuxNode (40167%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; true; true]) (@Eref VarOrder.T (21679%num))) (14757%num) (40168%num) false;
MuxNode (40168%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; true; true]) (@Eref VarOrder.T (21679%num))) (14759%num) (40169%num) false;
MuxNode (40169%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; false; true]) (@Eref VarOrder.T (21679%num))) (14761%num) (40170%num) false;
MuxNode (40170%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; false; true]) (@Eref VarOrder.T (21679%num))) (14763%num) (40171%num) false;
MuxNode (40171%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (21679%num))) (14765%num) (40172%num) false;
MuxNode (40172%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (21679%num))) (14767%num) (40173%num) false;
MuxNode (40173%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (21679%num))) (14769%num) (40174%num) false;
MuxNode (40174%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (21679%num))) (14771%num) (40175%num) false;
MuxNode (40175%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (21679%num))) (14773%num) (40176%num) false;
MuxNode (40176%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (21679%num))) (14775%num) (40177%num) false;
MuxNode (40177%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (21679%num))) (14777%num) (40178%num) false;
MuxNode (40178%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (21679%num))) (14779%num) (40179%num) true;
RefNode (14779%num) (9760%num)].
Definition reference_add_operand2_positions : seq nat := [::31248;24431;24430;24429;24428;24427;24426;24425;24424;24423;24422;24421;24420;24419;24418;24417;24416;24415;24414;24413;24412;24411;24410;24409;24408;24407;24406;24405;24404;24403;24402;24397].
Lemma reference_add_operand2_actual_ast : map edge_statement reference_add_operand2_edges =
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_add_operand2_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_operand2_connected : path_connected (33906%num) (9760%num) reference_add_operand2_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem reference_add_operand2_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) reference_add_operand2_edges ->
 Store.acc (33906%num) store = DAC.fit (Fuint 64) (Store.acc (9760%num) store).
Proof.
 move=> Ready. exact (selected_path_value choices phase path te store _ _ (9760%num) Ready reference_add_operand2_connected).
Qed.
Print Assumptions reference_add_operand2_path_value.
Definition reference_add_operand3_edges : seq selected_edge := [::RefNode (33905%num) (22466%num);
MuxNode (22466%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; true; true]) (@Eref VarOrder.T (36247%num))) (14721%num) (36246%num) false;
MuxNode (36246%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; true; true]) (@Eref VarOrder.T (36247%num))) (14723%num) (36248%num) false;
MuxNode (36248%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; true; true]) (@Eref VarOrder.T (36247%num))) (14725%num) (36249%num) false;
MuxNode (36249%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; true; true]) (@Eref VarOrder.T (36247%num))) (14727%num) (36250%num) false;
MuxNode (36250%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; true; true]) (@Eref VarOrder.T (36247%num))) (14729%num) (36251%num) false;
MuxNode (36251%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; true; true]) (@Eref VarOrder.T (36247%num))) (14731%num) (36252%num) false;
MuxNode (36252%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; true; true]) (@Eref VarOrder.T (36247%num))) (14733%num) (36253%num) false;
MuxNode (36253%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; true; true]) (@Eref VarOrder.T (36247%num))) (14735%num) (36254%num) false;
MuxNode (36254%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; true; false; true]) (@Eref VarOrder.T (36247%num))) (14737%num) (36255%num) false;
MuxNode (36255%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; true; false; true]) (@Eref VarOrder.T (36247%num))) (14739%num) (36256%num) false;
MuxNode (36256%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; true; false; true]) (@Eref VarOrder.T (36247%num))) (14741%num) (36257%num) false;
MuxNode (36257%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; true; false; true]) (@Eref VarOrder.T (36247%num))) (14743%num) (36258%num) false;
MuxNode (36258%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; true; false; false; true]) (@Eref VarOrder.T (36247%num))) (14745%num) (36259%num) false;
MuxNode (36259%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; true; false; false; true]) (@Eref VarOrder.T (36247%num))) (14747%num) (36260%num) false;
MuxNode (36260%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: true; false; false; false; true]) (@Eref VarOrder.T (36247%num))) (14749%num) (36261%num) false;
MuxNode (36261%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 5) [:: false; false; false; false; true]) (@Eref VarOrder.T (36247%num))) (14751%num) (36262%num) false;
MuxNode (36262%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; true; true]) (@Eref VarOrder.T (36247%num))) (14753%num) (36263%num) false;
MuxNode (36263%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; true; true]) (@Eref VarOrder.T (36247%num))) (14755%num) (36264%num) false;
MuxNode (36264%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; true; true]) (@Eref VarOrder.T (36247%num))) (14757%num) (36265%num) false;
MuxNode (36265%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; true; true]) (@Eref VarOrder.T (36247%num))) (14759%num) (36266%num) false;
MuxNode (36266%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; true; false; true]) (@Eref VarOrder.T (36247%num))) (14761%num) (36267%num) false;
MuxNode (36267%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; true; false; true]) (@Eref VarOrder.T (36247%num))) (14763%num) (36268%num) false;
MuxNode (36268%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: true; false; false; true]) (@Eref VarOrder.T (36247%num))) (14765%num) (36269%num) false;
MuxNode (36269%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]) (@Eref VarOrder.T (36247%num))) (14767%num) (36270%num) false;
MuxNode (36270%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; true; true]) (@Eref VarOrder.T (36247%num))) (14769%num) (36271%num) false;
MuxNode (36271%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; true; true]) (@Eref VarOrder.T (36247%num))) (14771%num) (36272%num) false;
MuxNode (36272%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: true; false; true]) (@Eref VarOrder.T (36247%num))) (14773%num) (36273%num) false;
MuxNode (36273%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; true]) (@Eref VarOrder.T (36247%num))) (14775%num) (36274%num) false;
MuxNode (36274%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (36247%num))) (14777%num) (36275%num) true;
RefNode (14777%num) (9758%num)].
Definition reference_add_operand3_positions : seq nat := [::31249;28737;28736;28735;28734;28733;28732;28731;28730;28729;28728;28727;28726;28725;28724;28723;28722;28721;28720;28719;28718;28717;28716;28715;28714;28713;28712;28711;28710;28709;24396].
Lemma reference_add_operand3_actual_ast : map edge_statement reference_add_operand3_edges =
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_add_operand3_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_operand3_connected : path_connected (33905%num) (9758%num) reference_add_operand3_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem reference_add_operand3_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) reference_add_operand3_edges ->
 Store.acc (33905%num) store = DAC.fit (Fuint 64) (Store.acc (9758%num) store).
Proof.
 move=> Ready. exact (selected_path_value choices phase path te store _ _ (9758%num) Ready reference_add_operand3_connected).
Qed.
Print Assumptions reference_add_operand3_path_value.
