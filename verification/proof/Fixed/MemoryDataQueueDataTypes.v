From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot.
Module MemoryDataQueueDataTypes.
Import CheckerRows.CheckerRows.
(* TypeFlowCertificates checks the original type_of_fexpr transfer
   function. It follows the register file and store decode muxes. *)
Definition positions := [::
 26415; 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423; 26424; 26425; 26426;
 26427; 26428; 26429; 26430; 26431; 26432; 26433; 26434; 26435; 26436; 26437; 26438;
 26439; 26440; 26441; 26442; 26443; 26444; 26445; 26446; 52048; 52049; 52050; 52051;
 52052; 52053; 52054; 52055; 52056; 52057; 52058; 52059; 52060; 52061; 52062; 52063;
 52064; 52065; 52066; 52067; 52068; 52069; 52070; 52071; 52072; 52073; 52074; 52075;
 52076; 52077; 52078; 52079; 52080; 52041; 52043; 52045; 52047; 52081; 32455; 32456;
 32457; 32458; 32459; 32460; 32461; 32462; 32463; 32464; 32465; 32466; 32467; 32468;
 32469; 32470; 32471; 32472; 32473; 32474; 32475; 32476; 32477; 32478; 32479; 32480;
 32481; 32482; 32483; 32484; 32485; 32486; 51195; 51188; 51190; 51192; 51194; 51196;
 48059; 48060; 48061; 48062; 48063; 48064; 48065; 48066; 48067; 48068; 48069; 48070;
 48071; 48072; 48073; 48074; 48075; 48076; 48077; 48078; 48079; 48080; 48081; 48082;
 48083; 48084; 48085; 48086; 48087; 48088; 48089; 48090; 48091; 48052; 48054; 48056;
 48058; 48092; 47144; 47137; 47139; 47141; 47143; 47145; 45219; 45212; 45214; 45216;
 45218; 45220; 41726; 41719; 41721; 41723; 41725; 41727; 41373; 41366; 41368; 41370;
 41372; 41374; 41016; 41009; 41011; 41013; 41015; 41017; 41047; 41048; 41401; 41754;
 45247; 47173; 48121; 51224; 52110].
Definition registers : seq VarOrder.T := [::
 11538%num; 11540%num; 11542%num; 11544%num; 11546%num; 11548%num; 11550%num; 11552%num;
 11554%num; 11556%num; 11558%num; 11560%num; 11562%num; 11564%num; 11566%num; 11568%num;
 11570%num; 11572%num; 11574%num; 11576%num; 11578%num; 11580%num; 11582%num; 11584%num;
 11586%num; 11588%num; 11590%num; 11592%num; 11594%num; 11596%num; 11598%num; 11600%num].
Definition targets : seq VarOrder.T := [::
 52626%num; 52625%num; 52572%num; 19179%num; 50550%num; 53334%num; 53285%num; 52571%num;
 56340%num; 56339%num; 56286%num; 53284%num; 57091%num; 57043%num; 56285%num; 58861%num;
 58814%num; 57042%num; 62152%num; 62105%num; 58813%num; 62415%num; 62368%num; 62104%num;
 62674%num; 62630%num; 62367%num; 19178%num].
Definition fields := map (fun v=>(v,Fuint 64)) registers.
Definition nodes := map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma wires : let a:=S.table in let b:=S.base in all (fun i=>check_wire a b i 64) registers.
Proof. vm_compute. reflexivity. Qed.
Lemma checked : check_type_targets targets (Fuint 64)
 (propagate_node_types nodes (frontier_type_table fields)) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp positions.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Theorem typed : forall id, List.In id targets -> TE.vtyp id te = Fuint 64.
Proof.
 apply (checked_type_targets_sound fields nodes targets (Fuint 64) te); last exact checked.
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i 64 (N.all_list_member _ _ _ _ wires M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ tags H.
   have Present:=member st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
End MemoryDataQueueDataTypes.
