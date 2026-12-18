From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel TypeFlowCertificates.
From NutUpdated Require Import UpdatedStatic CheckerRows CheckerSnapshot.
Module MemoryDataQueueDataTypes.
Import CheckerRows.CheckerRows.
(* TypeFlowCertificates checks the original type_of_fexpr transfer
   function. It follows the register file and store decode muxes. *)
Definition positions := [::
 26409; 26410; 26411; 26412; 26413; 26414; 26415; 26416; 26417; 26418; 26419; 26420;
 26421; 26422; 26423; 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431; 26432;
 26433; 26434; 26435; 26436; 26437; 26438; 26439; 26440; 52030; 52031; 52032; 52033;
 52034; 52035; 52036; 52037; 52038; 52039; 52040; 52041; 52042; 52043; 52044; 52045;
 52046; 52047; 52048; 52049; 52050; 52051; 52052; 52053; 52054; 52055; 52056; 52057;
 52058; 52059; 52060; 52061; 52062; 52023; 52025; 52027; 52029; 52063; 32449; 32450;
 32451; 32452; 32453; 32454; 32455; 32456; 32457; 32458; 32459; 32460; 32461; 32462;
 32463; 32464; 32465; 32466; 32467; 32468; 32469; 32470; 32471; 32472; 32473; 32474;
 32475; 32476; 32477; 32478; 32479; 32480; 51177; 51170; 51172; 51174; 51176; 51178;
 48041; 48042; 48043; 48044; 48045; 48046; 48047; 48048; 48049; 48050; 48051; 48052;
 48053; 48054; 48055; 48056; 48057; 48058; 48059; 48060; 48061; 48062; 48063; 48064;
 48065; 48066; 48067; 48068; 48069; 48070; 48071; 48072; 48073; 48034; 48036; 48038;
 48040; 48074; 47126; 47119; 47121; 47123; 47125; 47127; 45201; 45194; 45196; 45198;
 45200; 45202; 41708; 41701; 41703; 41705; 41707; 41709; 41355; 41348; 41350; 41352;
 41354; 41356; 40998; 40991; 40993; 40995; 40997; 40999; 41029; 41030; 41383; 41736;
 45229; 47155; 48103; 51206; 52092].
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
