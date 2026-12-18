From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring CheckerRoutes
 MemoryDataSizes MemoryDataBypass.
Module MemoryDataQueueDataMask.
Import CheckerRows.CheckerRows.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Module D:=MemoryDataSizes.MemoryDataSizes.
Definition width (a b:bool) := if b then (if a then 64 else 32) else (if a then 16 else 8).
Definition mask n := ones n ++ zeros (64 - n).
Definition input a b := [::(10684%num,(Fuint 7,D.encoded a b))].
Definition positions := [::
 41008; 41009; 41010; 41011; 41012; 41013; 41014; 41015; 41365;
 41366; 41367; 41368; 41369; 41370; 41371; 41372; 41718; 41719;
 41720; 41721; 41722; 41723; 41724; 41725; 45211; 45212; 45213;
 45214; 45215; 45216; 45217; 45218; 47136; 47137; 47138; 47139;
 47140; 47141; 47142; 47143; 48051; 48052; 48053; 48054; 48055;
 48056; 48057; 48058; 51187; 51188; 51189; 51190; 51191; 51192;
 51193; 51194; 52040; 52041; 52042; 52043; 52044; 52045; 52046;
 52047; 91748; 91749; 91750; 91751; 91752; 91753; 91754; 91755].
Definition targets := [::
 (52624%num,64); (53333%num,64); (56338%num,32); (57090%num,32);
 (58860%num,64); (62151%num,32); (62414%num,16); (62673%num,8)].
Definition nodes := select positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma masks a b : let result := V.run_value_flow (input a b) nodes in
 all (fun p=>VT.check_typed_value_target p.1 (Fuint 64) (mask p.2) result)
 ((10678%num,width a b)::targets).
Proof. destruct a,b; vm_compute; reflexivity. Qed.
Lemma width_wire : check_wire S.table S.base 10684%num 7.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma reference_width a b : D.selected D.st s = Some (D.tag a b) ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 10684%num s = D.encoded a b.
Proof.
 move=> Dec Valid. have M:List.In route_store_width routes.
 { rewrite MemoryDataBypass.MemoryDataBypass.routes_include. apply List.in_or_app. right. by left. }
 have [_ Src] := routed_operands snap _ (N.all_list_member _ _ _ _ all_routes_checked M).
 change (Store.acc 10684%num s = C.fit (Fuint 7) (Store.acc 13836%num s)) in Src.
 rewrite Src (D.store snap a b Dec Valid). by destruct a,b.
Qed.
Lemma value a b id n : Store.acc 10684%num s = D.encoded a b ->
 List.In (id,n) ((10678%num,width a b)::targets) ->
 TE.vtyp id te = Fuint 64 /\ Store.acc id s = mask n.
Proof.
 move=> W M.
 apply (VT.checked_typed_value_target_sound (input a b) nodes id (Fuint 64) (mask n)
   choices phase [::] te s).
 - constructor; first exact (conj (wire snap _ _ width_wire) W). constructor.
 - apply List.Forall_forall. move=> st H. have Tag:=N.all_list_member _ _ _ _ tags H.
   have P:=member st H. destruct st; try discriminate Tag. exact (S.nodes snap _ _ P).
 - exact (N.all_list_member _ _ _ _ (masks a b) M).
Qed.
End Runtime.
End MemoryDataQueueDataMask.
