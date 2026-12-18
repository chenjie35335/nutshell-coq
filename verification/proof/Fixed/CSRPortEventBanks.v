From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
Module CSRPortEventBanks.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportNodes.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
(* Synchronous and interrupt flags carried from issue to execution.
   Load and store misalignment come directly from the LSU. *)
Inductive bank:=F76000 | F76001 | F76002 | F76003 | F76004 | F76005 | F76006 | F76007 | F76008 | F76009 | F76010 | F76011 | F76012 | F76013 | F76014 | F76015 | F76016 | F76017 | F76018 | F76019 | F76020 | F76023 | F76026 | F76027 | F76028 | F76029.
Definition clock (_:bank):=1298%num.
Definition reg b:= match b with
 F76000=>7612%num | F76001=>7614%num | F76002=>7616%num | F76003=>7618%num | F76004=>7620%num | F76005=>7622%num | F76006=>7624%num | F76007=>7626%num | F76008=>7628%num | F76009=>7630%num | F76010=>7632%num | F76011=>7634%num | F76012=>7636%num | F76013=>7638%num | F76014=>7640%num | F76015=>7642%num | F76016=>7644%num | F76017=>7646%num | F76018=>7648%num | F76019=>7650%num | F76020=>7652%num | F76023=>7656%num | F76026=>7660%num | F76027=>7662%num | F76028=>7664%num | F76029=>7666%num end.
Definition data b:= match b with
 F76000=>7611%num | F76001=>7613%num | F76002=>7615%num | F76003=>7617%num | F76004=>7619%num | F76005=>7621%num | F76006=>7623%num | F76007=>7625%num | F76008=>7627%num | F76009=>7629%num | F76010=>7631%num | F76011=>7633%num | F76012=>7635%num | F76013=>7637%num | F76014=>7639%num | F76015=>7641%num | F76016=>7643%num | F76017=>7645%num | F76018=>7647%num | F76019=>7649%num | F76020=>7651%num | F76023=>7655%num | F76026=>7659%num | F76027=>7661%num | F76028=>7663%num | F76029=>7665%num end.
Definition source b:= match b with
 F76000=>8945%num | F76001=>8946%num | F76002=>8947%num | F76003=>8948%num | F76004=>8949%num | F76005=>8950%num | F76006=>8951%num | F76007=>8952%num | F76008=>8953%num | F76009=>8954%num | F76010=>8955%num | F76011=>8956%num | F76012=>8957%num | F76013=>8958%num | F76014=>8959%num | F76015=>8960%num | F76016=>8961%num | F76017=>8962%num | F76018=>8963%num | F76019=>8964%num | F76020=>8965%num | F76023=>8967%num | F76026=>8969%num | F76027=>8970%num | F76028=>8971%num | F76029=>8972%num end.
Definition dest b:= match b with
 F76000=>76000%num | F76001=>76001%num | F76002=>76002%num | F76003=>76003%num | F76004=>76004%num | F76005=>76005%num | F76006=>76006%num | F76007=>76007%num | F76008=>76008%num | F76009=>76009%num | F76010=>76010%num | F76011=>76011%num | F76012=>76012%num | F76013=>76013%num | F76014=>76014%num | F76015=>76015%num | F76016=>76016%num | F76017=>76017%num | F76018=>76018%num | F76019=>76019%num | F76020=>76020%num | F76023=>76023%num | F76026=>76026%num | F76027=>76027%num | F76028=>76028%num | F76029=>76029%num end.
Definition decl b:= match b with
 F76000=>93404 | F76001=>93403 | F76002=>93402 | F76003=>93401 | F76004=>93400 | F76005=>93399 | F76006=>93398 | F76007=>93397 | F76008=>93396 | F76009=>93395 | F76010=>93394 | F76011=>93393 | F76012=>93392 | F76013=>93391 | F76014=>93390 | F76015=>93389 | F76016=>93388 | F76017=>93387 | F76018=>93386 | F76019=>93385 | F76020=>93384 | F76023=>93382 | F76026=>93380 | F76027=>93379 | F76028=>93378 | F76029=>93377 end.
Definition drive b:= match b with
 F76000=>94532 | F76001=>94531 | F76002=>94530 | F76003=>94529 | F76004=>94528 | F76005=>94527 | F76006=>94526 | F76007=>94525 | F76008=>94524 | F76009=>94523 | F76010=>94522 | F76011=>94521 | F76012=>94520 | F76013=>94519 | F76014=>94518 | F76015=>94517 | F76016=>94516 | F76017=>94515 | F76018=>94514 | F76019=>94513 | F76020=>94512 | F76023=>94510 | F76026=>94508 | F76027=>94507 | F76028=>94506 | F76029=>94505 end.
Definition width b:= match b with
 F76000=>1 | F76001=>1 | F76002=>1 | F76003=>1 | F76004=>1 | F76005=>1 | F76006=>1 | F76007=>1 | F76008=>1 | F76009=>1 | F76010=>1 | F76011=>1 | F76012=>1 | F76013=>1 | F76014=>1 | F76015=>1 | F76016=>1 | F76017=>1 | F76018=>1 | F76019=>1 | F76020=>1 | F76023=>1 | F76026=>1 | F76027=>1 | F76028=>1 | F76029=>1 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b := ref (data b).
Definition banks:=[::F76000;F76001;F76002;F76003;F76004;F76005;F76006;F76007;F76008;F76009;F76010;F76011;F76012;F76013;F76014;F76015;F76016;F76017;F76018;F76019;F76020;F76023;F76026;F76027;F76028;F76029].
Lemma listed b:List.In b banks.
Proof. destruct b.
 - do 0 right;by left.
 - do 1 right;by left.
 - do 2 right;by left.
 - do 3 right;by left.
 - do 4 right;by left.
 - do 5 right;by left.
 - do 6 right;by left.
 - do 7 right;by left.
 - do 8 right;by left.
 - do 9 right;by left.
 - do 10 right;by left.
 - do 11 right;by left.
 - do 12 right;by left.
 - do 13 right;by left.
 - do 14 right;by left.
 - do 15 right;by left.
 - do 16 right;by left.
 - do 17 right;by left.
 - do 18 right;by left.
 - do 19 right;by left.
 - do 20 right;by left.
 - do 21 right;by left.
 - do 22 right;by left.
 - do 23 right;by left.
 - do 24 right;by left.
 - do 25 right;by left.
Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (G.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (G.reg_outside (reg b)) (take (decl b) ss) &&
 (all (G.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (G.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (C.value (body b) (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 have Free : F.invalid_free (body b)=true by destruct b.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma direct b : body b=ref (data b) ->
 Store.acc (reg b) (C.next_registers (view_state v)) = C.fit (Fuint (width b)) (Store.acc (data b) (lane_store v)).
Proof. move=> D. by rewrite next D /ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref. Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
Theorem transfer {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) b {p j st} (u:edge_view choices p states j st) : body b=ref (data b) ->
 Store.acc (reg b) (lane_store u)=C.fit (Fuint (width b)) (Store.acc (data b) (lane_store v)).
Proof. move=> D. by rewrite (carry u b _ (view_root v)) (direct v b D). Qed.
End CSRPortEventBanks.
