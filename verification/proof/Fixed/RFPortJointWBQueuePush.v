From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import RFPortJointWBQueueBanks RFPortJointWBQueueRead RFPortJointWBQueuePushTypes.
Module RFPortJointWBQueuePush.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 RFPortJointWBQueueRead.RFPortJointWBQueueRead RFPortJointWBQueueBanks.RFPortJointWBQueueBanks.
Definition incoming (b:bank) := match b with | (WriteEnable,A)=>2265%num | (WriteEnable,B)=>2264%num | (WriteEnable,D)=>2263%num | (WriteEnable,E)=>2262%num | (WriteDest,A)=>2261%num | (WriteDest,B)=>2260%num | (WriteDest,D)=>2259%num | (WriteDest,E)=>2258%num end.
Definition both (b:bank) := match b with | (WriteEnable,A)=>2528%num | (WriteEnable,B)=>2526%num | (WriteEnable,D)=>2524%num | (WriteEnable,E)=>2522%num | (WriteDest,A)=>2520%num | (WriteDest,B)=>2518%num | (WriteDest,D)=>2516%num | (WriteDest,E)=>2514%num end.
Definition dual (b:bank) := match b with | (WriteEnable,A)=>2908%num | (WriteEnable,B)=>2908%num | (WriteEnable,D)=>2908%num | (WriteEnable,E)=>2908%num | (WriteDest,A)=>2906%num | (WriteDest,B)=>2906%num | (WriteDest,D)=>2906%num | (WriteDest,E)=>2906%num end.
Definition first (b:bank) := match b with | (WriteEnable,A)=>2527%num | (WriteEnable,B)=>2525%num | (WriteEnable,D)=>2523%num | (WriteEnable,E)=>2521%num | (WriteDest,A)=>2519%num | (WriteDest,B)=>2517%num | (WriteDest,D)=>2515%num | (WriteDest,E)=>2513%num end.
Definition pick (b:bank) := match b with | (WriteEnable,A)=>3041%num | (WriteEnable,B)=>3040%num | (WriteEnable,D)=>3039%num | (WriteEnable,E)=>3038%num | (WriteDest,A)=>3037%num | (WriteDest,B)=>3036%num | (WriteDest,D)=>3035%num | (WriteDest,E)=>3034%num end.
Definition source z := match z with | WriteEnable=>(3241%num) | WriteDest=>(3239%num) end.
Definition mux z := match z with | WriteEnable=>(3242%num) | WriteDest=>(3240%num) end.
Definition inputA z := match z with | WriteEnable=>(3343%num) | WriteDest=>(3342%num) end.
Definition inputB z := match z with | WriteEnable=>(2909%num) | WriteDest=>(2907%num) end.
Definition positions (b:bank) := match b with | (WriteEnable,A)=>[::101071;100849;100620;100619;100352;100123;100122;99887] | (WriteEnable,B)=>[::101072;100850;100621;100619;100353;100124;100122;99887] | (WriteEnable,D)=>[::101073;100851;100622;100619;100354;100125;100122;99887] | (WriteEnable,E)=>[::101074;100852;100623;100619;100355;100126;100122;99887] | (WriteDest,A)=>[::101075;100853;100625;100624;100356;100128;100127;99888] | (WriteDest,B)=>[::101076;100854;100626;100624;100357;100129;100127;99888] | (WriteDest,D)=>[::101077;100855;100627;100624;100358;100130;100127;99888] | (WriteDest,E)=>[::101078;100856;100628;100624;100359;100131;100127;99888] end.
Definition choice d c l r := @Snode VarOrder.T d (@Emux VarOrder.T c (ref l) (ref r)).
Definition statements (b:bank) :=
 [:: choice (data b) (ref 2225%num) (incoming b) (reg b);
     choice (incoming b) (ref 2450%num) (both b) (first b);
     choice (both b) (cond b.2 2890%num) (dual b) (first b);
     @Snode VarOrder.T (dual b) (ref (inputB b.1));
     choice (first b) (ref 3002%num) (pick b) (reg b);
     choice (pick b) (cond b.2 3223%num) (source b.1) (reg b);
     @Snode VarOrder.T (source b.1) (ref (mux b.1));
     choice (mux b.1) (ref 3334%num) (inputA b.1) (inputB b.1)].
Definition ids (b:bank) := [::initial b;data b;incoming b;both b;dual b;first b;pick b;
 source b.1;mux b.1;inputA b.1;inputB b.1;reg b].
Lemma locations b : CheckerWiring.select (positions b) = statements b.
Proof. destruct b as [z f]; destruct z,f; vm_compute; reflexivity. Qed.
Lemma bounds b : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions b).
Proof. destruct b as [z f]; destruct z,f; vm_compute; reflexivity. Qed.
Lemma needs : all (fun b=> all (fun i=> (i,width b) \in RFPortJointWBQueuePushTypes.RFPortJointWBQueuePushTypes.required) (ids b)) banks.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member b st : List.In st (statements b) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations b). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions b)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds b) M).
Qed.
Definition select_source f s te :=
 let a := if is_zero (Store.acc 3002%num s) then None
   else if is_zero (C.value (cond f 3223%num) s te) then None
   else Some (~~ is_zero (Store.acc 3334%num s)) in
 if is_zero (Store.acc 2225%num s) then None
 else if is_zero (Store.acc 2450%num s) then a
 else if is_zero (C.value (cond f 2890%num) s te) then a else Some false.
Definition fitted z t := C.fit (Fuint (bits_of z)) t.
Definition decoded z (port:bool) s := fitted z (Store.acc (if port then inputA z else inputB z) s).
Definition retained (b:bank) s := fitted b.1 (Store.acc (reg b) s).
Definition result (b:bank) s te := match select_source b.2 s te with
 | Some p => decoded b.1 p s | None => retained b s end.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma typed b i : List.In i (ids b) -> TE.vtyp i te = Fuint (width b).
Proof.
 move=> H. exact (RFPortJointWBQueuePushTypes.RFPortJointWBQueuePushTypes.widths snap i (width b)
 (N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ needs (listed b)) H)).
Qed.
Lemma choose b d c l r :
 List.In (choice d c l r) (statements b) ->
 F.invalid_free c = true -> TE.vtyp l te = Fuint (width b) -> TE.vtyp r te = Fuint (width b) ->
 Store.acc d s = C.fit (Fuint (width b)) (if is_zero (C.value c s te) then Store.acc r s else Store.acc l s).
Proof.
 move=> H Free U V. unfold choice,ref in H.
 have [_ X] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ _ H)) ltac:(cbn [F.invalid_free]; by rewrite Free).
 rewrite value_mux !value_ref in X. cbn [L.type_of_fexpr] in X.
 rewrite X U V ?Nat.max_id ?maxnn ?subnn ?zext0. by case: (is_zero _).
Qed.
Lemma alias b d l : List.In (@Snode VarOrder.T d (ref l)) (statements b) -> TE.vtyp l te = Fuint (width b) ->
 Store.acc d s = C.fit (Fuint (width b)) (Store.acc l s).
Proof.
 move=> H U. unfold ref in H.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ _ H)) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. by rewrite V U.
Qed.
Ltac typ b := apply (typed b); repeat (first [by left|right]).
Lemma advance b : Store.acc (data b) s = result b s te.
Proof.
 have E0 := choose b (data b) (ref 2225%num) (incoming b) (reg b) ltac:(by left) Logic.eq_refl ltac:(typ b) ltac:(typ b).
 have E1 := choose b (incoming b) (ref 2450%num) (both b) (first b) ltac:(do 1 right;by left) Logic.eq_refl ltac:(typ b) ltac:(typ b).
 have E2 := choose b (both b) (cond b.2 2890%num) (dual b) (first b) ltac:(do 2 right;by left) Logic.eq_refl ltac:(typ b) ltac:(typ b).
 have E3 := alias b (dual b) (inputB b.1) ltac:(do 3 right;by left) ltac:(typ b).
 have E4 := choose b (first b) (ref 3002%num) (pick b) (reg b) ltac:(do 4 right;by left) Logic.eq_refl ltac:(typ b) ltac:(typ b).
 have E5 := choose b (pick b) (cond b.2 3223%num) (source b.1) (reg b) ltac:(do 5 right;by left) Logic.eq_refl ltac:(typ b) ltac:(typ b).
 have E6 := alias b (source b.1) (mux b.1) ltac:(do 6 right;by left) ltac:(typ b).
 have E7 := choose b (mux b.1) (ref 3334%num) (inputA b.1) (inputB b.1) ltac:(do 7 right;by left) Logic.eq_refl ltac:(typ b) ltac:(typ b).
 rewrite E0 E1 E2 E3 E4 E5 E6 E7 /ref !value_ref.
 unfold result,select_source,decoded,retained,fitted,width.
 case:(is_zero (Store.acc 2225%num s)); first done.
 case:(is_zero (Store.acc 2450%num s)); last case:(is_zero (C.value (cond b.2 2890%num) s te)).
 all: try by rewrite !fitted_twice.
 all: case:(is_zero (Store.acc 3002%num s)); first by rewrite !fitted_twice.
 all: case:(is_zero (C.value (cond b.2 3223%num) s te)); first by rewrite !fitted_twice.
 all: case:(is_zero (Store.acc 3334%num s)); by rewrite !fitted_twice.
Qed.
End Runtime.
Print Assumptions advance.
End RFPortJointWBQueuePush.
