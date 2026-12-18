From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import PCPortQueue.
From NutUpdated Require Import RFPortForwardQueueBanks RFPortForwardQueueRead RFPortForwardQueuePushTypes.
Module RFPortForwardQueuePush.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueueBanks.RFPortForwardQueueBanks.
Definition incoming (b:bank) := match b with | (Kind1,A)=>2289%num | (Kind1,B)=>2288%num | (Kind1,D)=>2287%num | (Kind1,E)=>2286%num | (Src1,A)=>2273%num | (Src1,B)=>2272%num | (Src1,D)=>2271%num | (Src1,E)=>2270%num end.
Definition both (b:bank) := match b with | (Kind1,A)=>2576%num | (Kind1,B)=>2574%num | (Kind1,D)=>2572%num | (Kind1,E)=>2570%num | (Src1,A)=>2544%num | (Src1,B)=>2542%num | (Src1,D)=>2540%num | (Src1,E)=>2538%num end.
Definition dual (b:bank) := match b with | (Kind1,A)=>2920%num | (Kind1,B)=>2920%num | (Kind1,D)=>2920%num | (Kind1,E)=>2920%num | (Src1,A)=>2912%num | (Src1,B)=>2912%num | (Src1,D)=>2912%num | (Src1,E)=>2912%num end.
Definition first (b:bank) := match b with | (Kind1,A)=>2575%num | (Kind1,B)=>2573%num | (Kind1,D)=>2571%num | (Kind1,E)=>2569%num | (Src1,A)=>2543%num | (Src1,B)=>2541%num | (Src1,D)=>2539%num | (Src1,E)=>2537%num end.
Definition pick (b:bank) := match b with | (Kind1,A)=>3065%num | (Kind1,B)=>3064%num | (Kind1,D)=>3063%num | (Kind1,E)=>3062%num | (Src1,A)=>3049%num | (Src1,B)=>3048%num | (Src1,D)=>3047%num | (Src1,E)=>3046%num end.
Definition source z := match z with | Kind1=>(3253%num) | Src1=>(3245%num) end.
Definition mux z := match z with | Kind1=>(3254%num) | Src1=>(3246%num) end.
Definition inputA z := match z with | Kind1=>(3349%num) | Src1=>(3345%num) end.
Definition inputB z := match z with | Kind1=>(2921%num) | Src1=>(2913%num) end.
Definition positions (b:bank) := match b with | (Kind1,A)=>[::101029;100807;100572;100571;100310;100075;100074;99863] | (Kind1,B)=>[::101030;100808;100573;100571;100311;100076;100074;99863] | (Kind1,D)=>[::101031;100809;100574;100571;100312;100077;100074;99863] | (Kind1,E)=>[::101032;100810;100575;100571;100313;100078;100074;99863] | (Src1,A)=>[::101045;100823;100592;100591;100326;100095;100094;99867] | (Src1,B)=>[::101046;100824;100593;100591;100327;100096;100094;99867] | (Src1,D)=>[::101047;100825;100594;100591;100328;100097;100094;99867] | (Src1,E)=>[::101048;100826;100595;100591;100329;100098;100094;99867] end.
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
Lemma needs : all (fun b=> all (fun i=> (i,width b) \in RFPortForwardQueuePushTypes.RFPortForwardQueuePushTypes.required) (ids b)) banks.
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
 move=> H. exact (RFPortForwardQueuePushTypes.RFPortForwardQueuePushTypes.widths snap i (width b)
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
End RFPortForwardQueuePush.
