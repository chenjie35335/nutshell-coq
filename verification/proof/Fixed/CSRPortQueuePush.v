From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortQueueBanks CSRPortQueueRead CSRPortQueuePushTypes.
Module CSRPortQueuePush.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueueBanks.CSRPortQueueBanks.
Definition incoming (b:bank) := match b with | (Instruction,A)=>2445%num | (Instruction,B)=>2444%num | (Instruction,D)=>2443%num | (Instruction,E)=>2442%num | (Op,A)=>2277%num | (Op,B)=>2276%num | (Op,D)=>2275%num | (Op,E)=>2274%num | (FunctionalUnit,A)=>2281%num | (FunctionalUnit,B)=>2280%num | (FunctionalUnit,D)=>2279%num | (FunctionalUnit,E)=>2278%num | (Immediate,A)=>2229%num | (Immediate,B)=>2228%num | (Immediate,D)=>2227%num | (Immediate,E)=>2226%num | (SrcKind,A)=>2285%num | (SrcKind,B)=>2284%num | (SrcKind,D)=>2283%num | (SrcKind,E)=>2282%num | (RfSrc,A)=>2269%num | (RfSrc,B)=>2268%num | (RfSrc,D)=>2267%num | (RfSrc,E)=>2266%num end.
Definition both (b:bank) := match b with | (Instruction,A)=>2888%num | (Instruction,B)=>2886%num | (Instruction,D)=>2884%num | (Instruction,E)=>2882%num | (Op,A)=>2552%num | (Op,B)=>2550%num | (Op,D)=>2548%num | (Op,E)=>2546%num | (FunctionalUnit,A)=>2560%num | (FunctionalUnit,B)=>2558%num | (FunctionalUnit,D)=>2556%num | (FunctionalUnit,E)=>2554%num | (Immediate,A)=>2456%num | (Immediate,B)=>2454%num | (Immediate,D)=>2452%num | (Immediate,E)=>2449%num | (SrcKind,A)=>2568%num | (SrcKind,B)=>2566%num | (SrcKind,D)=>2564%num | (SrcKind,E)=>2562%num | (RfSrc,A)=>2536%num | (RfSrc,B)=>2534%num | (RfSrc,D)=>2532%num | (RfSrc,E)=>2530%num end.
Definition dual (b:bank) := match b with | (Instruction,A)=>2998%num | (Instruction,B)=>2998%num | (Instruction,D)=>2998%num | (Instruction,E)=>2998%num | (Op,A)=>2914%num | (Op,B)=>2914%num | (Op,D)=>2914%num | (Op,E)=>2914%num | (FunctionalUnit,A)=>2916%num | (FunctionalUnit,B)=>2916%num | (FunctionalUnit,D)=>2916%num | (FunctionalUnit,E)=>2916%num | (Immediate,A)=>2889%num | (Immediate,B)=>2889%num | (Immediate,D)=>2889%num | (Immediate,E)=>2889%num | (SrcKind,A)=>2918%num | (SrcKind,B)=>2918%num | (SrcKind,D)=>2918%num | (SrcKind,E)=>2918%num | (RfSrc,A)=>2910%num | (RfSrc,B)=>2910%num | (RfSrc,D)=>2910%num | (RfSrc,E)=>2910%num end.
Definition first (b:bank) := match b with | (Instruction,A)=>2887%num | (Instruction,B)=>2885%num | (Instruction,D)=>2883%num | (Instruction,E)=>2881%num | (Op,A)=>2551%num | (Op,B)=>2549%num | (Op,D)=>2547%num | (Op,E)=>2545%num | (FunctionalUnit,A)=>2559%num | (FunctionalUnit,B)=>2557%num | (FunctionalUnit,D)=>2555%num | (FunctionalUnit,E)=>2553%num | (Immediate,A)=>2455%num | (Immediate,B)=>2453%num | (Immediate,D)=>2451%num | (Immediate,E)=>2448%num | (SrcKind,A)=>2567%num | (SrcKind,B)=>2565%num | (SrcKind,D)=>2563%num | (SrcKind,E)=>2561%num | (RfSrc,A)=>2535%num | (RfSrc,B)=>2533%num | (RfSrc,D)=>2531%num | (RfSrc,E)=>2529%num end.
Definition pick (b:bank) := match b with | (Instruction,A)=>3221%num | (Instruction,B)=>3220%num | (Instruction,D)=>3219%num | (Instruction,E)=>3218%num | (Op,A)=>3053%num | (Op,B)=>3052%num | (Op,D)=>3051%num | (Op,E)=>3050%num | (FunctionalUnit,A)=>3057%num | (FunctionalUnit,B)=>3056%num | (FunctionalUnit,D)=>3055%num | (FunctionalUnit,E)=>3054%num | (Immediate,A)=>3005%num | (Immediate,B)=>3004%num | (Immediate,D)=>3003%num | (Immediate,E)=>3001%num | (SrcKind,A)=>3061%num | (SrcKind,B)=>3060%num | (SrcKind,D)=>3059%num | (SrcKind,E)=>3058%num | (RfSrc,A)=>3045%num | (RfSrc,B)=>3044%num | (RfSrc,D)=>3043%num | (RfSrc,E)=>3042%num end.
Definition source z := match z with | Instruction=>(3331%num) | Op=>(3247%num) | FunctionalUnit=>(3249%num) | Immediate=>(3222%num) | SrcKind=>(3251%num) | RfSrc=>(3243%num) end.
Definition mux z := match z with | Instruction=>(3332%num) | Op=>(3248%num) | FunctionalUnit=>(3250%num) | Immediate=>(3224%num) | SrcKind=>(3252%num) | RfSrc=>(3244%num) end.
Definition inputA z := match z with | Instruction=>(3388%num) | Op=>(3346%num) | FunctionalUnit=>(3347%num) | Immediate=>(3333%num) | SrcKind=>(3348%num) | RfSrc=>(3344%num) end.
Definition inputB z := match z with | Instruction=>(2999%num) | Op=>(2915%num) | FunctionalUnit=>(2917%num) | Immediate=>(2891%num) | SrcKind=>(2919%num) | RfSrc=>(2911%num) end.
Definition positions (b:bank) := match b with | (Instruction,A)=>[::100891;100669;100395;100394;100172;99898;99897;99842] | (Instruction,B)=>[::100892;100670;100396;100394;100173;99899;99897;99842] | (Instruction,D)=>[::100893;100671;100397;100394;100174;99900;99897;99842] | (Instruction,E)=>[::100894;100672;100398;100394;100175;99901;99897;99842] | (Op,A)=>[::101059;100837;100605;100604;100340;100108;100107;99884] | (Op,B)=>[::101060;100838;100606;100604;100341;100109;100107;99884] | (Op,D)=>[::101061;100839;100607;100604;100342;100110;100107;99884] | (Op,E)=>[::101062;100840;100608;100604;100343;100111;100107;99884] | (FunctionalUnit,A)=>[::101055;100833;100600;100599;100336;100103;100102;99883] | (FunctionalUnit,B)=>[::101056;100834;100601;100599;100337;100104;100102;99883] | (FunctionalUnit,D)=>[::101057;100835;100602;100599;100338;100105;100102;99883] | (FunctionalUnit,E)=>[::101058;100836;100603;100599;100339;100106;100102;99883] | (Immediate,A)=>[::101107;100885;100665;100664;100388;100168;100167;99896] | (Immediate,B)=>[::101108;100886;100666;100664;100389;100169;100167;99896] | (Immediate,D)=>[::101109;100887;100667;100664;100390;100170;100167;99896] | (Immediate,E)=>[::101110;100888;100668;100664;100391;100171;100167;99896] | (SrcKind,A)=>[::101051;100829;100595;100594;100332;100098;100097;99882] | (SrcKind,B)=>[::101052;100830;100596;100594;100333;100099;100097;99882] | (SrcKind,D)=>[::101053;100831;100597;100594;100334;100100;100097;99882] | (SrcKind,E)=>[::101054;100832;100598;100594;100335;100101;100097;99882] | (RfSrc,A)=>[::101067;100845;100615;100614;100348;100118;100117;99886] | (RfSrc,B)=>[::101068;100846;100616;100614;100349;100119;100117;99886] | (RfSrc,D)=>[::101069;100847;100617;100614;100350;100120;100117;99886] | (RfSrc,E)=>[::101070;100848;100618;100614;100351;100121;100117;99886] end.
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
Lemma needs : all (fun b=> all (fun i=> (i,width b) \in CSRPortQueuePushTypes.CSRPortQueuePushTypes.required) (ids b)) banks.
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
 move=> H. exact (CSRPortQueuePushTypes.CSRPortQueuePushTypes.widths snap i (width b)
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
End CSRPortQueuePush.
