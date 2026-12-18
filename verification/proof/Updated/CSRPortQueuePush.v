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
From NutUpdated Require Import CSRPortQueueBanks CSRPortQueueRead CSRPortQueuePushTypes.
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
Definition positions (b:bank) := match b with | (Instruction,A)=>[::100873;100651;100377;100376;100154;99880;99879;99824] | (Instruction,B)=>[::100874;100652;100378;100376;100155;99881;99879;99824] | (Instruction,D)=>[::100875;100653;100379;100376;100156;99882;99879;99824] | (Instruction,E)=>[::100876;100654;100380;100376;100157;99883;99879;99824] | (Op,A)=>[::101041;100819;100587;100586;100322;100090;100089;99866] | (Op,B)=>[::101042;100820;100588;100586;100323;100091;100089;99866] | (Op,D)=>[::101043;100821;100589;100586;100324;100092;100089;99866] | (Op,E)=>[::101044;100822;100590;100586;100325;100093;100089;99866] | (FunctionalUnit,A)=>[::101037;100815;100582;100581;100318;100085;100084;99865] | (FunctionalUnit,B)=>[::101038;100816;100583;100581;100319;100086;100084;99865] | (FunctionalUnit,D)=>[::101039;100817;100584;100581;100320;100087;100084;99865] | (FunctionalUnit,E)=>[::101040;100818;100585;100581;100321;100088;100084;99865] | (Immediate,A)=>[::101089;100867;100647;100646;100370;100150;100149;99878] | (Immediate,B)=>[::101090;100868;100648;100646;100371;100151;100149;99878] | (Immediate,D)=>[::101091;100869;100649;100646;100372;100152;100149;99878] | (Immediate,E)=>[::101092;100870;100650;100646;100373;100153;100149;99878] | (SrcKind,A)=>[::101033;100811;100577;100576;100314;100080;100079;99864] | (SrcKind,B)=>[::101034;100812;100578;100576;100315;100081;100079;99864] | (SrcKind,D)=>[::101035;100813;100579;100576;100316;100082;100079;99864] | (SrcKind,E)=>[::101036;100814;100580;100576;100317;100083;100079;99864] | (RfSrc,A)=>[::101049;100827;100597;100596;100330;100100;100099;99868] | (RfSrc,B)=>[::101050;100828;100598;100596;100331;100101;100099;99868] | (RfSrc,D)=>[::101051;100829;100599;100596;100332;100102;100099;99868] | (RfSrc,E)=>[::101052;100830;100600;100596;100333;100103;100099;99868] end.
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
