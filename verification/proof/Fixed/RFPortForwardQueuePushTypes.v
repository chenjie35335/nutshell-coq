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
Module RFPortForwardQueuePushTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (2921%num); (3349%num); (857%num); (692%num); (527%num); (362%num); (2913%num);
 (3345%num); (845%num); (680%num); (515%num); (350%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_101764; lo_module_0_stmt_101984; lo_module_0_stmt_100589; lo_module_0_stmt_99881; lo_module_0_stmt_100092; lo_module_0_stmt_100093; lo_module_0_stmt_100328;
 lo_module_0_stmt_100590; lo_module_0_stmt_100825; lo_module_0_stmt_101047; lo_module_0_stmt_101819; lo_module_0_stmt_102039; lo_module_0_stmt_100094; lo_module_0_stmt_100329;
 lo_module_0_stmt_100591; lo_module_0_stmt_100826; lo_module_0_stmt_101048; lo_module_0_stmt_101874; lo_module_0_stmt_102094; lo_module_0_stmt_100095; lo_module_0_stmt_100330;
 lo_module_0_stmt_100592; lo_module_0_stmt_100827; lo_module_0_stmt_101049; lo_module_0_stmt_101929; lo_module_0_stmt_102149; lo_module_0_stmt_100096; lo_module_0_stmt_100331;
 lo_module_0_stmt_100593; lo_module_0_stmt_100828; lo_module_0_stmt_101050; lo_module_0_stmt_101768; lo_module_0_stmt_101988; lo_module_0_stmt_100609; lo_module_0_stmt_99885;
 lo_module_0_stmt_100112; lo_module_0_stmt_100113; lo_module_0_stmt_100344; lo_module_0_stmt_100610; lo_module_0_stmt_100841; lo_module_0_stmt_101063; lo_module_0_stmt_101823;
 lo_module_0_stmt_102043; lo_module_0_stmt_100114; lo_module_0_stmt_100345; lo_module_0_stmt_100611; lo_module_0_stmt_100842; lo_module_0_stmt_101064; lo_module_0_stmt_101878;
 lo_module_0_stmt_102098; lo_module_0_stmt_100115; lo_module_0_stmt_100346; lo_module_0_stmt_100612; lo_module_0_stmt_100843; lo_module_0_stmt_101065; lo_module_0_stmt_101933;
 lo_module_0_stmt_102153; lo_module_0_stmt_100116; lo_module_0_stmt_100347; lo_module_0_stmt_100613; lo_module_0_stmt_100844; lo_module_0_stmt_101066].
Definition positions : seq nat := [::
 101764; 101984; 100589; 99881; 100092; 100093; 100328;
 100590; 100825; 101047; 101819; 102039; 100094; 100329;
 100591; 100826; 101048; 101874; 102094; 100095; 100330;
 100592; 100827; 101049; 101929; 102149; 100096; 100331;
 100593; 100828; 101050; 101768; 101988; 100609; 99885;
 100112; 100113; 100344; 100610; 100841; 101063; 101823;
 102043; 100114; 100345; 100611; 100842; 101064; 101878;
 102098; 100115; 100346; 100612; 100843; 101065; 101933;
 102153; 100116; 100347; 100613; 100844; 101066].
Definition required : seq (VarOrder.T * nat) := [::
 ((856%num),1); ((855%num),1); ((2289%num),1); ((2576%num),1); ((2920%num),1); ((2575%num),1); ((3065%num),1);
 ((3253%num),1); ((3254%num),1); ((3349%num),1); ((2921%num),1); ((857%num),1); ((691%num),1); ((690%num),1);
 ((2288%num),1); ((2574%num),1); ((2573%num),1); ((3064%num),1); ((692%num),1); ((526%num),1); ((525%num),1);
 ((2287%num),1); ((2572%num),1); ((2571%num),1); ((3063%num),1); ((527%num),1); ((361%num),1); ((360%num),1);
 ((2286%num),1); ((2570%num),1); ((2569%num),1); ((3062%num),1); ((362%num),1); ((844%num),5); ((843%num),5);
 ((2273%num),5); ((2544%num),5); ((2912%num),5); ((2543%num),5); ((3049%num),5); ((3245%num),5); ((3246%num),5);
 ((3345%num),5); ((2913%num),5); ((845%num),5); ((679%num),5); ((678%num),5); ((2272%num),5); ((2542%num),5);
 ((2541%num),5); ((3048%num),5); ((680%num),5); ((514%num),5); ((513%num),5); ((2271%num),5); ((2540%num),5);
 ((2539%num),5); ((3047%num),5); ((515%num),5); ((349%num),5); ((348%num),5); ((2270%num),5); ((2538%num),5);
 ((2537%num),5); ((3046%num),5); ((350%num),5)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
End RFPortForwardQueuePushTypes.
