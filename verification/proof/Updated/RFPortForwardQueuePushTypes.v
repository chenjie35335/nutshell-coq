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
Module RFPortForwardQueuePushTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (2921%num); (3349%num); (857%num); (692%num); (527%num); (362%num); (2913%num);
 (3345%num); (845%num); (680%num); (515%num); (350%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_101746; lo_module_0_stmt_101966; lo_module_0_stmt_100571; lo_module_0_stmt_99863; lo_module_0_stmt_100074; lo_module_0_stmt_100075; lo_module_0_stmt_100310;
 lo_module_0_stmt_100572; lo_module_0_stmt_100807; lo_module_0_stmt_101029; lo_module_0_stmt_101801; lo_module_0_stmt_102021; lo_module_0_stmt_100076; lo_module_0_stmt_100311;
 lo_module_0_stmt_100573; lo_module_0_stmt_100808; lo_module_0_stmt_101030; lo_module_0_stmt_101856; lo_module_0_stmt_102076; lo_module_0_stmt_100077; lo_module_0_stmt_100312;
 lo_module_0_stmt_100574; lo_module_0_stmt_100809; lo_module_0_stmt_101031; lo_module_0_stmt_101911; lo_module_0_stmt_102131; lo_module_0_stmt_100078; lo_module_0_stmt_100313;
 lo_module_0_stmt_100575; lo_module_0_stmt_100810; lo_module_0_stmt_101032; lo_module_0_stmt_101750; lo_module_0_stmt_101970; lo_module_0_stmt_100591; lo_module_0_stmt_99867;
 lo_module_0_stmt_100094; lo_module_0_stmt_100095; lo_module_0_stmt_100326; lo_module_0_stmt_100592; lo_module_0_stmt_100823; lo_module_0_stmt_101045; lo_module_0_stmt_101805;
 lo_module_0_stmt_102025; lo_module_0_stmt_100096; lo_module_0_stmt_100327; lo_module_0_stmt_100593; lo_module_0_stmt_100824; lo_module_0_stmt_101046; lo_module_0_stmt_101860;
 lo_module_0_stmt_102080; lo_module_0_stmt_100097; lo_module_0_stmt_100328; lo_module_0_stmt_100594; lo_module_0_stmt_100825; lo_module_0_stmt_101047; lo_module_0_stmt_101915;
 lo_module_0_stmt_102135; lo_module_0_stmt_100098; lo_module_0_stmt_100329; lo_module_0_stmt_100595; lo_module_0_stmt_100826; lo_module_0_stmt_101048].
Definition positions : seq nat := [::
 101746; 101966; 100571; 99863; 100074; 100075; 100310;
 100572; 100807; 101029; 101801; 102021; 100076; 100311;
 100573; 100808; 101030; 101856; 102076; 100077; 100312;
 100574; 100809; 101031; 101911; 102131; 100078; 100313;
 100575; 100810; 101032; 101750; 101970; 100591; 99867;
 100094; 100095; 100326; 100592; 100823; 101045; 101805;
 102025; 100096; 100327; 100593; 100824; 101046; 101860;
 102080; 100097; 100328; 100594; 100825; 101047; 101915;
 102135; 100098; 100329; 100595; 100826; 101048].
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
