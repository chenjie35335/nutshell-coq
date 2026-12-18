From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations.
From NutFixed Require Import CSRTypePath CheckerSnapshot UpdatedStatic.
Module CSRPortCauseTypes.
Module P := CSRTypePath.CSRTypePath.
Export SharedCircuitAliases.ExportCircuit.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Export SharedCircuitAliases.ExportNodes.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module S := CheckerSnapshot.CheckerSnapshot.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11074%num); (11502%num); (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num);
 (11550%num); (11552%num); (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num);
 (11566%num); (11568%num); (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num);
 (11582%num); (11584%num); (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num);
 (11598%num); (11600%num)].
Definition regs : seq VarOrder.T := [::
 (13540%num); (13754%num); (31110%num); (41337%num)].
Definition type_slice : seq C.stmt := [::
 lo_module_0_stmt_26146; lo_module_0_stmt_26149; lo_module_0_stmt_30369; lo_module_0_stmt_32261; lo_module_0_stmt_32298; lo_module_0_stmt_32326; lo_module_0_stmt_32337; lo_module_0_stmt_32344;
 lo_module_0_stmt_32350; lo_module_0_stmt_32682; lo_module_0_stmt_37143; lo_module_0_stmt_37146; lo_module_0_stmt_37152; lo_module_0_stmt_37158; lo_module_0_stmt_74767; lo_module_0_stmt_74768;
 lo_module_0_stmt_74769; lo_module_0_stmt_74770; lo_module_0_stmt_54807; lo_module_0_stmt_74772; lo_module_0_stmt_74773; lo_module_0_stmt_74774; lo_module_0_stmt_55793; lo_module_0_stmt_28322;
 lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28338;
 lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372;
 lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411;
 lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426; lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466;
 lo_module_0_stmt_28480; lo_module_0_stmt_28484; lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519;
 lo_module_0_stmt_28524; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540;
 lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563; lo_module_0_stmt_28568;
 lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602;
 lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617;
 lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630;
 lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639;
 lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647;
 lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655;
 lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663;
 lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671;
 lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679;
 lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687;
 lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695;
 lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703;
 lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711;
 lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719;
 lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_55794;
 lo_module_0_stmt_55795; lo_module_0_stmt_55796; lo_module_0_stmt_74775; lo_module_0_stmt_74776; lo_module_0_stmt_74777; lo_module_0_stmt_74779; lo_module_0_stmt_74780; lo_module_0_stmt_74781;
 lo_module_0_stmt_57004; lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_74782; lo_module_0_stmt_74783; lo_module_0_stmt_74784; lo_module_0_stmt_74786; lo_module_0_stmt_74787;
 lo_module_0_stmt_74788; lo_module_0_stmt_57014; lo_module_0_stmt_74789; lo_module_0_stmt_74790; lo_module_0_stmt_74791; lo_module_0_stmt_74793; lo_module_0_stmt_74794; lo_module_0_stmt_74795;
 lo_module_0_stmt_58222; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421;
 lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429;
 lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437;
 lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445;
 lo_module_0_stmt_26446; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733;
 lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741;
 lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749;
 lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757;
 lo_module_0_stmt_28758; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_74796; lo_module_0_stmt_74797; lo_module_0_stmt_74798; lo_module_0_stmt_74800;
 lo_module_0_stmt_74801; lo_module_0_stmt_74802; lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_74803; lo_module_0_stmt_74804; lo_module_0_stmt_74805;
 lo_module_0_stmt_74757; lo_module_0_stmt_74758; lo_module_0_stmt_74759; lo_module_0_stmt_74761; lo_module_0_stmt_74760; lo_module_0_stmt_74762; lo_module_0_stmt_74763; lo_module_0_stmt_74764;
 lo_module_0_stmt_74806; lo_module_0_stmt_74807; lo_module_0_stmt_74808; lo_module_0_stmt_74809; lo_module_0_stmt_74810; lo_module_0_stmt_74811; lo_module_0_stmt_74812; lo_module_0_stmt_74813;
 lo_module_0_stmt_74814; lo_module_0_stmt_74815; lo_module_0_stmt_74816; lo_module_0_stmt_74817; lo_module_0_stmt_74818; lo_module_0_stmt_74819; lo_module_0_stmt_74820; lo_module_0_stmt_74821;
 lo_module_0_stmt_74822; lo_module_0_stmt_74823; lo_module_0_stmt_74824; lo_module_0_stmt_74825; lo_module_0_stmt_74826; lo_module_0_stmt_74827; lo_module_0_stmt_74828; lo_module_0_stmt_74829;
 lo_module_0_stmt_74830; lo_module_0_stmt_74831; lo_module_0_stmt_74832; lo_module_0_stmt_74833; lo_module_0_stmt_74834; lo_module_0_stmt_74835; lo_module_0_stmt_74836; lo_module_0_stmt_74837;
 lo_module_0_stmt_74838; lo_module_0_stmt_55115; lo_module_0_stmt_63619; lo_module_0_stmt_63620; lo_module_0_stmt_63621; lo_module_0_stmt_63622; lo_module_0_stmt_63623; lo_module_0_stmt_63624;
 lo_module_0_stmt_63626; lo_module_0_stmt_63627; lo_module_0_stmt_63628; lo_module_0_stmt_63629; lo_module_0_stmt_63630; lo_module_0_stmt_63631; lo_module_0_stmt_63633; lo_module_0_stmt_63634;
 lo_module_0_stmt_63635; lo_module_0_stmt_63636; lo_module_0_stmt_63637; lo_module_0_stmt_63638; lo_module_0_stmt_63640; lo_module_0_stmt_63641; lo_module_0_stmt_63642; lo_module_0_stmt_63643;
 lo_module_0_stmt_63644; lo_module_0_stmt_63645; lo_module_0_stmt_63647; lo_module_0_stmt_63648; lo_module_0_stmt_63649; lo_module_0_stmt_63650; lo_module_0_stmt_63651; lo_module_0_stmt_63652;
 lo_module_0_stmt_63608; lo_module_0_stmt_63609; lo_module_0_stmt_63610; lo_module_0_stmt_63612; lo_module_0_stmt_63611; lo_module_0_stmt_63613; lo_module_0_stmt_63614; lo_module_0_stmt_63615;
 lo_module_0_stmt_63653; lo_module_0_stmt_63654; lo_module_0_stmt_63655; lo_module_0_stmt_63656; lo_module_0_stmt_63657; lo_module_0_stmt_63658; lo_module_0_stmt_63659; lo_module_0_stmt_63660;
 lo_module_0_stmt_63661; lo_module_0_stmt_63662; lo_module_0_stmt_63663; lo_module_0_stmt_63664; lo_module_0_stmt_63665; lo_module_0_stmt_63666; lo_module_0_stmt_63667; lo_module_0_stmt_63668;
 lo_module_0_stmt_63669; lo_module_0_stmt_63670; lo_module_0_stmt_63671; lo_module_0_stmt_63672; lo_module_0_stmt_63673; lo_module_0_stmt_63674; lo_module_0_stmt_63675; lo_module_0_stmt_63676;
 lo_module_0_stmt_63677; lo_module_0_stmt_63678; lo_module_0_stmt_63679; lo_module_0_stmt_63680; lo_module_0_stmt_63681; lo_module_0_stmt_63682; lo_module_0_stmt_63683; lo_module_0_stmt_63684;
 lo_module_0_stmt_63685; lo_module_0_stmt_63686; lo_module_0_stmt_63687; lo_module_0_stmt_63688; lo_module_0_stmt_63689].
Definition positions : seq nat := [::
 26146; 26149; 30369; 32261; 32298; 32326; 32337; 32344;
 32350; 32682; 37143; 37146; 37152; 37158; 74767; 74768;
 74769; 74770; 54807; 74772; 74773; 74774; 55793; 28322;
 28324; 28326; 28328; 28330; 28332; 28334; 28336; 28338;
 28340; 28342; 28347; 28352; 28357; 28362; 28367; 28372;
 28377; 28382; 28387; 28392; 28397; 28402; 28407; 28411;
 28415; 28420; 28426; 28434; 28442; 28446; 28457; 28466;
 28480; 28484; 28492; 28500; 28504; 28509; 28514; 28519;
 28524; 28529; 28531; 28533; 28535; 28537; 28538; 28540;
 28542; 28544; 28546; 28548; 28553; 28558; 28563; 28568;
 28573; 28578; 28583; 28588; 28593; 28598; 28600; 28602;
 28604; 28606; 28608; 28610; 28612; 28614; 28616; 28617;
 28618; 28619; 28621; 28623; 28625; 28627; 28629; 28630;
 28631; 28632; 28633; 28634; 28635; 28637; 28638; 28639;
 28640; 28641; 28642; 28643; 28644; 28645; 28646; 28647;
 28648; 28649; 28650; 28651; 28652; 28653; 28654; 28655;
 28656; 28657; 28658; 28659; 28660; 28661; 28662; 28663;
 28664; 28665; 28666; 28667; 28668; 28669; 28670; 28671;
 28672; 28673; 28674; 28675; 28676; 28677; 28678; 28679;
 28680; 28681; 28682; 28683; 28684; 28685; 28686; 28687;
 28688; 28689; 28690; 28691; 28692; 28693; 28694; 28695;
 28696; 28697; 28698; 28699; 28700; 28701; 28702; 28703;
 28704; 28705; 28706; 28707; 28708; 28709; 28710; 28711;
 28712; 28713; 28714; 28715; 28716; 28717; 28718; 28719;
 28720; 28721; 28722; 28723; 28724; 28725; 28726; 55794;
 55795; 55796; 74775; 74776; 74777; 74779; 74780; 74781;
 57004; 57005; 57006; 74782; 74783; 74784; 74786; 74787;
 74788; 57014; 74789; 74790; 74791; 74793; 74794; 74795;
 58222; 26415; 26416; 26417; 26418; 26419; 26420; 26421;
 26422; 26423; 26424; 26425; 26426; 26427; 26428; 26429;
 26430; 26431; 26432; 26433; 26434; 26435; 26436; 26437;
 26438; 26439; 26440; 26441; 26442; 26443; 26444; 26445;
 26446; 28727; 28728; 28729; 28730; 28731; 28732; 28733;
 28734; 28735; 28736; 28737; 28738; 28739; 28740; 28741;
 28742; 28743; 28744; 28745; 28746; 28747; 28748; 28749;
 28750; 28751; 28752; 28753; 28754; 28755; 28756; 28757;
 28758; 58223; 58224; 58225; 74796; 74797; 74798; 74800;
 74801; 74802; 59433; 59434; 59435; 74803; 74804; 74805;
 74757; 74758; 74759; 74761; 74760; 74762; 74763; 74764;
 74806; 74807; 74808; 74809; 74810; 74811; 74812; 74813;
 74814; 74815; 74816; 74817; 74818; 74819; 74820; 74821;
 74822; 74823; 74824; 74825; 74826; 74827; 74828; 74829;
 74830; 74831; 74832; 74833; 74834; 74835; 74836; 74837;
 74838; 55115; 63619; 63620; 63621; 63622; 63623; 63624;
 63626; 63627; 63628; 63629; 63630; 63631; 63633; 63634;
 63635; 63636; 63637; 63638; 63640; 63641; 63642; 63643;
 63644; 63645; 63647; 63648; 63649; 63650; 63651; 63652;
 63608; 63609; 63610; 63612; 63611; 63613; 63614; 63615;
 63653; 63654; 63655; 63656; 63657; 63658; 63659; 63660;
 63661; 63662; 63663; 63664; 63665; 63666; 63667; 63668;
 63669; 63670; 63671; 63672; 63673; 63674; 63675; 63676;
 63677; 63678; 63679; 63680; 63681; 63682; 63683; 63684;
 63685; 63686; 63687; 63688; 63689].
Definition statements := type_slice.
Definition required := map (fun i => (i, 64)) regs.
Definition initial := S.base.
Definition supported st := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma type_ready : P.ready leaves type_slice = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_verified : let te := P.infer initial type_slice in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_available : let ids := P.outputs leaves type_slice in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_positions : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma support : all supported statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma frame_checked : all (fun i => S.lookup i S.table == None) leaves = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque S.table S.base lo_module_0_stmts type_slice leaves positions.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -actual_positions.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i Hi. exact (N.all_list_member _ _ _ _ actual_bounds Hi).
Qed.
Theorem widths choices phase states state te (snapshot:S.snapshot choices phase states state te) :
 TE.vtyp (13540%num) te = Fuint 64 /\ TE.vtyp (13754%num) te = Fuint 64 /\
 TE.vtyp (31110%num) te = Fuint 64 /\ TE.vtyp (41337%num) te = Fuint 64.
Proof.
 have Nodes v e (H:List.In (@Snode VarOrder.T v e) type_slice) :=
   proj1 (S.nodes snapshot v e (member _ H)).
 have Agree : P.agrees leaves te initial.
 { move=> i M. apply (S.frame snapshot). exact (eqP (N.all_list_member _ _ _ _ frame_checked M)). }
 have Ag := P.infer_sound te type_slice leaves initial Nodes type_ready Agree.
 have Width i w : List.In (i,w) required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := N.all_list_member _ _ _ _ type_available M.
   have Verified := N.all_list_member _ _ _ _ type_verified M.
   rewrite (Ag i (P.available _ _ Av)). exact (eqP Verified). }
 split; [|split; [|split]]; apply Width; [left|right;left|do 2 right;left|do 3 right;left]; reflexivity.
Qed.
Print Assumptions widths.
End CSRPortCauseTypes.
