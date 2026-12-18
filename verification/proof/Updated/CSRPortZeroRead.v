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
Module CSRPortZeroRead.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (11600%num); (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num);
 (11550%num); (11552%num); (11554%num); (11556%num); (11558%num); (11560%num); (11562%num);
 (11564%num); (11566%num); (11568%num); (11570%num); (11572%num); (11574%num); (11576%num);
 (11578%num); (11580%num); (11582%num); (11584%num); (11586%num); (11588%num); (11590%num);
 (11592%num); (11594%num); (11596%num); (11598%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_26440; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414;
 lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421;
 lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428;
 lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435;
 lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320;
 lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334;
 lo_module_0_stmt_28336; lo_module_0_stmt_28341; lo_module_0_stmt_28346; lo_module_0_stmt_28351; lo_module_0_stmt_28356; lo_module_0_stmt_28361; lo_module_0_stmt_28366;
 lo_module_0_stmt_28371; lo_module_0_stmt_28376; lo_module_0_stmt_28381; lo_module_0_stmt_28386; lo_module_0_stmt_28391; lo_module_0_stmt_28396; lo_module_0_stmt_28401;
 lo_module_0_stmt_28405; lo_module_0_stmt_28409; lo_module_0_stmt_28414; lo_module_0_stmt_28420; lo_module_0_stmt_28428; lo_module_0_stmt_28436; lo_module_0_stmt_28440;
 lo_module_0_stmt_28451; lo_module_0_stmt_28460; lo_module_0_stmt_28474; lo_module_0_stmt_28478; lo_module_0_stmt_28486; lo_module_0_stmt_28494; lo_module_0_stmt_28498;
 lo_module_0_stmt_28503; lo_module_0_stmt_28508; lo_module_0_stmt_28513; lo_module_0_stmt_28518; lo_module_0_stmt_28523; lo_module_0_stmt_28525; lo_module_0_stmt_28527;
 lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28532; lo_module_0_stmt_28534; lo_module_0_stmt_28536; lo_module_0_stmt_28538; lo_module_0_stmt_28540;
 lo_module_0_stmt_28542; lo_module_0_stmt_28547; lo_module_0_stmt_28552; lo_module_0_stmt_28557; lo_module_0_stmt_28562; lo_module_0_stmt_28567; lo_module_0_stmt_28572;
 lo_module_0_stmt_28577; lo_module_0_stmt_28582; lo_module_0_stmt_28587; lo_module_0_stmt_28592; lo_module_0_stmt_28594; lo_module_0_stmt_28596; lo_module_0_stmt_28598;
 lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28611;
 lo_module_0_stmt_28612; lo_module_0_stmt_28613; lo_module_0_stmt_28615; lo_module_0_stmt_28617; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623;
 lo_module_0_stmt_28624; lo_module_0_stmt_28625; lo_module_0_stmt_28626; lo_module_0_stmt_28627; lo_module_0_stmt_28628; lo_module_0_stmt_28629; lo_module_0_stmt_28631;
 lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28636; lo_module_0_stmt_28637; lo_module_0_stmt_28638;
 lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645;
 lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652;
 lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659;
 lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666;
 lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673;
 lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680;
 lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687;
 lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694;
 lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701;
 lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708;
 lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715;
 lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720].
Definition positions : seq nat := [::
 26440; 26409; 26410; 26411; 26412; 26413; 26414;
 26415; 26416; 26417; 26418; 26419; 26420; 26421;
 26422; 26423; 26424; 26425; 26426; 26427; 26428;
 26429; 26430; 26431; 26432; 26433; 26434; 26435;
 26436; 26437; 26438; 26439; 28316; 28318; 28320;
 28322; 28324; 28326; 28328; 28330; 28332; 28334;
 28336; 28341; 28346; 28351; 28356; 28361; 28366;
 28371; 28376; 28381; 28386; 28391; 28396; 28401;
 28405; 28409; 28414; 28420; 28428; 28436; 28440;
 28451; 28460; 28474; 28478; 28486; 28494; 28498;
 28503; 28508; 28513; 28518; 28523; 28525; 28527;
 28529; 28531; 28532; 28534; 28536; 28538; 28540;
 28542; 28547; 28552; 28557; 28562; 28567; 28572;
 28577; 28582; 28587; 28592; 28594; 28596; 28598;
 28600; 28602; 28604; 28606; 28608; 28610; 28611;
 28612; 28613; 28615; 28617; 28619; 28621; 28623;
 28624; 28625; 28626; 28627; 28628; 28629; 28631;
 28632; 28633; 28634; 28635; 28636; 28637; 28638;
 28639; 28640; 28641; 28642; 28643; 28644; 28645;
 28646; 28647; 28648; 28649; 28650; 28651; 28652;
 28653; 28654; 28655; 28656; 28657; 28658; 28659;
 28660; 28661; 28662; 28663; 28664; 28665; 28666;
 28667; 28668; 28669; 28670; 28671; 28672; 28673;
 28674; 28675; 28676; 28677; 28678; 28679; 28680;
 28681; 28682; 28683; 28684; 28685; 28686; 28687;
 28688; 28689; 28690; 28691; 28692; 28693; 28694;
 28695; 28696; 28697; 28698; 28699; 28700; 28701;
 28702; 28703; 28704; 28705; 28706; 28707; 28708;
 28709; 28710; 28711; 28712; 28713; 28714; 28715;
 28716; 28717; 28718; 28719; 28720].
Definition required : seq (VarOrder.T * nat) := [::
 ((19286%num),64); ((19224%num),64); ((19226%num),64); ((19228%num),64); ((19230%num),64); ((19232%num),64); ((19234%num),64);
 ((19236%num),64); ((19238%num),64); ((19240%num),64); ((19242%num),64); ((19244%num),64); ((19246%num),64); ((19248%num),64);
 ((19250%num),64); ((19252%num),64); ((19254%num),64); ((19256%num),64); ((19258%num),64); ((19260%num),64); ((19262%num),64);
 ((19264%num),64); ((19266%num),64); ((19268%num),64); ((19270%num),64); ((19272%num),64); ((19274%num),64); ((19276%num),64);
 ((19278%num),64); ((19280%num),64); ((19282%num),64); ((19284%num),64); ((26367%num),5)].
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
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Transparent required.
Record row := Row {dest:VarOrder.T; input:VarOrder.T; label:bits}.
Definition selectors := [::
 Row (30773%num) (19224%num) [:: true; true; true; true; true];
 Row (73732%num) (19226%num) [:: false; true; true; true; true];
 Row (73733%num) (19228%num) [:: true; false; true; true; true];
 Row (73734%num) (19230%num) [:: false; false; true; true; true];
 Row (73735%num) (19232%num) [:: true; true; false; true; true];
 Row (73736%num) (19234%num) [:: false; true; false; true; true];
 Row (73737%num) (19236%num) [:: true; false; false; true; true];
 Row (73738%num) (19238%num) [:: false; false; false; true; true];
 Row (73739%num) (19240%num) [:: true; true; true; false; true];
 Row (73740%num) (19242%num) [:: false; true; true; false; true];
 Row (73741%num) (19244%num) [:: true; false; true; false; true];
 Row (73742%num) (19246%num) [:: false; false; true; false; true];
 Row (73743%num) (19248%num) [:: true; true; false; false; true];
 Row (73744%num) (19250%num) [:: false; true; false; false; true];
 Row (73745%num) (19252%num) [:: true; false; false; false; true];
 Row (73746%num) (19254%num) [:: false; false; false; false; true];
 Row (73747%num) (19256%num) [:: true; true; true; true];
 Row (73748%num) (19258%num) [:: false; true; true; true];
 Row (73749%num) (19260%num) [:: true; false; true; true];
 Row (73750%num) (19262%num) [:: false; false; true; true];
 Row (73751%num) (19264%num) [:: true; true; false; true];
 Row (73752%num) (19266%num) [:: false; true; false; true];
 Row (73753%num) (19268%num) [:: true; false; false; true];
 Row (73754%num) (19270%num) [:: false; false; false; true];
 Row (73755%num) (19272%num) [:: true; true; true];
 Row (73756%num) (19274%num) [:: false; true; true];
 Row (73757%num) (19276%num) [:: true; false; true];
 Row (73758%num) (19278%num) [:: false; false; true];
 Row (73759%num) (19280%num) [:: true; true];
 Row (73760%num) (19282%num) [:: false; true];
 Row (73761%num) (19284%num) [:: true]].
Definition ref i := @Eref VarOrder.T i.
Definition choose x := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (size x)) x) (ref 26367%num).
Definition base := @Evalidif VarOrder.T (choose [::false]) (ref 19286%num).
Definition top (xs:seq row) := if xs is r::_ then dest r else 73762%num.
Definition select_row r tail := @Emux VarOrder.T (choose (label r)) (ref (input r)) (ref (top tail)).
Fixpoint circuit (xs:seq row) : seq C.stmt :=
 if xs is r::tail then @Snode VarOrder.T (dest r) (select_row r tail)::circuit tail
 else [::@Snode VarOrder.T 73762%num base].
Definition nodes := [::28752;28751;28750;28749;28748;28747;28746;28745;28744;28743;28742;28741;28740;28739;28738;28737;28736;28735;28734;28733;28732;28731;28730;28729;28728;28727;28726;28725;28724;28723;28722;28721].
Lemma located : CheckerWiring.select nodes = circuit selectors.
Proof. vm_compute. reflexivity. Qed.
Lemma in_bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma route : chain S.table S.base CheckerWiring.regs 64 19286%num 11599%num [::26440;91010].
Proof. vm_compute. reflexivity. Qed.
Definition misses r := is_zero (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint (size (label r))) (Fuint 5)
 (zext (size (label r)-size (label r)) (label r)) (zeros 5)).
Lemma valid : all (fun r=> ((input r,64) \in required) && misses r) selectors.
Proof. vm_compute. reflexivity. Qed.
Lemma incl st : List.In st (circuit selectors) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -located. apply (selected_nth_member (@Sskip VarOrder.T) _ nodes).
 move=> i M. exact (N.all_list_member _ _ _ _ in_bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma zero : Store.acc 11599%num s = zeros 64 -> Store.acc 26367%num s = zeros 5 ->
 Store.acc 30773%num s = zeros 64.
Proof.
 move=> Zero Index.
 have V:=path_value snap _ _ _ _ route. rewrite Zero in V.
 have Src:=widths snap 19286%num 64 Logic.eq_refl.
 have Idx:=widths snap 26367%num 5 Logic.eq_refl.
 have loop xs : (forall st,List.In st (circuit xs) -> List.In st lo_module_0_stmts) ->
    all (fun r=> ((input r,64) \in required) && misses r) xs ->
    TE.vtyp (top xs) te = Fuint 64 /\ Store.acc (top xs) s = zeros 64.
 { elim:xs=>[|r tail IH] Members Good.
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T 73762%num base) ltac:(by left)).
     cbn [L.type_of_fexpr base ref] in Ty,Eq. rewrite Src in Ty,Eq.
     cbn [F.formal_value F.formal_value_at L.type_of_fexpr base ref choose] in Eval.
     rewrite Index Idx in Eval. change (Some (Store.acc 19286%num s)=Some word) in Eval.
     split;first exact Ty. cbn [top]. by rewrite Eq -(Some_inj Eval) V.
   - have /andP[/andP[Known Miss] Rest]:=Good.
     have [T Z]:=IH ltac:(move=>st M;apply Members;right;exact M) Rest.
     have W:=widths snap (input r) 64 Known.
     have [Ty E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Members
       (@Snode VarOrder.T (dest r) (select_row r tail)) ltac:(by left))) Logic.eq_refl.
     unfold select_row,choose,ref in E. rewrite value_mux value_binary !value_ref value_literal in E.
     cbn [L.type_of_fexpr select_row ref] in Ty,E. rewrite T W in Ty,E.
     rewrite Index Idx Z in E. unfold misses in Miss. rewrite Miss in E.
     split;[exact Ty|exact E]. }
 exact (proj2 (loop selectors incl valid)).
Qed.
End Runtime.
Print Assumptions zero.
End CSRPortZeroRead.
