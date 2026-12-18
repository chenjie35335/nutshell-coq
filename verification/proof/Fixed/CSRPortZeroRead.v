From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
Module CSRPortZeroRead.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::11538%num; 11540%num; 11542%num; 11544%num; 11546%num; 11548%num; 11550%num; 11552%num; 11554%num; 11556%num; 11558%num; 11560%num; 11562%num; 11564%num; 11566%num; 11568%num; 11570%num; 11572%num; 11574%num; 11576%num; 11578%num; 11580%num; 11582%num; 11584%num; 11586%num; 11588%num; 11590%num; 11592%num; 11594%num; 11596%num; 11598%num; 11600%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26446; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426; lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484; lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726].
Definition positions : seq nat := [::26446; 26415; 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423; 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431; 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439; 26440; 26441; 26442; 26443; 26444; 26445; 28322; 28324; 28326; 28328; 28330; 28332; 28334; 28336; 28338; 28340; 28342; 28347; 28352; 28357; 28362; 28367; 28372; 28377; 28382; 28387; 28392; 28397; 28402; 28407; 28411; 28415; 28420; 28426; 28434; 28442; 28446; 28457; 28466; 28480; 28484; 28492; 28500; 28504; 28509; 28514; 28519; 28524; 28529; 28531; 28533; 28535; 28537; 28538; 28540; 28542; 28544; 28546; 28548; 28553; 28558; 28563; 28568; 28573; 28578; 28583; 28588; 28593; 28598; 28600; 28602; 28604; 28606; 28608; 28610; 28612; 28614; 28616; 28617; 28618; 28619; 28621; 28623; 28625; 28627; 28629; 28630; 28631; 28632; 28633; 28634; 28635; 28637; 28638; 28639; 28640; 28641; 28642; 28643; 28644; 28645; 28646; 28647; 28648; 28649; 28650; 28651; 28652; 28653; 28654; 28655; 28656; 28657; 28658; 28659; 28660; 28661; 28662; 28663; 28664; 28665; 28666; 28667; 28668; 28669; 28670; 28671; 28672; 28673; 28674; 28675; 28676; 28677; 28678; 28679; 28680; 28681; 28682; 28683; 28684; 28685; 28686; 28687; 28688; 28689; 28690; 28691; 28692; 28693; 28694; 28695; 28696; 28697; 28698; 28699; 28700; 28701; 28702; 28703; 28704; 28705; 28706; 28707; 28708; 28709; 28710; 28711; 28712; 28713; 28714; 28715; 28716; 28717; 28718; 28719; 28720; 28721; 28722; 28723; 28724; 28725; 28726].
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
 Row (73744%num) (19226%num) [:: false; true; true; true; true];
 Row (73745%num) (19228%num) [:: true; false; true; true; true];
 Row (73746%num) (19230%num) [:: false; false; true; true; true];
 Row (73747%num) (19232%num) [:: true; true; false; true; true];
 Row (73748%num) (19234%num) [:: false; true; false; true; true];
 Row (73749%num) (19236%num) [:: true; false; false; true; true];
 Row (73750%num) (19238%num) [:: false; false; false; true; true];
 Row (73751%num) (19240%num) [:: true; true; true; false; true];
 Row (73752%num) (19242%num) [:: false; true; true; false; true];
 Row (73753%num) (19244%num) [:: true; false; true; false; true];
 Row (73754%num) (19246%num) [:: false; false; true; false; true];
 Row (73755%num) (19248%num) [:: true; true; false; false; true];
 Row (73756%num) (19250%num) [:: false; true; false; false; true];
 Row (73757%num) (19252%num) [:: true; false; false; false; true];
 Row (73758%num) (19254%num) [:: false; false; false; false; true];
 Row (73759%num) (19256%num) [:: true; true; true; true];
 Row (73760%num) (19258%num) [:: false; true; true; true];
 Row (73761%num) (19260%num) [:: true; false; true; true];
 Row (73762%num) (19262%num) [:: false; false; true; true];
 Row (73763%num) (19264%num) [:: true; true; false; true];
 Row (73764%num) (19266%num) [:: false; true; false; true];
 Row (73765%num) (19268%num) [:: true; false; false; true];
 Row (73766%num) (19270%num) [:: false; false; false; true];
 Row (73767%num) (19272%num) [:: true; true; true];
 Row (73768%num) (19274%num) [:: false; true; true];
 Row (73769%num) (19276%num) [:: true; false; true];
 Row (73770%num) (19278%num) [:: false; false; true];
 Row (73771%num) (19280%num) [:: true; true];
 Row (73772%num) (19282%num) [:: false; true];
 Row (73773%num) (19284%num) [:: true]].
Definition ref i := @Eref VarOrder.T i.
Definition choose x := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (size x)) x) (ref 26367%num).
Definition base := @Evalidif VarOrder.T (choose [::false]) (ref 19286%num).
Definition top (xs:seq row) := if xs is r::_ then dest r else 73774%num.
Definition select_row r tail := @Emux VarOrder.T (choose (label r)) (ref (input r)) (ref (top tail)).
Fixpoint circuit (xs:seq row) : seq C.stmt :=
 if xs is r::tail then @Snode VarOrder.T (dest r) (select_row r tail)::circuit tail
 else [::@Snode VarOrder.T 73774%num base].
Definition nodes := [::28758;28757;28756;28755;28754;28753;28752;28751;28750;28749;28748;28747;28746;28745;28744;28743;28742;28741;28740;28739;28738;28737;28736;28735;28734;28733;28732;28731;28730;28729;28728;28727].
Lemma located : CheckerWiring.select nodes = circuit selectors.
Proof. vm_compute. reflexivity. Qed.
Lemma in_bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma route : chain S.table S.base CheckerWiring.regs 64 19286%num 11599%num [::26446;91028].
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
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T 73774%num base) ltac:(by left)).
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
