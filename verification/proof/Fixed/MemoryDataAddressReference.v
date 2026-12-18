From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
Module MemoryDataAddressReference.
Import CheckerRows.CheckerRows.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Types := MemoryDataAddressTypes.MemoryDataAddressTypes.
Module Req := MemoryDataRequest.MemoryDataRequest.
Definition effective base offset := C.fit (Fuint 64) (LoFirrtl.addB_ext base offset).
Record lane := Lane { dest : VarOrder.T; decode : VarOrder.T; body : VarOrder.T;
  mux : VarOrder.T; translation : VarOrder.T; translated : VarOrder.T;
  raw : VarOrder.T; sum : VarOrder.T; operand : VarOrder.T }.
Definition first xs fallback := match xs with [::]=>fallback | x::_=>dest x end.
Definition ref v := @Eref VarOrder.T v.
Definition mux_node d c l r := @Snode VarOrder.T d (@Emux VarOrder.T (ref c) (ref l) (ref r)).
Definition alias d l := @Snode VarOrder.T d (ref l).
Definition add_node x := @Snode VarOrder.T (sum x) (@Eprim_binop VarOrder.T Badd (ref (operand x)) (ref 52564%num)).
Definition tail_node x := @Snode VarOrder.T (raw x) (@Eprim_unop VarOrder.T (Utail 1) (ref (sum x))).
Fixpoint tree xs fallback :=
 match xs with
 | [::] => [::]
 | x::tl => mux_node (dest x) (decode x) (body x) (first tl fallback)::
   alias (body x) (mux x)::mux_node (mux x) (translation x) (translated x) (raw x)::
   tail_node x::add_node x::tree tl fallback
 end.
Fixpoint fields xs :=
 match xs with
 | [::] => [::]
 | x::tl => operand x :: translated x :: dest x :: fields tl
 end.
(* Only the first enabled reference instruction contributes. Its two
   addends precede the address adder and the optional translation mux. *)
Fixpoint selected xs s base offset : Prop :=
 match xs with
 | [::] => False
 | x::tl => if is_zero (Store.acc (decode x) s) then selected tl s base offset else
      is_zero (Store.acc (translation x) s) = true /\
      Store.acc (operand x) s = base /\ Store.acc 52564%num s = offset
 end.
Definition st := [::
 Lane 41160%num 52573%num 52576%num 52577%num 52667%num 52671%num 52670%num 72301%num 72302%num;
 Lane 52575%num 53286%num 53289%num 53290%num 53344%num 53348%num 53347%num 72106%num 19282%num;
 Lane 53288%num 56287%num 56290%num 56291%num 56381%num 56385%num 56384%num 71878%num 71879%num;
 Lane 56289%num 57044%num 57047%num 57048%num 57101%num 57105%num 57104%num 71683%num 19282%num;
 Lane 57046%num 58815%num 58818%num 58819%num 58871%num 58875%num 58874%num 71487%num 71488%num;
 Lane 58817%num 62106%num 62109%num 62110%num 62162%num 62166%num 62165%num 71291%num 71292%num;
 Lane 62108%num 62369%num 62372%num 62373%num 62425%num 62429%num 62428%num 71095%num 71096%num;
 Lane 62371%num 62631%num 62632%num 62633%num 62684%num 62688%num 62687%num 70899%num 70900%num].
Definition ld := [::
 Lane 41157%num 52876%num 52945%num 52946%num 53078%num 53081%num 53075%num 74837%num 74838%num;
 Lane 52944%num 53552%num 53621%num 53622%num 53751%num 53754%num 53748%num 74642%num 19282%num;
 Lane 53620%num 56615%num 56684%num 56685%num 56835%num 56838%num 56832%num 74414%num 74415%num;
 Lane 56683%num 57309%num 57378%num 57379%num 57507%num 57510%num 57504%num 74219%num 19282%num;
 Lane 57377%num 59078%num 59147%num 59148%num 59273%num 59276%num 59270%num 73742%num 73743%num;
 Lane 59146%num 59479%num 59548%num 59549%num 59673%num 59676%num 59670%num 73546%num 73547%num;
 Lane 59547%num 62891%num 62960%num 62961%num 63085%num 63088%num 63082%num 73350%num 73351%num;
 Lane 62959%num 63291%num 63360%num 63361%num 63485%num 63488%num 63482%num 73154%num 73155%num;
 Lane 63359%num 63691%num 63760%num 63761%num 63888%num 63891%num 63885%num 72958%num 72959%num;
 Lane 63759%num 64094%num 64163%num 64164%num 64291%num 64294%num 64288%num 72762%num 72763%num;
 Lane 64162%num 64497%num 64564%num 64565%num 64678%num 64681%num 64675%num 72566%num 72567%num].
Definition positions := [::
 52108; 52107; 52037; 30406; 30405; 51222; 51221; 51184; 30630; 30629;
 48119; 48118; 48048; 30888; 30887; 47171; 47170; 47133; 31112; 31111;
 45245; 45244; 45208; 31337; 31336; 41752; 41751; 41715; 31562; 31561;
 41399; 41398; 41362; 31787; 31786; 41044; 41042; 41005; 32012; 32011;
 51685; 51684; 51540; 27389; 27388; 50834; 50833; 50690; 27616; 27615;
 47662; 47661; 47492; 27874; 27873; 46783; 46782; 46637; 28098; 28097;
 44859; 44858; 44717; 28761; 28760; 44368; 44367; 44227; 28986; 28985;
 40656; 40655; 40515; 29211; 29210; 40166; 40165; 40025; 29436; 29435;
 39676; 39675; 39532; 29661; 29660; 39183; 39182; 39039; 29886; 29885;
 38689; 38687; 38542; 30111; 30110; 63888; 63889; 63891; 63892].
Definition ends := [::mux_node 41158%num 11610%num 41160%num 41159%num;
 alias 13837%num 41158%num; mux_node 41155%num 11610%num 41157%num 41156%num;
 alias 13840%num 41155%num].
Definition cone := tree st 41159%num ++ tree ld 41156%num ++ ends.
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = cone.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma layout : Types.targets =
 [::52564%num;41160%num;41157%num;41159%num;41156%num] ++ fields st ++ fields ld.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Lemma member x : List.In x cone -> List.In x lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma choose d c l r : List.In (mux_node d c l r) cone ->
 TE.vtyp l te = Fuint 64 -> TE.vtyp r te = Fuint 64 ->
 TE.vtyp d te = Fuint 64 /\ Store.acc d s =
 C.fit (Fuint 64) (if is_zero (Store.acc c s) then Store.acc r s else Store.acc l s).
Proof.
 move=> M L R. unfold mux_node,ref in M.
 have [T V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ M)) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T c) (@Eref VarOrder.T l) (@Eref VarOrder.T r) s te L R) !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite L R in T,V. by split.
Qed.
Lemma linked d l : List.In (alias d l) cone -> TE.vtyp l te = Fuint 64 ->
 TE.vtyp d te = Fuint 64 /\ Store.acc d s = C.fit (Fuint 64) (Store.acc l s).
Proof.
 move=> M L. unfold alias,ref in M.
 have [T V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ M)) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite L in T,V. by split.
Qed.
Lemma addition x : List.In (add_node x) cone -> List.In (tail_node x) cone ->
 TE.vtyp (operand x) te = Fuint 64 ->
 TE.vtyp (raw x) te = Fuint 64 /\ Store.acc (raw x) s =
 effective (Store.acc (operand x) s) (Store.acc 52564%num s).
Proof.
 move=> M N Base. unfold add_node,ref in M. unfold tail_node,ref in N.
 have Offset := Types.typed snap 52564%num ltac:(by left).
 have [Ta A] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ M)) Logic.eq_refl.
 have [T W] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ N)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in A.
 cbn [LoFirrtl.type_of_fexpr] in Ta,A. rewrite Base Offset in Ta,A.
 rewrite Req.unary_ref in W. cbn [LoFirrtl.type_of_fexpr] in T,W. rewrite Ta in T,W.
 split; first exact T.
 rewrite W A. cbn -[C.fit zext low extract LoFirrtl.addB_ext].
 by rewrite ?zext0 ?Req.tail65 ?fit_idempotent.
Qed.
Lemma evaluate xs fallback :
 (forall v, List.In v (tree xs fallback) -> List.In v cone) ->
 (forall v, List.In v (fields xs) -> List.In v Types.targets) ->
 TE.vtyp fallback te = Fuint 64 ->
 TE.vtyp (first xs fallback) te = Fuint 64 /\
 forall base offset, selected xs s base offset -> Store.acc (first xs fallback) s = effective base offset.
Proof.
 elim: xs => [|x tl IH] All Fields Zero.
 - split; first exact Zero. by move=> a b [].
 - have [T R] := IH ltac:(move=> v M;apply All;do 5 right;exact M)
     ltac:(move=> v M;apply Fields;do 3 right;exact M) Zero.
   have [Tr Vr] := addition x (All _ ltac:(do 4 right;by left)) (All _ ltac:(do 3 right;by left))
     (Types.typed snap _ (Fields _ ltac:(by left))).
   have [Tm Vm] := choose (mux x) (translation x) (translated x) (raw x)
     (All _ ltac:(do 2 right;by left)) (Types.typed snap _ (Fields _ ltac:(right;by left))) Tr.
   have [Tb Vb] := linked (body x) (mux x) (All _ ltac:(right;by left)) Tm.
   have [Td Vd] := choose (dest x) (decode x) (body x) (first tl fallback)
     (All _ ltac:(by left)) Tb T.
   split; first exact Td.
   move=> a b. cbn [selected first]. rewrite Vd.
   case D:(is_zero (Store.acc (decode x) s)).
   + move=> Next. by rewrite (R a b Next) /effective fit_idempotent.
   + move=> [Bare [Base Off]]. by rewrite Vb Vm Bare Vr Base Off /effective !fit_idempotent.
Qed.
Lemma terminal v top live zero a b :
 List.In (mux_node top 11610%num live zero) ends -> List.In (alias v top) ends ->
 TE.vtyp live te = Fuint 64 -> TE.vtyp zero te = Fuint 64 ->
 Store.acc live s = effective a b -> is_zero (Store.acc 11610%num s) = false ->
 Store.acc v s = effective a b.
Proof.
 move=> M A T Z E Valid.
 have Tail st0 : List.In st0 ends -> List.In st0 cone.
 { move=> H. do 2 (apply List.in_or_app;right). exact H. }
 have [T1 V] := choose top 11610%num live zero (Tail _ M) T Z.
 have [_ W] := linked v top (Tail _ A) T1.
 by rewrite W V Valid E /effective !fit_idempotent.
Qed.
Lemma store a b : selected st s a b ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13837%num s = effective a b.
Proof.
 move=> D V. have Z := Types.typed snap 41159%num ltac:(do 3 right;by left).
 have [T E] := evaluate st 41159%num ltac:(move=> v H;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by left) Z.
 exact (terminal 13837%num 41158%num 41160%num 41159%num a b ltac:(by left) ltac:(right;by left)
   T Z (E a b D) V).
Qed.
Lemma load a b : selected ld s a b ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13840%num s = effective a b.
Proof.
 move=> D V. have Z := Types.typed snap 41156%num ltac:(do 4 right;by left).
 have [T E] := evaluate ld 41156%num ltac:(move=> v H;apply List.in_or_app;right;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by right) Z.
 exact (terminal 13840%num 41155%num 41157%num 41156%num a b ltac:(do 2 right;by left) ltac:(do 3 right;by left)
   T Z (E a b D) V).
Qed.
End Runtime.
End MemoryDataAddressReference.
