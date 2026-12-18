From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot MemoryDataCapture.

Module MemoryDataSizes.
Import CheckerRows.CheckerRows MemoryDataCapture.MemoryDataCapture.Map.
Inductive kind := Byte | Half | Word | Double.
Definition literal_width k := match k with Byte=>4 | Half=>5 | Word=>6 | Double=>7 end.
Definition tag a b := if (b:bool) then (if (a:bool) then Double else Word)
  else (if a then Half else Byte).
Definition pattern k := zeros (literal_width k).-1 ++ [::true].
Definition encoded a b := from_nat 7 (bits_width a b).
Record access := Access { dest : VarOrder.T; decode : VarOrder.T; kind_of : kind }.
Definition first xs fallback := match xs with [::]=>fallback | x::_=>dest x end.
Definition ref v := @Eref VarOrder.T v.
Definition width_mux x y := @Emux VarOrder.T (ref (decode x))
  (@Econst VarOrder.T (Fuint (literal_width (kind_of x))) (pattern (kind_of x))) (ref y).
Fixpoint nodes_of xs fallback :=
 match xs with
 | [::] => [::@Snode VarOrder.T fallback (@Econst VarOrder.T (Fuint 7) (zeros 7))]
 | x::tl => @Snode VarOrder.T (dest x) (width_mux x (first tl fallback))::nodes_of tl fallback
 end.
(* First selected instruction in the reference decoder. *)
Fixpoint selected xs s : option kind :=
 match xs with
 | [::] => None
 | x::tl => if is_zero (Store.acc (decode x) s) then selected tl s else Some (kind_of x)
 end.
Definition st := [::
 Access 19181%num 52573%num Double; Access 52574%num 53286%num Double;
 Access 53287%num 56287%num Word; Access 56288%num 57044%num Word;
 Access 57045%num 58815%num Double; Access 58816%num 62106%num Word;
 Access 62107%num 62369%num Half; Access 62370%num 62631%num Byte].
Definition ld := [::
 Access 19185%num 52876%num Double; Access 52943%num 53552%num Double;
 Access 53619%num 56615%num Word; Access 56682%num 57309%num Word;
 Access 57376%num 59078%num Double; Access 59145%num 59479%num Word;
 Access 59546%num 62891%num Half; Access 62958%num 63291%num Byte;
 Access 63358%num 63691%num Word; Access 63758%num 64094%num Half;
 Access 64161%num 64497%num Byte].
Definition positions := [::52109;51223;48120;47172;45246;41753;41400;41046;41045;
 51686;50835;47663;46784;44860;44369;40657;40167;39677;39184;38691;38690;
 85605;85806;85603;85804].
Definition end_nodes := [::lo_module_0_stmt_85605;lo_module_0_stmt_85806;
 lo_module_0_stmt_85603;lo_module_0_stmt_85804].
Definition width_cone := nodes_of st 19180%num ++ nodes_of ld 19184%num ++ end_nodes.
Lemma locations : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = width_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n := size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Lemma member x : List.In x width_cone -> List.In x lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma widths xs fallback :
 (forall v, List.In v (nodes_of xs fallback) -> List.In v width_cone) ->
 TE.vtyp (first xs fallback) te = Fuint 7 /\
 forall a b, selected xs s = Some (tag a b) -> Store.acc (first xs fallback) s = encoded a b.
Proof.
 elim: xs => [|x tl IH] All.
 - split; last by move=> a b; discriminate.
   exact (proj1 (S.nodes snap fallback (@Econst VarOrder.T (Fuint 7) (zeros 7))
       (member _ (All _ ltac:(by left))))).
 - have [T R] := IH ltac:(move=> v M; apply All; by right).
   have [Ty V] := node_legacy _ _ _ _ _ _ _
     (S.nodes snap (dest x) (width_mux x (first tl fallback))
       (member _ (All _ ltac:(by left)))) Logic.eq_refl.
   unfold width_mux,ref in Ty,V.
   rewrite value_mux !value_ref value_literal in V.
   cbn [LoFirrtl.type_of_fexpr] in Ty,V. rewrite T in Ty,V.
   split; first by cbn [first]; rewrite Ty; case: (kind_of x).
   move=> a b. cbn [selected first]. rewrite V.
   case Dec:(is_zero (Store.acc (decode x) s)) => Code.
   + rewrite (R a b Code). by case: (kind_of x); destruct a,b.
   + have K := Some_inj Code. rewrite K. by destruct a,b.
Qed.
Lemma terminal v top live zero a b :
 List.In (@Snode VarOrder.T top (@Emux VarOrder.T (ref 11610%num) (ref live) (ref zero))) end_nodes ->
 List.In (@Snode VarOrder.T v (ref top)) end_nodes ->
 List.In (@Snode VarOrder.T zero (@Econst VarOrder.T (Fuint 7) (zeros 7))) width_cone ->
 TE.vtyp live te = Fuint 7 -> Store.acc live s = encoded a b ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc v s = encoded a b.
Proof.
 move=> M A B T E Valid.
 have Tail st0 : List.In st0 end_nodes -> List.In st0 width_cone.
 { move=> H. do 2 (apply List.in_or_app;right). exact H. }
 have Z : TE.vtyp zero te = Fuint 7 := proj1 (S.nodes snap _ _ (member _ B)).
 have [T1 V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ (Tail _ M))) Logic.eq_refl.
 have [_ W] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ (Tail _ A))) Logic.eq_refl.
 unfold ref in T1,V,W. rewrite value_mux !value_ref in V. rewrite value_ref in W.
 cbn [LoFirrtl.type_of_fexpr] in T1,V,W. rewrite T Z in T1,V.
 rewrite W T1 V Valid E. by destruct a,b.
Qed.
Lemma store a b : selected st s = Some (tag a b) ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13836%num s = encoded a b.
Proof.
 move=> D V. have [T E] := widths st 19180%num ltac:(move=> v H;apply List.in_or_app;by left).
 exact (terminal 13836%num 19041%num 19181%num 19180%num a b ltac:(by left) ltac:(right;by left)
   ltac:(apply List.in_or_app;left;do 8 right;by left) T (E a b D) V).
Qed.
Lemma load a b : selected ld s = Some (tag a b) ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13839%num s = encoded a b.
Proof.
 move=> D V. have [T E] := widths ld 19184%num ltac:(move=> v H;apply List.in_or_app;right;apply List.in_or_app;by left).
 exact (terminal 13839%num 19043%num 19185%num 19184%num a b ltac:(do 2 right;by left) ltac:(do 3 right;by left)
   ltac:(apply List.in_or_app;right;apply List.in_or_app;left;do 11 right;by left) T (E a b D) V).
Qed.
End Runtime.
End MemoryDataSizes.
