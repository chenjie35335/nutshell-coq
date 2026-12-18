From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution PCPortQueueTypes PCPortRegisters.
Module PCPortQueue.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module T:=PCPortQueueTypes.PCPortQueueTypes.
Module G:=PCPortRegisters.PCPortRegisters.
Inductive slot := A | B | D | E.
Definition bank f := match f with A=>G.Q0|B=>G.Q1|D=>G.Q2|E=>G.Q3 end.
Definition reg f := G.reg (bank f).
Definition index f := match f with A=>[::false;false]|B=>[::true;false]|D=>[::false;true]|E=>[::true;true] end.
Definition code f := match f with A=>[::false]|B=>[::true]|_=>index f end.
Definition ref v := @Eref VarOrder.T v.
Definition cond f n := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (size (code f))) (code f)) (ref n).
Definition incoming f := match f with A=>2441%num|B=>2440%num|D=>2439%num|E=>2438%num end.
Definition first f := match f with A=>2879%num|B=>2877%num|D=>2875%num|E=>2873%num end.
Definition both f := match f with A=>2880%num|B=>2878%num|D=>2876%num|E=>2874%num end.
Definition pick f := match f with A=>3217%num|B=>3216%num|D=>3215%num|E=>3214%num end.
Definition push f s :=
 is_zero (Store.acc 2%num s)=true /\ is_zero (Store.acc 2225%num s)=false /\
 is_zero (Store.acc 2450%num s)=true /\ is_zero (Store.acc 3002%num s)=false /\
 Store.acc 3223%num s=index f /\ is_zero (Store.acc 3334%num s)=false.
Definition hold s := is_zero (Store.acc 2%num s)=true /\ is_zero (Store.acc 2225%num s)=true.
Definition positions := [::99840;
 99841;
 99843;
 99902;
 101328;
 101329;
 101330;
 101331;
 102218;
 99903;
 99904;
 99905;
 99906;
 100176;
 100177;
 100178;
 100179;
 100673;
 100674;
 100675;
 100676;
 100895;
 100896;
 100897;
 100898].
Definition all_nodes := [::lo_module_0_stmt_99840;
 lo_module_0_stmt_99841;
 lo_module_0_stmt_99843;
 lo_module_0_stmt_99902;
 lo_module_0_stmt_101328;
 lo_module_0_stmt_101329;
 lo_module_0_stmt_101330;
 lo_module_0_stmt_101331;
 lo_module_0_stmt_102218;
 lo_module_0_stmt_99903;
 lo_module_0_stmt_99904;
 lo_module_0_stmt_99905;
 lo_module_0_stmt_99906;
 lo_module_0_stmt_100176;
 lo_module_0_stmt_100177;
 lo_module_0_stmt_100178;
 lo_module_0_stmt_100179;
 lo_module_0_stmt_100673;
 lo_module_0_stmt_100674;
 lo_module_0_stmt_100675;
 lo_module_0_stmt_100676;
 lo_module_0_stmt_100895;
 lo_module_0_stmt_100896;
 lo_module_0_stmt_100897;
 lo_module_0_stmt_100898].
Lemma locations : select positions = all_nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma front : chain S.table S.base regs 39 8977%num 1291%num [::16835;93927;102337].
Proof. vm_compute. reflexivity. Qed.
Lemma execute : chain S.table S.base regs 39 8916%num 7676%num [::23131;94051].
Proof. vm_compute. reflexivity. Qed.
Lemma wb : chain S.table S.base regs 39 8319%num 7564%num [::94132].
Proof. vm_compute. reflexivity. Qed.
Lemma wires : all (fun k=> check_wire S.table S.base k 2) [::314%num;312%num].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st all_nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Ltac typ := apply (T.typed snap); apply N.mem_to_list_in; vm_compute; reflexivity.
Lemma choose d c l r :
 List.In (@Snode VarOrder.T d (@Emux VarOrder.T c (ref l) (ref r))) all_nodes ->
 F.invalid_free c = true -> TE.vtyp l te = Fuint 39 -> TE.vtyp r te = Fuint 39 ->
 Store.acc d s = C.fit (Fuint 39) (if is_zero (C.value c s te) then Store.acc r s else Store.acc l s).
Proof.
 move=> H Free U V. unfold ref in H.
 have [_ X] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ H)) ltac:(cbn [F.invalid_free]; by rewrite Free).
 rewrite value_mux !value_ref in X. cbn [L.type_of_fexpr] in X.
 rewrite X U V ?Nat.max_id ?maxnn ?subnn ?zext0. by case: (is_zero _).
Qed.
Lemma pointer : TE.vtyp 3223%num te = Fuint 2.
Proof.
 have /andP[X _] := wires.
 have [T1 _] := S.nodes snap _ _ (member lo_module_0_stmt_99840 ltac:(by left)).
 have [T2 _] := S.nodes snap _ _ (member lo_module_0_stmt_99841 ltac:(right;by left)).
 cbn [L.type_of_fexpr] in T1,T2. rewrite T2 T1 (wire snap _ _ X). reflexivity.
Qed.
Lemma equal_slot p f g : TE.vtyp p te = Fuint 2 -> Store.acc p s = index g ->
 is_zero (C.value (cond f p) s te) = (index f != index g).
Proof.
 move=> U V. unfold cond,ref. rewrite LoExpressionFacts.value_binary value_literal value_ref.
 cbn [L.type_of_fexpr]. rewrite U V. by destruct f,g.
Qed.
Lemma alias d l : List.In (@Snode VarOrder.T d (ref l)) all_nodes -> TE.vtyp l te = Fuint 39 ->
 Store.acc d s = C.fit (Fuint 39) (Store.acc l s).
Proof.
 move=> H U. unfold ref in H.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ H)) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. by rewrite V U.
Qed.
Lemma data f : Store.acc (G.data (bank f)) s = C.fit (Fuint 39)
 (if is_zero (Store.acc 2225%num s) then Store.acc (reg f) s else Store.acc (incoming f) s).
Proof.
 rewrite -(value_ref 2225%num s te).
 apply choose; [destruct f;do 21 right;repeat (first [by left|right])|done|destruct f;typ|destruct f;typ].
Qed.
Lemma enqueue f : push f s -> Store.acc (G.data (bank f)) s = C.fit (Fuint 39) (Store.acc 3387%num s).
Proof.
 move=> [_ [W [Only [First [Pos Src]]]]].
 have M := choose (incoming f) (ref 2450%num) (both f) (first f)
  ltac:(destruct f;do 17 right;repeat (first [by left|right])) Logic.eq_refl ltac:(destruct f;typ) ltac:(destruct f;typ).
 have N1 := choose (first f) (ref 3002%num) (pick f) (reg f)
  ltac:(destruct f;do 13 right;repeat (first [by left|right])) Logic.eq_refl ltac:(destruct f;typ) ltac:(destruct f;typ).
 have P := choose (pick f) (cond f 3223%num) 3329%num (reg f)
  ltac:(destruct f;do 9 right;repeat (first [by left|right])) Logic.eq_refl ltac:(typ) ltac:(destruct f;typ).
 have U := alias 3329%num 3330%num ltac:(do 3 right;by left) ltac:(typ).
 have V := choose 3330%num (ref 3334%num) 3387%num 2997%num
  ltac:(do 2 right;by left) Logic.eq_refl ltac:(typ) ltac:(typ).
 rewrite data W M N1 P U V (equal_slot _ f f pointer Pos) eqxx /ref !value_ref.
 by rewrite Only First Src !fit_idempotent.
Qed.
Lemma base : Store.acc 312%num s=index A ->
 Store.acc 2059%num s = C.fit (Fuint 39) (Store.acc 971%num s).
Proof.
 move=> Pos. have /andP[_ /andP[X _]]:=wires.
 have [_ [word [Eval Eq]]] := S.nodes snap _ _ (member lo_module_0_stmt_101328 ltac:(do 4 right;by left)).
 cbn [F.formal_value F.formal_value_at L.type_of_fexpr] in Eval.
 rewrite Pos (wire snap _ _ X) in Eval.
 change (Some (Store.acc 971%num s)=Some word) in Eval.
 have T1 : TE.vtyp 971%num te=Fuint 39 by typ.
 cbn [L.type_of_fexpr] in Eq. by rewrite Eq T1 -(Some_inj Eval).
Qed.
Lemma issue f : Store.acc 312%num s=index f -> Store.acc 8977%num s=C.fit (Fuint 39) (Store.acc (reg f) s).
Proof.
 move=> Pos. have /andP[_ /andP[X _]]:=wires.
 have J := choose 2058%num (cond B 312%num) 806%num 2059%num ltac:(do 5 right;by left) Logic.eq_refl ltac:(typ) ltac:(typ).
 have K := choose 2057%num (cond D 312%num) 641%num 2058%num ltac:(do 6 right;by left) Logic.eq_refl ltac:(typ) ltac:(typ).
 have M := choose 1467%num (cond E 312%num) 476%num 2057%num ltac:(do 7 right;by left) Logic.eq_refl ltac:(typ) ltac:(typ).
 have U := alias 1291%num 1467%num ltac:(do 8 right;by left) ltac:(typ).
 rewrite (path_value snap _ _ _ _ front) U M K J !(equal_slot _ _ f (wire snap _ _ X) Pos).
 destruct f; first rewrite (base Pos).
 all: cbn [index reg bank G.reg]; repeat (rewrite fit_idempotent); reflexivity.
Qed.
End Runtime.
Section Edges.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma transition f :
 Store.acc (reg f) (C.next_registers (view_state v)) =
 C.fit (Fuint 39) (if is_zero (Store.acc 2%num (lane_store v)) then Store.acc (G.data (bank f)) (lane_store v)
 else Store.acc (G.initial (bank f)) (lane_store v)).
Proof.
 destruct f; apply (G.next v); apply (T.typed (G.snap v)); apply N.mem_to_list_in;vm_compute;reflexivity.
Qed.
Lemma capture f : push f (lane_store v) ->
 Store.acc (reg f) (C.next_registers (view_state v)) = C.fit (Fuint 39) (Store.acc 3387%num (lane_store v)).
Proof.
 move=> H. rewrite transition (proj1 H) /lane_store (enqueue (G.snap v) f H). exact (fit_idempotent _ _).
Qed.
Lemma retain f : hold (lane_store v) ->
 Store.acc (reg f) (C.next_registers (view_state v)) = C.fit (Fuint 39) (Store.acc (reg f) (lane_store v)).
Proof.
 move=> [R W]. rewrite transition R /lane_store (data (G.snap v) f). unfold lane_store in W. by rewrite W fit_idempotent.
Qed.
End Edges.
End PCPortQueue.
