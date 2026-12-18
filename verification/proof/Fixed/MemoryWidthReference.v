From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoVerification LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerRowsExact
 CheckerWiring CheckerRoutes MemoryDataBypass MemoryDataSizes MemoryLaneReports RFPortJointReportRows MemoryLaneReference.
Module MemoryWidthReference.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataSizes.MemoryDataSizes.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition channel (read:bool):=if read then route_load_width else route_store_width.
Definition check read:=target (channel read).
Definition opcode (read:bool):=if read then ld else st.
Definition reset (read:bool):=if read then 10111%num else 10105%num.
Lemma order read:
 List.map RFJointReportRows.decode (MemoryLaneReports.bank read)=
 List.map decode (opcode read).
Proof. by destruct read. Qed.
Lemma choice s xs q:List.In q (List.map decode xs) ->
 is_zero (Store.acc q s)=false -> exists a b,selected xs s=Some (tag a b).
Proof.
 elim:xs=> [|r t IH];first by move=>[].
 move=> [E|In] Hit;cbn [selected].
 - subst q. rewrite Hit. case:(kind_of r).
   + by exists false,false.
   + by exists true,false.
   + by exists false,true.
   by exists true,true.
 case Enabled:(is_zero (Store.acc (decode r) s));first exact (IH In Hit).
 case:(kind_of r).
 - by exists false,false.
 - by exists true,false.
 - by exists false,true.
 by exists true,true.
Qed.
Lemma channels read:List.In (channel read) routes.
Proof.
 rewrite MemoryDataBypass.MemoryDataBypass.routes_include.
 apply List.in_or_app. right. destruct read; [do 2 right;by left|by left].
Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem expected read:enabled (check read) choices phase state ->
 exists a b,selected (opcode read) s=Some (tag a b) /\
 Store.acc (right_source (channel read)) s=encoded a b.
Proof.
 move=> On.
 have [Live Dec]:=MemoryLaneReference.access snap read (number (check read)) (reset read)
    ltac:(destruct read;exact On).
 have [r [A [D _]]]:=MemoryLaneReference.witness _ _ Dec.
 have Key:List.In (RFJointReportRows.decode r) (List.map decode (opcode read)).
 { rewrite -order. by apply List.in_map. }
 have [a [b E]]:=choice _ _ _ Key (negbTE D).
 exists a,b. split;first exact E.
 destruct read;[exact (load snap _ _ E (negbTE Live))|exact (store snap _ _ E (negbTE Live))].
Qed.
Theorem exact_size read:property (check read) choices phase states <->
 (enabled (check read) choices phase state ->
  forall a b,selected (opcode read) s=Some (tag a b) ->
    C.fit (Fuint 7) (Store.acc (left_source (channel read)) s)=encoded a b).
Proof.
 have In:=channels read.
 have [L R]:=routed_operands snap _ (N.all_list_member _ _ _ _ all_routes_checked In).
 have Row:List.In (check read) rows by rewrite -all_targets /check;apply List.in_map.
 have W:width (check read)=7 by destruct read.
 have Sizes:=CheckerRowsExact.property_iff snap _ Row
   ltac:(rewrite L fit_uint_low size_low;reflexivity)
   ltac:(rewrite R fit_uint_low size_low;reflexivity).
 rewrite Sizes. split.
 - move=> H On a b Sel. have T:=H On.
   have [c [d [D E]]]:=expected read On.
   rewrite /check in T,W. rewrite L R W E in T.
   rewrite Sel in D. destruct a,b,c,d;try discriminate;exact T.
 move=> H On. have [a [b [D E]]]:=expected read On.
 rewrite /check in W |- *. rewrite L R W E (H On a b D).
 by destruct a,b.
Qed.
End Actual.
Print Assumptions expected.
Print Assumptions exact_size.
End MemoryWidthReference.
