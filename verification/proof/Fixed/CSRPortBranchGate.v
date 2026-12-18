From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData PCPortTypes RFPortJointImmWidths RFPortJointImmValue.
From NutFixed Require CSRPortParity CSRPortPCParity CSRPortBranchTypes CSRPortBranchSum CSRPortAlignSum.
Module CSRPortBranchGate.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.
Module Req:=MemoryDataRequest.MemoryDataRequest.
Definition loc:=[::37864;37904;38013;38057;38097;38101;38113;38119;38123;38133;38139;38143;38153;38159;38163;38173;38179;38183;38193;38199;38203;38213;48133;48150;48164;48180;48227;48235;48279;48287;59486;59493;59755;59762].
Definition ops:=[::lo_module_0_stmt_37864;lo_module_0_stmt_37904;lo_module_0_stmt_38013;lo_module_0_stmt_38057;lo_module_0_stmt_38097;lo_module_0_stmt_38101;lo_module_0_stmt_38113;lo_module_0_stmt_38119;lo_module_0_stmt_38123;lo_module_0_stmt_38133;lo_module_0_stmt_38139;lo_module_0_stmt_38143;lo_module_0_stmt_38153;lo_module_0_stmt_38159;lo_module_0_stmt_38163;lo_module_0_stmt_38173;lo_module_0_stmt_38179;lo_module_0_stmt_38183;lo_module_0_stmt_38193;lo_module_0_stmt_38199;lo_module_0_stmt_38203;lo_module_0_stmt_38213;lo_module_0_stmt_48133;lo_module_0_stmt_48150;lo_module_0_stmt_48164;lo_module_0_stmt_48180;lo_module_0_stmt_48227;lo_module_0_stmt_48235;lo_module_0_stmt_48279;lo_module_0_stmt_48287;lo_module_0_stmt_59486;lo_module_0_stmt_59493;lo_module_0_stmt_59755;lo_module_0_stmt_59762].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.
Definition offset s:=lsb (Store.acc 52564%num s)=false.
Definition supervisor s:=lsb (Store.acc 13541%num s)=false.
Definition obligation (s:Store.t) : Prop :=
 let p65261:=choose s 65265%num (offset s) True in
 let p65109:=choose s 65191%num p65261 True in
 let p65110:=choose s 65116%num True p65109 in
 let p65017:=choose s 65038%num p65110 p65109 in
 let p65030:=choose s 65032%num (offset s) p65017 in
 let p65018:=choose s 65028%num p65030 p65017 in
 let p64991:=choose s 65014%num p65018 p65017 in
 let p65006:=choose s 65008%num (offset s) p64991 in
 let p64992:=choose s 65004%num p65006 p64991 in
 let p64965:=choose s 64988%num p64992 p64991 in
 let p64980:=choose s 64982%num (offset s) p64965 in
 let p64966:=choose s 64978%num p64980 p64965 in
 let p64939:=choose s 64962%num p64966 p64965 in
 let p64954:=choose s 64956%num (offset s) p64939 in
 let p64940:=choose s 64952%num p64954 p64939 in
 let p64913:=choose s 64936%num p64940 p64939 in
 let p64928:=choose s 64930%num (offset s) p64913 in
 let p64914:=choose s 64926%num p64928 p64913 in
 let p64887:=choose s 64910%num p64914 p64913 in
 let p64902:=choose s 64904%num (offset s) p64887 in
 let p64888:=choose s 64900%num p64902 p64887 in
 let p56273:=choose s 64884%num p64888 p64887 in
 let p56258:=choose s 56275%num (offset s) p56273 in
 let p56239:=choose s 56254%num (offset s) p56258 in
 let p56223:=choose s 56241%num True p56239 in
 let p56161:=choose s 56219%num True p56223 in
 let p56162:=choose s 56178%num (offset s) p56161 in
 let p56104:=choose s 56163%num p56162 p56161 in
 let p56105:=choose s 56121%num (offset s) p56104 in
 let p45342:=choose s 56106%num p56105 p56104 in
 let p45343:=choose s 45354%num p45342 (supervisor s) in
 let p45113:=choose s 45344%num p45343 p45342 in
 let p45114:=choose s 45128%num True p45113 in
 let p19528:=choose s 45115%num p45114 p45113 in
 p19528.
Lemma bit a:extract 0 0 a=[::false] -> lsb a=false.
Proof. rewrite -(@low_as_extract 1 _ Logic.eq_refl). case:a=>[|[|] a];try reflexivity. by rewrite low_cons. Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Definition even v (P:Prop):=TE.vtyp v te=Fuint 64 /\ (P -> lsb (Store.acc v s)=false).
Lemma gate n c x y p q:
 List.In (@Snode VarOrder.T n (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y))) ops ->
 even x p -> even y q -> even n (choose s c p q).
Proof.
 move=> Here [A X] [B Y].
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ Here)) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y) s te A B) !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite A B in T V.
 change (Store.acc n s=C.fit (Fuint 64) (if is_zero (Store.acc c s) then Store.acc y s else Store.acc x s)) in V.
 split;first exact T. rewrite V CSRPortPCParity.CSRPortPCParity.fit /choose /active.
 case:(is_zero (Store.acc c s));[exact Y|exact X].
Qed.
Theorem transfer : lsb (Store.acc 19147%num s)=false -> lsb (Store.acc 20529%num s)=false ->
 obligation s -> lsb (Store.acc 19528%num s)=false.
Proof.
 move=> PC Machine.
 have Sum:offset s -> lsb (C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 19147%num s) (Store.acc 52564%num s)))=false.
 { move=> Off. apply bit. apply CSRPortParity.CSRPortParity.even. exact (Logic.eq_trans PC (Logic.eq_sym Off)). }
 have H20529:even 20529%num True.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 0 right;by left)). exact (fun _=>Machine). }
 have H56120:even 56120%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 1 right;by left)). rewrite (CSRPortBranchSum.CSRPortBranchSum.n56120 snap). exact Sum. }
 have H56177:even 56177%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 2 right;by left)). rewrite (CSRPortBranchSum.CSRPortBranchSum.n56177 snap). exact Sum. }
 have H56224:even 56224%num True.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 3 right;by left)). exact (fun _=>bit _ (CSRPortBranchSum.CSRPortBranchSum.n56224 snap)). }
 have H56240:even 56240%num True.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 4 right;by left)). exact (fun _=>bit _ (CSRPortBranchSum.CSRPortBranchSum.n56240 snap)). }
 have H56259:even 56259%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 5 right;by left)). rewrite (CSRPortBranchSum.CSRPortBranchSum.n56259 snap). exact Sum. }
 have H56274:even 56274%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 6 right;by left)). rewrite (CSRPortBranchSum.CSRPortBranchSum.n56274 snap). exact Sum. }
 have H64905:even 64905%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 7 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n64905 snap). exact Sum. }
 have H64931:even 64931%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 8 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n64931 snap). exact Sum. }
 have H64957:even 64957%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 9 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n64957 snap). exact Sum. }
 have H64983:even 64983%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 10 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n64983 snap). exact Sum. }
 have H65009:even 65009%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 11 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n65009 snap). exact Sum. }
 have H65033:even 65033%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 12 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n65033 snap). exact Sum. }
 have H65117:even 65117%num True.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 13 right;by left)). exact (fun _=>bit _ (CSRPortAlignSum.CSRPortAlignSum.jalr snap)). }
 have H65266:even 65266%num (offset s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 14 right;by left)). rewrite (CSRPortAlignSum.CSRPortAlignSum.n65266 snap). exact Sum. }
 have H19147:even 19147%num True.
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 15 right;by left)). exact (fun _=>PC). }
 have H13541:even 13541%num (supervisor s).
 { split;first exact (CSRPortBranchTypes.CSRPortBranchTypes.typed snap _ ltac:(do 16 right;by left)). exact (fun E=>E). }
 have H65261:=gate 65261%num 65265%num 65266%num 19147%num _ _ ltac:(do 0 right;by left) H65266 H19147.
 have H65109:=gate 65109%num 65191%num 65261%num 19147%num _ _ ltac:(do 1 right;by left) H65261 H19147.
 have H65110:=gate 65110%num 65116%num 65117%num 65109%num _ _ ltac:(do 2 right;by left) H65117 H65109.
 have H65017:=gate 65017%num 65038%num 65110%num 65109%num _ _ ltac:(do 3 right;by left) H65110 H65109.
 have H65030:=gate 65030%num 65032%num 65033%num 65017%num _ _ ltac:(do 4 right;by left) H65033 H65017.
 have H65018:=gate 65018%num 65028%num 65030%num 65017%num _ _ ltac:(do 5 right;by left) H65030 H65017.
 have H64991:=gate 64991%num 65014%num 65018%num 65017%num _ _ ltac:(do 6 right;by left) H65018 H65017.
 have H65006:=gate 65006%num 65008%num 65009%num 64991%num _ _ ltac:(do 7 right;by left) H65009 H64991.
 have H64992:=gate 64992%num 65004%num 65006%num 64991%num _ _ ltac:(do 8 right;by left) H65006 H64991.
 have H64965:=gate 64965%num 64988%num 64992%num 64991%num _ _ ltac:(do 9 right;by left) H64992 H64991.
 have H64980:=gate 64980%num 64982%num 64983%num 64965%num _ _ ltac:(do 10 right;by left) H64983 H64965.
 have H64966:=gate 64966%num 64978%num 64980%num 64965%num _ _ ltac:(do 11 right;by left) H64980 H64965.
 have H64939:=gate 64939%num 64962%num 64966%num 64965%num _ _ ltac:(do 12 right;by left) H64966 H64965.
 have H64954:=gate 64954%num 64956%num 64957%num 64939%num _ _ ltac:(do 13 right;by left) H64957 H64939.
 have H64940:=gate 64940%num 64952%num 64954%num 64939%num _ _ ltac:(do 14 right;by left) H64954 H64939.
 have H64913:=gate 64913%num 64936%num 64940%num 64939%num _ _ ltac:(do 15 right;by left) H64940 H64939.
 have H64928:=gate 64928%num 64930%num 64931%num 64913%num _ _ ltac:(do 16 right;by left) H64931 H64913.
 have H64914:=gate 64914%num 64926%num 64928%num 64913%num _ _ ltac:(do 17 right;by left) H64928 H64913.
 have H64887:=gate 64887%num 64910%num 64914%num 64913%num _ _ ltac:(do 18 right;by left) H64914 H64913.
 have H64902:=gate 64902%num 64904%num 64905%num 64887%num _ _ ltac:(do 19 right;by left) H64905 H64887.
 have H64888:=gate 64888%num 64900%num 64902%num 64887%num _ _ ltac:(do 20 right;by left) H64902 H64887.
 have H56273:=gate 56273%num 64884%num 64888%num 64887%num _ _ ltac:(do 21 right;by left) H64888 H64887.
 have H56258:=gate 56258%num 56275%num 56274%num 56273%num _ _ ltac:(do 22 right;by left) H56274 H56273.
 have H56239:=gate 56239%num 56254%num 56259%num 56258%num _ _ ltac:(do 23 right;by left) H56259 H56258.
 have H56223:=gate 56223%num 56241%num 56240%num 56239%num _ _ ltac:(do 24 right;by left) H56240 H56239.
 have H56161:=gate 56161%num 56219%num 56224%num 56223%num _ _ ltac:(do 25 right;by left) H56224 H56223.
 have H56162:=gate 56162%num 56178%num 56177%num 56161%num _ _ ltac:(do 26 right;by left) H56177 H56161.
 have H56104:=gate 56104%num 56163%num 56162%num 56161%num _ _ ltac:(do 27 right;by left) H56162 H56161.
 have H56105:=gate 56105%num 56121%num 56120%num 56104%num _ _ ltac:(do 28 right;by left) H56120 H56104.
 have H45342:=gate 45342%num 56106%num 56105%num 56104%num _ _ ltac:(do 29 right;by left) H56105 H56104.
 have H45343:=gate 45343%num 45354%num 45342%num 13541%num _ _ ltac:(do 30 right;by left) H45342 H13541.
 have H45113:=gate 45113%num 45344%num 45343%num 45342%num _ _ ltac:(do 31 right;by left) H45343 H45342.
 have H45114:=gate 45114%num 45128%num 20529%num 45113%num _ _ ltac:(do 32 right;by left) H20529 H45113.
 have H19528:=gate 19528%num 45115%num 45114%num 45113%num _ _ ltac:(do 33 right;by left) H45114 H45113.
 exact (proj2 H19528).
Qed.
End Snap.
Print Assumptions transfer.
End CSRPortBranchGate.
