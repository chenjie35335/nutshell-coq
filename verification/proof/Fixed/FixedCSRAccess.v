From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRPermit FixedCSRImplemented
 FixedCSRSelect FixedCSRWriterBindings FixedCSRWriter.
Module FixedCSRAccess.
Import FixedCSRWriterBindings.FixedCSRWriterBindings FixedCSRWriter.FixedCSRWriter.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation plain := FixedCSRImplemented.FixedCSRImplemented.plain.
Local Notation legal := FixedCSRPermit.FixedCSRPermit.legal.
Local Notation nonzero := FixedCSRPermit.FixedCSRPermit.nonzero.
Local Notation implemented := FixedCSRImplemented.FixedCSRImplemented.port.
Local Notation writer := FixedCSRImplemented.FixedCSRImplemented.writer.
Local Notation op := FixedCSRSelect.FixedCSRSelect.op.
Local Notation active := FixedCSRSelect.FixedCSRSelect.active.
Local Notation insufficient := (@FixedCSRPermit.FixedCSRPermit.insufficient).
Definition matchMScratch f := match f with | RW=>(41420%num) | RS=>(29311%num) | RC=>(27141%num) | RWI=>(24936%num) | RSI=>(22774%num) | RCI=>(20442%num) end.
Definition matchSScratch f := match f with | RW=>(31193%num) | RS=>(28586%num) | RC=>(26416%num) | RWI=>(24211%num) | RSI=>(22049%num) | RCI=>(19717%num) end.
Definition matchPmpCfg0 f := match f with | RW=>(37317%num) | RS=>(29034%num) | RC=>(26864%num) | RWI=>(24659%num) | RSI=>(22497%num) | RCI=>(20165%num) end.
Definition matchPmpCfg1 f := match f with | RW=>(37246%num) | RS=>(29029%num) | RC=>(26859%num) | RWI=>(24654%num) | RSI=>(22492%num) | RCI=>(20160%num) end.
Definition matchPmpCfg2 f := match f with | RW=>(37175%num) | RS=>(29024%num) | RC=>(26854%num) | RWI=>(24649%num) | RSI=>(22487%num) | RCI=>(20155%num) end.
Definition matchPmpCfg3 f := match f with | RW=>(37104%num) | RS=>(29019%num) | RC=>(26849%num) | RWI=>(24644%num) | RSI=>(22482%num) | RCI=>(20150%num) end.
Definition matchPmpAddr0 f := match f with | RW=>(36181%num) | RS=>(28954%num) | RC=>(26784%num) | RWI=>(24579%num) | RSI=>(22417%num) | RCI=>(20085%num) end.
Definition matchPmpAddr1 f := match f with | RW=>(36110%num) | RS=>(28949%num) | RC=>(26779%num) | RWI=>(24574%num) | RSI=>(22412%num) | RCI=>(20080%num) end.
Definition matchPmpAddr2 f := match f with | RW=>(36039%num) | RS=>(28944%num) | RC=>(26774%num) | RWI=>(24569%num) | RSI=>(22407%num) | RCI=>(20075%num) end.
Definition matchPmpAddr3 f := match f with | RW=>(35968%num) | RS=>(28939%num) | RC=>(26769%num) | RWI=>(24564%num) | RSI=>(22402%num) | RCI=>(20070%num) end.
Definition matchSTVec f := match f with | RW=>(31477%num) | RS=>(28606%num) | RC=>(26436%num) | RWI=>(24231%num) | RSI=>(22069%num) | RCI=>(19737%num) end.
Definition matchSCounterEn f := match f with | RW=>(31406%num) | RS=>(28601%num) | RC=>(26431%num) | RWI=>(24226%num) | RSI=>(22064%num) | RCI=>(19732%num) end.
Definition compare f := match f with | MScratch=>matchMScratch | SScratch=>matchSScratch | PmpCfg0=>matchPmpCfg0 | PmpCfg1=>matchPmpCfg1 | PmpCfg2=>matchPmpCfg2 | PmpCfg3=>matchPmpCfg3 | PmpAddr0=>matchPmpAddr0 | PmpAddr1=>matchPmpAddr1 | PmpAddr2=>matchPmpAddr2 | PmpAddr3=>matchPmpAddr3 | STVec=>matchSTVec | SCounterEn=>matchSCounterEn end.
Definition indices f := match f with | MScratch=>[::63537;63544;63551;63558;63565;63525] | SScratch=>[::74686;74693;74700;74707;74714;74674] | PmpCfg0=>[::68050;68057;68064;68071;68078;68038] | PmpCfg1=>[::68127;68134;68141;68148;68155;68115] | PmpCfg2=>[::68204;68211;68218;68225;68232;68192] | PmpCfg3=>[::68281;68288;68295;68302;68309;68269] | PmpAddr0=>[::69282;69289;69296;69303;69310;69270] | PmpAddr1=>[::69359;69366;69373;69380;69387;69347] | PmpAddr2=>[::69436;69443;69450;69457;69464;69424] | PmpAddr3=>[::69513;69520;69527;69534;69541;69501] | STVec=>[::74378;74385;74392;74399;74406;74366] | SCounterEn=>[::74455;74462;74469;74476;74483;74443] end.
Definition value_code k := from_nat 12 (address k).
Definition eq_gate k f := @Snode VarOrder.T (compare k f)
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T 19671%num) (@Econst VarOrder.T (Fuint 12) (value_code k))).
Definition controls k f :=
 [::op f;legal f] ++ (match f with RW|RWI=>[::]|_=>[::nonzero f] end)
 ++ [::implemented (writer f);compare k f].
Lemma layout k f : map snd (stages (row k f)) = controls k f.
Proof. by destruct k,f. Qed.
Lemma locations k : select (indices k) = map (eq_gate k) order.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma bounds k : let n:=size lo_module_0_stmts in all (fun i=>i<n) (indices k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp indices row.
Lemma compare_member k f : List.In (eq_gate k f) lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ (indices k)).
 - move=> i X. exact (N.all_list_member _ _ _ _ (bounds k) X).
 - change (List.In (eq_gate k f) (select (indices k))). rewrite (locations k). exact (List.in_map (eq_gate k) order f (listed f)).
Qed.
Definition requests s f := match f with RW|RWI=>true | _=>Store.acc 26367%num s != zeros 5 end.
Definition issue s k f := active s f && ~~ insufficient s && requests s f && (Store.acc 19671%num s == value_code k).
Lemma go_map s xs : go s xs = all (live s) (map snd xs).
Proof. by rewrite all_map. Qed.
Lemma equal12 x y : size x = 12 -> size y = 12 -> run_binop (Bcomp Beq) 12 12 x (literal 12 y)=[::x==y].
Proof.
 move=> X Y. rewrite /literal Y subnn zext0.
 change (C.fit (Fuint 1) [::zext (maxn (size x) (size y)-size x) x == zext (maxn (size x) (size y)-size y) y] = [::x==y]).
 rewrite X Y maxnn subnn !zext0. by case:(_ == _).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem checked k f n : List.In n plain -> Store.acc 19671%num s=from_nat 12 n ->
 go s (stages (row k f)) = issue s k f.
Proof.
 move=> In Addr.
 have [A Size]:=FixedCSRGuards.FixedCSRGuards.address snap.
 have [P [H Z]]:=FixedCSRGuards.FixedCSRGuards.actual snap f n In Addr.
 have E:=nodes snap _ _ (compare_member k f).
 have G:=rhs _ _ _ _ _ _ _ _ _ _ E A.
 rewrite (equal12 _ _ Size (size_from_nat 12 (address k))) in G.
 have O:=FixedCSRSelect.FixedCSRSelect.actual snap f.
 rewrite go_map layout /controls /issue.
 have flag b : ~~ is_zero [::b] = b by destruct b.
 destruct f;cbn [cat all requests];rewrite /live O P H G ?Z;
 rewrite !flag !andbT; by rewrite !andbA ?andbT.
Qed.
Theorem blocked k n : List.In n plain -> Store.acc 19671%num s=from_nat 12 n ->
 insufficient s=true -> data s (root k) = data s (old k).
Proof.
 move=> In Addr Denied.
 have Hold f : data s (entry (row k f))=data s (previous k f).
 { rewrite (selected snap k f) (checked k f n In Addr) /issue Denied andbF. reflexivity. }
 rewrite (enabled snap k).
 have E:=Hold RCI. cbn [previous] in E.
 rewrite E (Hold RSI). cbn [previous]. rewrite (Hold RWI). cbn [previous].
 rewrite (Hold RC). cbn [previous]. rewrite (Hold RS). cbn [previous].
 rewrite (Hold RW). cbn [previous]. by case:(live s _).
Qed.
End Runtime.
Print Assumptions checked.
Print Assumptions blocked.
End FixedCSRAccess.
