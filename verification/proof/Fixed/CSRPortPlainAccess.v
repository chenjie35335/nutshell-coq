From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import CSRPortPlainMatch CSRPortPlainEnable CSRPortWritePolicy CSRPortOpcode
 FixedCSRCommon FixedCSRGuards FixedCSRPermit FixedCSRImplemented CSRPortPrivCheck CSRPortTransaction CSRPortData DUTAdd64Cone.
Module CSRPortPlainAccess.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortWritePolicy.CSRPortWritePolicy CSRPortPlainMatch.CSRPortPlainMatch CSRPortPlainEnable.CSRPortPlainEnable
 FixedCSRImplemented.FixedCSRImplemented CSRPortTransaction.CSRPortTransaction.
Definition requests_write f s := match f with RW | RWI=>true | _=>Store.acc 26367%num s != zeros 5 end.
Definition mapped f := match f with
 | RW=>FixedCSRCommon.FixedCSRCommon.RW | RS=>FixedCSRCommon.FixedCSRCommon.RS
 | RC=>FixedCSRCommon.FixedCSRCommon.RC | RWI=>FixedCSRCommon.FixedCSRCommon.RWI
 | RSI=>FixedCSRCommon.FixedCSRCommon.RSI | RCI=>FixedCSRCommon.FixedCSRCommon.RCI end.
Definition denied (s:Store.t) := @FixedCSRPermit.FixedCSRPermit.insufficient s.
Definition privilege_prior (x y:Store.t) := Store.acc 76658%num x = Store.acc 19164%num y.
Lemma access {choices phase states state te} (snap:S.snapshot choices phase states state te) f n :
 let s:=C.current_values state in
 List.In n plain -> Store.acc 19671%num s = from_nat 12 n ->
 permit f s = (~~denied s && requests_write f s).
Proof.
 move=> s Member Addr.
 have [L [I V]]:=FixedCSRGuards.FixedCSRGuards.actual snap (mapped f) n Member Addr.
 have flag b:~~is_zero [::b]=b by destruct b.
 unfold s in *. destruct f;cbn [mapped FixedCSRPermit.FixedCSRPermit.legal
   FixedCSRImplemented.FixedCSRImplemented.port FixedCSRImplemented.FixedCSRImplemented.writer
   FixedCSRPermit.FixedCSRPermit.nonzero] in L,I,V;
 unfold permit,active;rewrite L I ?V !flag ?andbT;reflexivity.
Qed.
Print Assumptions access.
Lemma selected_address s n : size (Store.acc 19671%num s) = 12 ->
 hit s n = true -> Store.acc 19671%num s = from_nat 12 n.
Proof.
 move=> Len. rewrite /hit /testR /literal size_from_nat subnn zext0.
 set a := Store.acc 19671%num s. set b:=from_nat 12 n.
 have B:size b = 12 by rewrite /b size_from_nat.
 change (~~is_zero (LoCircuit.LoCircuit.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b]) = true -> a=b).
 change (size a = 12) in Len. rewrite Len B maxnn subnn !zext0.
 case Eq:(a==b); first by move=> _;exact (eqP Eq). discriminate.
Qed.
Definition zero_operand x y f v := match f with
 | RS | RC => Store.acc 76944%num x = read x v /\ Store.acc 30773%num y = zeros 64
 | RSI | RCI => Store.acc 76944%num x = read x v
 | _ => True end.
Definition source_access x y f v n := Store.acc 19671%num y = from_nat 12 n ->
 size (Store.acc 76658%num x) = 2 /\ privilege_prior x y /\ (Store.acc 26367%num y = zeros 5 -> zero_operand x y f v).
Lemma silent f x y v : reads f x y -> requests_write f y = false ->
 (Store.acc 26367%num y = zeros 5 -> zero_operand x y f v) -> suppressed x y f v.
Proof.
 destruct f; cbn [reads requests_write zero_operand suppressed]; try discriminate.
 all: move=> R Z H; have Zero:=elimT eqP (negbFE Z); specialize (H Zero).
 - exact (conj (Logic.eq_trans (Logic.eq_sym (proj2 R)) (proj1 H)) (proj2 H)).
 - exact (conj (Logic.eq_trans (Logic.eq_sym (proj2 R)) (proj1 H)) (proj2 H)).
 - exact (conj (Logic.eq_trans (Logic.eq_sym R) H) Zero).
 - exact (conj (Logic.eq_trans (Logic.eq_sym R) H) Zero).
Qed.
Theorem derive {choices phase states state te} (snap:S.snapshot choices phase states state te) x f v n :
 let y:=C.current_values state in
 List.In n plain -> ordinary n -> issued x -> Store.acc 8367%num x = from_nat 3 3 ->
 size (Store.acc 19671%num y) = 12 -> size (Store.acc 26367%num y) = 5 ->
 reads f x y -> matched f x y -> source_access x y f v n ->
 eligible x y f v n.
Proof.
 move=> y Member Plain Issue Unit Len Size Read [Address [Op _]] Allowed Hit.
 have Addr:=selected_address y n Len Hit.
 have [Width [Prior Zero]]:=Allowed Addr.
 have P:=access snap f n Member Addr.
 case Bad:(denied y).
 - have Ins:ltB (Store.acc 76658%num x) (extract 9 8 (Store.acc 78898%num x)) = true.
   { unfold privilege_prior in Prior. rewrite Address Prior. exact Bad. }
   left. rewrite P Bad /enabled (CSRPortPrivCheck.CSRPortPrivCheck.blocked_write x Width Ins).
   by case:(active x 76042%num).
 have Priv:privileged x n.
 { split;first exact Width. unfold privilege_prior in Prior. rewrite Prior -Addr. exact Bad. }
 have EN:=CSRPortPlainEnable.CSRPortPlainEnable.legal x n f Issue Priv Plain Unit Op (Logic.eq_trans Address Addr).
 have True:enabled x = true by rewrite /enabled /active (proj2 (proj2 Issue)) EN.
 change (permit f y = (~~denied y && requests_write f y)) in P. rewrite Bad /= in P.
 case Req:(requests_write f y).
 - left. by rewrite True P Req.
 - right. exact (conj True (conj (Logic.eq_trans P Req) (silent _ _ _ _ Read Req Zero))).
Qed.
Print Assumptions derive.
End CSRPortPlainAccess.
