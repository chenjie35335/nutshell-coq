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
From NutFixed Require Import CSRPortData CSRPortAbsentTypes CSRPortDecode.
Module CSRPortAbsentNodes.
Module M:=CSRPortAbsentTypes.CSRPortAbsentTypes.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Definition invalid (word:bits) (entry:nat*nat):= ~~testL 12 entry.1 (from_nat entry.1 entry.2) word.
Definition addresses:=[::(9,322);(10,928);(9,262);(10,835);(10,833);(12,3860);(10,832);(10,929);(12,3859);(10,946);(10,771);(10,931);(12,2818);(10,836);(10,944);(12,2816);(10,768);(10,769);(9,323);(10,947);(12,2817);(10,772);(10,773);(9,256);(9,324);(9,260);(12,3857);(10,774);(10,834);(9,321);(9,261);(10,770);(9,320);(10,930);(10,945);(9,384);(12,3858)].
Definition absent word:=all (invalid word) addresses.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma combine (b tail:bool) :
 C.fit (Fuint 1) (if b then [::false] else [::tail])=[::~~b && tail].
Proof. by destruct b,tail. Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Local Notation word:=(Store.acc 78898%num s).
Definition v79009:=invalid word (12,3858) && true.
Lemma e79009:Store.acc 79009%num s=[::v79009].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20261 ltac:(do 37 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20262 ltac:(do 38 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 3858) word) true).
Qed.
Definition v79007:=invalid word (9,384) && v79009.
Lemma e79007:Store.acc 79007%num s=[::v79007].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20263 ltac:(do 36 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20264 ltac:(do 39 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t79009 snap) (e79009) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 384) word) v79009).
Qed.
Definition v79005:=invalid word (10,945) && v79007.
Lemma e79005:Store.acc 79005%num s=[::v79005].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20265 ltac:(do 35 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20266 ltac:(do 40 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t79007 snap) (e79007) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 945) word) v79007).
Qed.
Definition v79003:=invalid word (10,930) && v79005.
Lemma e79003:Store.acc 79003%num s=[::v79003].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20267 ltac:(do 34 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20268 ltac:(do 41 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t79005 snap) (e79005) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 930) word) v79005).
Qed.
Definition v79001:=invalid word (9,320) && v79003.
Lemma e79001:Store.acc 79001%num s=[::v79001].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20269 ltac:(do 33 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20270 ltac:(do 42 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t79003 snap) (e79003) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 320) word) v79003).
Qed.
Definition v78999:=invalid word (10,770) && v79001.
Lemma e78999:Store.acc 78999%num s=[::v78999].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20271 ltac:(do 32 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20272 ltac:(do 43 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t79001 snap) (e79001) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 770) word) v79001).
Qed.
Definition v78997:=invalid word (9,261) && v78999.
Lemma e78997:Store.acc 78997%num s=[::v78997].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20273 ltac:(do 31 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20274 ltac:(do 44 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78999 snap) (e78999) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 261) word) v78999).
Qed.
Definition v78995:=invalid word (9,321) && v78997.
Lemma e78995:Store.acc 78995%num s=[::v78995].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20275 ltac:(do 30 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20276 ltac:(do 45 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78997 snap) (e78997) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 321) word) v78997).
Qed.
Definition v78993:=invalid word (10,834) && v78995.
Lemma e78993:Store.acc 78993%num s=[::v78993].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20277 ltac:(do 29 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20278 ltac:(do 46 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78995 snap) (e78995) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 834) word) v78995).
Qed.
Definition v78991:=invalid word (10,774) && v78993.
Lemma e78991:Store.acc 78991%num s=[::v78991].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20279 ltac:(do 28 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20280 ltac:(do 47 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78993 snap) (e78993) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 774) word) v78993).
Qed.
Definition v78989:=invalid word (12,3857) && v78991.
Lemma e78989:Store.acc 78989%num s=[::v78989].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20281 ltac:(do 27 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20282 ltac:(do 48 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78991 snap) (e78991) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 3857) word) v78991).
Qed.
Definition v78987:=invalid word (9,260) && v78989.
Lemma e78987:Store.acc 78987%num s=[::v78987].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20283 ltac:(do 26 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20284 ltac:(do 49 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78989 snap) (e78989) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 260) word) v78989).
Qed.
Definition v78985:=invalid word (9,324) && v78987.
Lemma e78985:Store.acc 78985%num s=[::v78985].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20285 ltac:(do 25 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20286 ltac:(do 50 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78987 snap) (e78987) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 324) word) v78987).
Qed.
Definition v78983:=invalid word (9,256) && v78985.
Lemma e78983:Store.acc 78983%num s=[::v78983].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20287 ltac:(do 24 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20288 ltac:(do 51 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78985 snap) (e78985) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 256) word) v78985).
Qed.
Definition v78981:=invalid word (10,773) && v78983.
Lemma e78981:Store.acc 78981%num s=[::v78981].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20289 ltac:(do 23 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20290 ltac:(do 52 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78983 snap) (e78983) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 773) word) v78983).
Qed.
Definition v78979:=invalid word (10,772) && v78981.
Lemma e78979:Store.acc 78979%num s=[::v78979].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20291 ltac:(do 22 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20292 ltac:(do 53 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78981 snap) (e78981) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 772) word) v78981).
Qed.
Definition v78977:=invalid word (12,2817) && v78979.
Lemma e78977:Store.acc 78977%num s=[::v78977].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20293 ltac:(do 21 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20294 ltac:(do 54 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78979 snap) (e78979) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 2817) word) v78979).
Qed.
Definition v78975:=invalid word (10,947) && v78977.
Lemma e78975:Store.acc 78975%num s=[::v78975].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20295 ltac:(do 20 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20296 ltac:(do 55 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78977 snap) (e78977) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 947) word) v78977).
Qed.
Definition v78973:=invalid word (9,323) && v78975.
Lemma e78973:Store.acc 78973%num s=[::v78973].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20297 ltac:(do 19 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20298 ltac:(do 56 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78975 snap) (e78975) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 323) word) v78975).
Qed.
Definition v78971:=invalid word (10,769) && v78973.
Lemma e78971:Store.acc 78971%num s=[::v78971].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20299 ltac:(do 18 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20300 ltac:(do 57 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78973 snap) (e78973) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 769) word) v78973).
Qed.
Definition v78969:=invalid word (10,768) && v78971.
Lemma e78969:Store.acc 78969%num s=[::v78969].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20301 ltac:(do 17 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20302 ltac:(do 58 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78971 snap) (e78971) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 768) word) v78971).
Qed.
Definition v78967:=invalid word (12,2816) && v78969.
Lemma e78967:Store.acc 78967%num s=[::v78967].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20303 ltac:(do 16 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20304 ltac:(do 59 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78969 snap) (e78969) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 2816) word) v78969).
Qed.
Definition v78965:=invalid word (10,944) && v78967.
Lemma e78965:Store.acc 78965%num s=[::v78965].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20305 ltac:(do 15 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20306 ltac:(do 60 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78967 snap) (e78967) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 944) word) v78967).
Qed.
Definition v78963:=invalid word (10,836) && v78965.
Lemma e78963:Store.acc 78963%num s=[::v78963].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20307 ltac:(do 14 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20308 ltac:(do 61 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78965 snap) (e78965) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 836) word) v78965).
Qed.
Definition v78961:=invalid word (12,2818) && v78963.
Lemma e78961:Store.acc 78961%num s=[::v78961].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20309 ltac:(do 13 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20310 ltac:(do 62 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78963 snap) (e78963) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 2818) word) v78963).
Qed.
Definition v78959:=invalid word (10,931) && v78961.
Lemma e78959:Store.acc 78959%num s=[::v78959].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20311 ltac:(do 12 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20312 ltac:(do 63 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78961 snap) (e78961) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 931) word) v78961).
Qed.
Definition v78957:=invalid word (10,771) && v78959.
Lemma e78957:Store.acc 78957%num s=[::v78957].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20313 ltac:(do 11 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20314 ltac:(do 64 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78959 snap) (e78959) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 771) word) v78959).
Qed.
Definition v78955:=invalid word (10,946) && v78957.
Lemma e78955:Store.acc 78955%num s=[::v78955].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20315 ltac:(do 10 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20316 ltac:(do 65 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78957 snap) (e78957) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 946) word) v78957).
Qed.
Definition v78953:=invalid word (12,3859) && v78955.
Lemma e78953:Store.acc 78953%num s=[::v78953].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20317 ltac:(do 9 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20318 ltac:(do 66 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78955 snap) (e78955) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 3859) word) v78955).
Qed.
Definition v78951:=invalid word (10,929) && v78953.
Lemma e78951:Store.acc 78951%num s=[::v78951].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20319 ltac:(do 8 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20320 ltac:(do 67 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78953 snap) (e78953) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 929) word) v78953).
Qed.
Definition v78949:=invalid word (10,832) && v78951.
Lemma e78949:Store.acc 78949%num s=[::v78949].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20321 ltac:(do 7 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20322 ltac:(do 68 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78951 snap) (e78951) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 832) word) v78951).
Qed.
Definition v78947:=invalid word (12,3860) && v78949.
Lemma e78947:Store.acc 78947%num s=[::v78947].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20323 ltac:(do 6 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20324 ltac:(do 69 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78949 snap) (e78949) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 12 (from_nat 12 3860) word) v78949).
Qed.
Definition v78945:=invalid word (10,833) && v78947.
Lemma e78945:Store.acc 78945%num s=[::v78945].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20325 ltac:(do 5 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20326 ltac:(do 70 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78947 snap) (e78947) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 833) word) v78947).
Qed.
Definition v78943:=invalid word (10,835) && v78945.
Lemma e78943:Store.acc 78943%num s=[::v78943].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20327 ltac:(do 4 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20328 ltac:(do 71 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78945 snap) (e78945) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 835) word) v78945).
Qed.
Definition v78941:=invalid word (9,262) && v78943.
Lemma e78941:Store.acc 78941%num s=[::v78941].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20329 ltac:(do 3 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20330 ltac:(do 72 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78943 snap) (e78943) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 262) word) v78943).
Qed.
Definition v78939:=invalid word (10,928) && v78941.
Lemma e78939:Store.acc 78939%num s=[::v78939].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20331 ltac:(do 2 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20332 ltac:(do 73 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78941 snap) (e78941) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 10 (from_nat 10 928) word) v78941).
Qed.
Definition v78533:=invalid word (9,322) && v78939.
Lemma e78533:Store.acc 78533%num s=[::v78533].
Proof.
 have Eq:=CSRPortDecode.CSRPortDecode.left _ _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20333 ltac:(do 1 right;by left))) (M.t78898 snap).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20334 ltac:(do 74 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (M.t78939 snap) (e78939) in V.
 rewrite Eq in V. rewrite V. exact (combine (testL 12 9 (from_nat 9 322) word) v78939).
Qed.
Theorem actual:Store.acc 78533%num s=[::absent word].
Proof. exact e78533. Qed.
End Snap.
Print Assumptions actual.
End CSRPortAbsentNodes.
