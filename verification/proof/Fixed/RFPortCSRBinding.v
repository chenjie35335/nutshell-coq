From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutFixed Require Import RFPortCSRDUT RFPortCSRWidths.
Module DUTFields.
Import CSRRead.
Module W := CSRWidths.
Definition check_field f w := if f is Wire x then W.certified x w else
 if f is Lit n _ then n==w else false.
End DUTFields.
Module CSRBinding.
Import CSRRead DUTFields.
Module D := CSRDUT.
Definition entries := [::D.R [:: false; true; false; false; false; false; true; false; true] 79298%num 79294%num 79295%num 79297%num 76575%num (Wire 79299%num);
 D.R [:: false; false; false; false; false; true; false; true; true; true] 79303%num 79296%num 79300%num 79302%num 76563%num (Wire 79304%num);
 D.R [:: false; true; true; false; false; false; false; false; true] 79308%num 79301%num 79305%num 79307%num 76577%num (Wire 79309%num);
 D.R [:: true; true; false; false; false; false; true; false; true; true] 79313%num 79306%num 79310%num 79312%num 76579%num (Wire 79314%num);
 D.R [:: true; false; false; false; false; false; true; false; true; true] 79318%num 79311%num 79315%num 79317%num 76583%num (Wire 79319%num);
 D.R [:: false; false; true; false; true; false; false; false; true; true; true; true] 79323%num 79316%num 79320%num 79322%num 76601%num (Wire 79324%num);
 D.R [:: false; false; false; false; false; false; true; false; true; true] 79328%num 79321%num 79325%num 79327%num 76597%num (Wire 79329%num);
 D.R [:: true; false; false; false; false; true; false; true; true; true] 79333%num 79326%num 79330%num 79332%num 76561%num (Wire 79334%num);
 D.R [:: true; true; false; false; true; false; false; false; true; true; true; true] 79338%num 79331%num 79335%num 79337%num 76603%num (Wire 79339%num);
 D.R [:: false; true; false; false; true; true; false; true; true; true] 79343%num 79336%num 79340%num 79342%num 76551%num (Wire 79344%num);
 D.R [:: true; true; false; false; false; false; false; false; true; true] 79348%num 79341%num 79345%num 79347%num 76589%num (Wire 79349%num);
 D.R [:: true; true; false; false; false; true; false; true; true; true] 79353%num 79346%num 79350%num 79352%num 76557%num (Wire 79354%num);
 D.R [:: false; true; false; false; false; false; false; false; true; true; false; true] 79358%num 79351%num 79355%num 79357%num 76652%num (Wire 79359%num);
 D.R [:: false; false; true; false; false; false; true; false; true; true] 79363%num 79356%num 79360%num 79362%num 79365%num (Wire 79364%num);
 D.R [:: false; false; false; false; true; true; false; true; true; true] 79369%num 79361%num 79366%num 79368%num 76555%num (Wire 79370%num);
 D.R [:: false; false; false; false; false; false; false; false; true; true; false; true] 79374%num 79367%num 79371%num 79373%num 76656%num (Wire 79375%num);
 D.R [:: false; false; false; false; false; false; false; false; true; true] 79379%num 79372%num 79376%num 79378%num 76599%num (Wire 79380%num);
 D.R [:: true; false; false; false; false; false; false; false; true; true] 79384%num 79377%num 79381%num 79383%num 76609%num (Wire 79385%num);
 D.R [:: true; true; false; false; false; false; true; false; true] 79389%num 79382%num 79386%num 79388%num 76569%num (Wire 79390%num);
 D.R [:: true; true; false; false; true; true; false; true; true; true] 79394%num 79387%num 79391%num 79393%num 76549%num (Wire 79395%num);
 D.R [:: true; false; false; false; false; false; false; false; true; true; false; true] 79399%num 79392%num 79396%num 79398%num 76654%num (Wire 79400%num);
 D.R [:: false; false; true; false; false; false; false; false; true; true] 79404%num 79397%num 79401%num 79403%num 76585%num (Wire 79405%num);
 D.R [:: true; false; true; false; false; false; false; false; true; true] 79409%num 79402%num 79406%num 79408%num 76595%num (Wire 79410%num);
 D.R [:: false; false; false; false; false; false; false; false; true] 79414%num 79407%num 79411%num 79413%num 76599%num (Wire 79415%num);
 D.R [:: false; false; true; false; false; false; true; false; true] 79419%num 79412%num 79416%num 79418%num 79420%num (Lit 10 [:: false; true; false; false; false; true; false; false; false; true]);
 D.R [:: false; false; true; false; false; false; false; false; true] 79424%num 79417%num 79421%num 79423%num 76585%num (Lit 10 [:: false; true; false; false; false; true; false; false; false; true]);
 D.R [:: true; false; false; false; true; false; false; false; true; true; true; true] 79428%num 79422%num 79425%num 79427%num 76607%num (Wire 79429%num);
 D.R [:: false; true; true; false; false; false; false; false; true; true] 79433%num 79426%num 79430%num 79432%num 76593%num (Wire 79434%num);
 D.R [:: false; true; false; false; false; false; true; false; true; true] 79438%num 79431%num 79435%num 79437%num 76581%num (Wire 79439%num);
 D.R [:: true; false; false; false; false; false; true; false; true] 79443%num 79436%num 79440%num 79442%num 76571%num (Wire 79444%num);
 D.R [:: true; false; true; false; false; false; false; false; true] 79448%num 79441%num 79445%num 79447%num 76573%num (Wire 79449%num);
 D.R [:: false; true; false; false; false; false; false; false; true; true] 79453%num 79446%num 79450%num 79452%num 76591%num (Wire 79454%num);
 D.R [:: false; false; false; false; false; false; true; false; true] 79458%num 79451%num 79455%num 79457%num 76567%num (Wire 79459%num);
 D.R [:: false; true; false; false; false; true; false; true; true; true] 79463%num 79456%num 79460%num 79462%num 76559%num (Wire 79464%num);
 D.R [:: true; false; false; false; true; true; false; true; true; true] 79468%num 79461%num 79465%num 79467%num 76553%num (Wire 79469%num);
 D.R [:: false; false; false; false; false; false; false; true; true] 79473%num 79466%num 79470%num 79472%num 76565%num (Wire 79474%num);
 D.R [:: false; true; false; false; true; false; false; false; true; true; true; true] 79476%num 79471%num 79471%num 79475%num 76605%num (Wire 79477%num)].
Definition checked_row r :=
 W.certified (D.raw r) (D.rw r) && check_field (D.mask r) (D.mw (D.mask r)) &&
 (maxn (D.rw r) (D.mw (D.mask r))==D.pw r).
Lemma located : D.bound 78898%num entries && uniq (map D.code entries) && all checked_row entries.
Proof. vm_compute. reflexivity. Qed.
Lemma address_ty : W.certified 78898%num 12 && W.certified 19671%num 12.
Proof. vm_compute. reflexivity. Qed.
Lemma address_node : hit 78898%num (@Eprim_unop VarOrder.T (Uextr 11 0) (ref 76038%num)) &&
 hit 19671%num (ref 70141%num).
Proof. vm_compute. reflexivity. Qed.
Lemma link1 : hit 76944%num (ref 79293%num) && hit 79293%num (ref 79294%num).
Proof. vm_compute. reflexivity. Qed.
Lemma route : chain S.table S.base regs 64 8857%num 76944%num [::23190;22561].
Proof. vm_compute. reflexivity. Qed.
Definition choice s := D.lookup (Store.acc 78898%num s) entries.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.pending C.type_env regs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma tw f w : check_field f w -> E.type_of_fexpr (body f) te=Fuint w.
Proof.
 case:f=>[x|n b]; first exact (W.width snap x w).
 by move/eqP=>->.
Qed.
Lemma sizes x e w : hit x e -> W.certified x w -> size (Store.acc x s)=w.
Proof.
 move=> H Wc. have [Ty [word [_ V]]]:=S.nodes snap _ _ (find_member _ H).
 by rewrite V -Ty (W.width snap _ _ Wc) T.fit_uint_low size_low.
Qed.
Lemma address : TE.vtyp 19671%num te=Fuint 12 /\ size (Store.acc 19671%num s) = 12.
Proof.
 have [_ Wc]:=andP address_ty. have [_ H]:=andP address_node.
 split; [exact (W.width snap _ _ Wc)|exact (sizes _ _ _ H Wc)].
Qed.
Lemma ports : List.Forall (D.adequate te) entries.
Proof.
 have [_ Columns]:=andP located.
 apply List.Forall_forall. move=> r I.
 have [/andP [A B] /eqP Le]:=andP (N.all_list_member _ _ _ _ Columns I).
 split; first exact (W.width snap _ _ A). split; [exact (tw _ _ B)|exact Le].
Qed.
Lemma alias x y : hit x (ref y) -> shape te y ->
 shape te x /\ Store.acc x s=low 64 (Store.acc y s).
Proof.
 move=> H Wc. have [Ty V]:=read snap _ _ H Logic.eq_refl.
 unfold shape in *. cbn [ref E.type_of_fexpr] in Ty,V.
 rewrite Wc in Ty V. rewrite T.fit_uint_low T.value_ref in V. by split.
Qed.
Theorem actual : low 64 (Store.acc 8857%num s)=D.pick s (choice s).
Proof.
 have [Wc _]:=andP address_ty. have [H _]:=andP address_node.
 have [/andP [Bound Unique] _]:=andP located.
 have [W1 V1]:=D.decode snap _ _ (W.width snap _ _ Wc) (sizes _ _ _ H Wc) Bound ports Unique.
 change (shape te 79294%num) in W1. change (Store.acc 79294%num s=D.pick s (choice s)) in V1.
 have [L1 L2]:=andP link1. have [W2 V2]:=alias _ _ L2 W1. have [_ V3]:=alias _ _ L1 W2.
 have V4:=path_value snap _ _ _ _ route.
 rewrite V4 T.fit_uint_low V3 V2 V1. by rewrite !(D.trim _ (D.pick_size _ _)).
Qed.
End Runtime.
Print Assumptions actual.
End CSRBinding.
