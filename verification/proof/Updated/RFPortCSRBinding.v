From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRDUT RFPortCSRColumns.
Module CSRBinding.
Import CSRRead CSRColumns.
Module D := CSRDUT.
Definition entries := [::D.R [:: false; true; false; false; false; false; true; false; true] 79286%num 79282%num 79283%num 79285%num 76563%num (Wire 79287%num);
 D.R [:: false; false; false; false; false; true; false; true; true; true] 79291%num 79284%num 79288%num 79290%num 76551%num (Wire 79292%num);
 D.R [:: false; true; true; false; false; false; false; false; true] 79296%num 79289%num 79293%num 79295%num 76565%num (Wire 79297%num);
 D.R [:: true; true; false; false; false; false; true; false; true; true] 79301%num 79294%num 79298%num 79300%num 76567%num (Wire 79302%num);
 D.R [:: true; false; false; false; false; false; true; false; true; true] 79306%num 79299%num 79303%num 79305%num 76571%num (Wire 79307%num);
 D.R [:: false; false; true; false; true; false; false; false; true; true; true; true] 79311%num 79304%num 79308%num 79310%num 76589%num (Wire 79312%num);
 D.R [:: false; false; false; false; false; false; true; false; true; true] 79316%num 79309%num 79313%num 79315%num 76585%num (Wire 79317%num);
 D.R [:: true; false; false; false; false; true; false; true; true; true] 79321%num 79314%num 79318%num 79320%num 76549%num (Wire 79322%num);
 D.R [:: true; true; false; false; true; false; false; false; true; true; true; true] 79326%num 79319%num 79323%num 79325%num 76591%num (Wire 79327%num);
 D.R [:: false; true; false; false; true; true; false; true; true; true] 79331%num 79324%num 79328%num 79330%num 76539%num (Wire 79332%num);
 D.R [:: true; true; false; false; false; false; false; false; true; true] 79336%num 79329%num 79333%num 79335%num 76577%num (Wire 79337%num);
 D.R [:: true; true; false; false; false; true; false; true; true; true] 79341%num 79334%num 79338%num 79340%num 76545%num (Wire 79342%num);
 D.R [:: false; true; false; false; false; false; false; false; true; true; false; true] 79346%num 79339%num 79343%num 79345%num 76640%num (Wire 79347%num);
 D.R [:: false; false; true; false; false; false; true; false; true; true] 79351%num 79344%num 79348%num 79350%num 79353%num (Wire 79352%num);
 D.R [:: false; false; false; false; true; true; false; true; true; true] 79357%num 79349%num 79354%num 79356%num 76543%num (Wire 79358%num);
 D.R [:: false; false; false; false; false; false; false; false; true; true; false; true] 79362%num 79355%num 79359%num 79361%num 76644%num (Wire 79363%num);
 D.R [:: false; false; false; false; false; false; false; false; true; true] 79367%num 79360%num 79364%num 79366%num 76587%num (Wire 79368%num);
 D.R [:: true; false; false; false; false; false; false; false; true; true] 79372%num 79365%num 79369%num 79371%num 76597%num (Wire 79373%num);
 D.R [:: true; true; false; false; false; false; true; false; true] 79377%num 79370%num 79374%num 79376%num 76557%num (Wire 79378%num);
 D.R [:: true; true; false; false; true; true; false; true; true; true] 79382%num 79375%num 79379%num 79381%num 76537%num (Wire 79383%num);
 D.R [:: true; false; false; false; false; false; false; false; true; true; false; true] 79387%num 79380%num 79384%num 79386%num 76642%num (Wire 79388%num);
 D.R [:: false; false; true; false; false; false; false; false; true; true] 79392%num 79385%num 79389%num 79391%num 76573%num (Wire 79393%num);
 D.R [:: true; false; true; false; false; false; false; false; true; true] 79397%num 79390%num 79394%num 79396%num 76583%num (Wire 79398%num);
 D.R [:: false; false; false; false; false; false; false; false; true] 79402%num 79395%num 79399%num 79401%num 76587%num (Wire 79403%num);
 D.R [:: false; false; true; false; false; false; true; false; true] 79407%num 79400%num 79404%num 79406%num 79408%num (Lit 10 [:: false; true; false; false; false; true; false; false; false; true]);
 D.R [:: false; false; true; false; false; false; false; false; true] 79412%num 79405%num 79409%num 79411%num 76573%num (Lit 10 [:: false; true; false; false; false; true; false; false; false; true]);
 D.R [:: true; false; false; false; true; false; false; false; true; true; true; true] 79416%num 79410%num 79413%num 79415%num 76595%num (Wire 79417%num);
 D.R [:: false; true; true; false; false; false; false; false; true; true] 79421%num 79414%num 79418%num 79420%num 76581%num (Wire 79422%num);
 D.R [:: false; true; false; false; false; false; true; false; true; true] 79426%num 79419%num 79423%num 79425%num 76569%num (Wire 79427%num);
 D.R [:: true; false; false; false; false; false; true; false; true] 79431%num 79424%num 79428%num 79430%num 76559%num (Wire 79432%num);
 D.R [:: true; false; true; false; false; false; false; false; true] 79436%num 79429%num 79433%num 79435%num 76561%num (Wire 79437%num);
 D.R [:: false; true; false; false; false; false; false; false; true; true] 79441%num 79434%num 79438%num 79440%num 76579%num (Wire 79442%num);
 D.R [:: false; false; false; false; false; false; true; false; true] 79446%num 79439%num 79443%num 79445%num 76555%num (Wire 79447%num);
 D.R [:: false; true; false; false; false; true; false; true; true; true] 79451%num 79444%num 79448%num 79450%num 76547%num (Wire 79452%num);
 D.R [:: true; false; false; false; true; true; false; true; true; true] 79456%num 79449%num 79453%num 79455%num 76541%num (Wire 79457%num);
 D.R [:: false; false; false; false; false; false; false; true; true] 79461%num 79454%num 79458%num 79460%num 76553%num (Wire 79462%num);
 D.R [:: false; true; false; false; true; false; false; false; true; true; true; true] 79464%num 79459%num 79459%num 79463%num 76593%num (Wire 79465%num)].
Definition checked_row r :=
 W.certified (D.raw r) (D.rw r) && check_field (D.mask r) (D.mw (D.mask r)) &&
 (maxn (D.rw r) (D.mw (D.mask r))==D.pw r).
Lemma located : D.bound 78886%num entries && uniq (map D.code entries) && all checked_row entries.
Proof. vm_compute. reflexivity. Qed.
Lemma address_ty : W.certified 78886%num 12 && W.certified 19671%num 12.
Proof. vm_compute. reflexivity. Qed.
Lemma address_node : hit 78886%num (@Eprim_unop VarOrder.T (Uextr 11 0) (ref 76026%num)) &&
 hit 19671%num (ref 70129%num).
Proof. vm_compute. reflexivity. Qed.
Lemma link1 : hit 76932%num (ref 79281%num) && hit 79281%num (ref 79282%num).
Proof. vm_compute. reflexivity. Qed.
Lemma route : chain S.table S.base regs 64 8857%num 76932%num [::23184;22555].
Proof. vm_compute. reflexivity. Qed.
Definition choice s := D.lookup (Store.acc 78886%num s) entries.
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
 change (shape te 79282%num) in W1. change (Store.acc 79282%num s=D.pick s (choice s)) in V1.
 have [L1 L2]:=andP link1. have [W2 V2]:=alias _ _ L2 W1. have [_ V3]:=alias _ _ L1 W2.
 have V4:=path_value snap _ _ _ _ route.
 rewrite V4 T.fit_uint_low V3 V2 V1. by rewrite !(D.trim _ (D.pick_size _ _)).
Qed.
End Runtime.
Print Assumptions actual.
End CSRBinding.
