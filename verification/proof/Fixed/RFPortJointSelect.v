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
From NutProof Require Import DUTImmediatePayloadFormats.
From NutFixed Require Import RFPortJointBits RFPortCSRFormat RFPortCSRImmediate.
Module RFJointSelect.
Import CSRRead RFCSRFormat.
Inductive tree := Leaf (x c:id) (f:field) | Join (x:id) (l r:tree).
Definition root a:=match a with Leaf x _ _ | Join x _ _=>x end.
Definition typed f:=match f with Wire v=>check_type_targets [::v] (Fuint 64) result || (v==85679%num) || (v==84294%num) |Lit w _=>w==64 end.
Fixpoint check a :=
 match a with
 | Leaf x c f=>hit x (gate (ref c) (body f) blank) && typed f
 | Join x l r=>hit x (bin Bor (ref (root l)) (ref (root r))) && check l && check r
 end.
(* A one-hot decoder contract. It refers only to selector bits, never data. *)
Inductive selects s : tree -> option id -> Prop :=
| off x c f : enabled s c=false -> selects s (Leaf x c f) None
| on x c v : enabled s c=true -> selects s (Leaf x c (Wire v)) (Some v)
| first x l r a : selects s l a -> selects s r None -> selects s (Join x l r) a
| second x l r a : selects s l None -> selects s r a -> selects s (Join x l r) a.
Definition compressed p:=(Join (pick p 85481%num 84096%num) (Join (pick p 85483%num 84098%num) (Join (pick p 85485%num 84100%num) (Join (pick p 85487%num 84102%num) (Join (pick p 85489%num 84104%num) (Join (pick p 85491%num 84106%num) (Join (pick p 85493%num 84108%num) (Join (pick p 85495%num 84110%num) (Join (pick p 85497%num 84112%num) (Join (pick p 85499%num 84114%num) (Join (pick p 85501%num 84116%num) (Join (pick p 85503%num 84118%num) (Join (pick p 85505%num 84120%num) (Join (pick p 85507%num 84122%num) (Join (pick p 85509%num 84124%num) (Join (pick p 85511%num 84126%num) (Leaf (pick p 85513%num 84128%num) (pick p 85545%num 84160%num) (Lit 64 (zeros 64))) (Leaf (pick p 85512%num 84127%num) (pick p 85544%num 84159%num) (Wire (pick p 85543%num 84158%num)))) (Leaf (pick p 85510%num 84125%num) (pick p 85542%num 84157%num) (Wire (pick p 85541%num 84156%num)))) (Leaf (pick p 85508%num 84123%num) (pick p 85540%num 84155%num) (Wire (pick p 85539%num 84154%num)))) (Leaf (pick p 85506%num 84121%num) (pick p 85538%num 84153%num) (Wire (pick p 85537%num 84152%num)))) (Leaf (pick p 85504%num 84119%num) (pick p 85536%num 84151%num) (Wire (pick p 85535%num 84150%num)))) (Leaf (pick p 85502%num 84117%num) (pick p 85534%num 84149%num) (Wire (pick p 85533%num 84148%num)))) (Leaf (pick p 85500%num 84115%num) (pick p 85532%num 84147%num) (Wire (pick p 85531%num 84146%num)))) (Leaf (pick p 85498%num 84113%num) (pick p 85530%num 84145%num) (Wire (pick p 85529%num 84144%num)))) (Leaf (pick p 85496%num 84111%num) (pick p 85528%num 84143%num) (Wire (pick p 85527%num 84142%num)))) (Leaf (pick p 85494%num 84109%num) (pick p 85526%num 84141%num) (Wire (pick p 85525%num 84140%num)))) (Leaf (pick p 85492%num 84107%num) (pick p 85524%num 84139%num) (Wire (pick p 85523%num 84138%num)))) (Leaf (pick p 85490%num 84105%num) (pick p 85522%num 84137%num) (Wire (pick p 85521%num 84136%num)))) (Leaf (pick p 85488%num 84103%num) (pick p 85520%num 84135%num) (Wire (pick p 85519%num 84134%num)))) (Leaf (pick p 85486%num 84101%num) (pick p 85518%num 84133%num) (Wire (pick p 85517%num 84132%num)))) (Leaf (pick p 85484%num 84099%num) (pick p 85516%num 84131%num) (Wire (pick p 85515%num 84130%num)))) (Leaf (pick p 85482%num 84097%num) (pick p 85514%num 84129%num) (Lit 64 (from_nat 64 1)))).
Lemma compressed_ok p : check (compressed p).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition normal p:=(Join (pick p 85480%num 84095%num) (Join (pick p 85660%num 84275%num) (Join (pick p 85662%num 84277%num) (Join (pick p 85664%num 84279%num) (Join (pick p 85666%num 84281%num) (Leaf (pick p 85668%num 84283%num) (pick p 85680%num 84295%num) (Wire (pick p 85679%num 84294%num))) (Leaf (pick p 85667%num 84282%num) (pick p 85678%num 84293%num) (Wire (pick p 85677%num 84292%num)))) (Leaf (pick p 85665%num 84280%num) (pick p 85676%num 84291%num) (Wire (pick p 85675%num 84290%num)))) (Leaf (pick p 85663%num 84278%num) (pick p 85674%num 84289%num) (Wire (pick p 85673%num 84288%num)))) (Leaf (pick p 85661%num 84276%num) (pick p 85672%num 84287%num) (Wire (pick p 85671%num 84286%num)))) (Leaf (pick p 85659%num 84274%num) (pick p 85670%num 84285%num) (Wire (pick p 85669%num 84284%num)))).
Lemma normal_ok p : check (normal p).
Proof. case:p;vm_compute;reflexivity. Qed.
Definition bus s o:=low 64 (arm_val s o).
Lemma empty s: bus s None=zeros64.
Proof. by rewrite /bus /arm_val /zeros64 low_zeros. Qed.
Lemma merge s a b :
 (a=None \/ b=None) -> orB (bus s a) (bus s b)=bus s (if a is Some _ then a else b).
Proof.
 move=> [L|R].
 - subst a. have E:=or0B (bus s b). have Z:size(bus s b)=64 by rewrite /bus size_low. rewrite Z in E. rewrite empty. exact E.
 - subst b. have E:=orB0 (bus s a). have Z:size(bus s a)=64 by rewrite /bus size_low. rewrite Z in E. rewrite empty. rewrite E. by destruct a.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary result.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma wire v : typed (Wire v) -> shape te v.
Proof.
 move/orP=>[/orP [W|/eqP ->]|/eqP ->].
 - exact (types snap _ _ W).
 - exact (proj1 (RFCSRImmediate.payload snap true)).
 - exact (proj1 (RFCSRImmediate.payload snap false)).
Qed.
Lemma actual a v : selects s a v -> check a -> shape te (root a) /\ Store.acc (root a) s=bus s v.
Proof.
 move=> H. induction H as [x c f O|x c v O|x l r a L Left R Right|x l r a L Left R Right].
 - move/andP=> [B W]. have Ty:valid64 te (body f).
   { case:f B W=>[y|w b];first by move=> _ K; exact (wire _ K).
     move=> _ K. change (is_true (w==64)) in K. by rewrite (eqP K). }
   have [A V]:=mux snap _ _ f None B Ty Logic.I. rewrite O in V. exact (conj A V).
 - move/andP=> [B W].
   have [A V]:=mux snap _ _ (Wire v) None B (wire _ W) Logic.I. rewrite O in V. exact (conj A V).
 all: move/andP=> [/andP [H I] K];have [A U]:=Left I;have [B V]:=Right K;
  have [T0 Out]:=binary64 snap Bor _ _ _ (or_intror Logic.eq_refl) H A B;
  split;first exact T0.
 all: rewrite Out U V;cbn [E.ebinop_op];rewrite maxnn subnn !zext0.
 - rewrite (merge s a None (or_intror Logic.eq_refl)). destruct a;by rewrite /bus low_low.
 - rewrite (merge s None a (or_introl Logic.eq_refl)). by rewrite /bus low_low.
Qed.
End Runtime.
Print Assumptions actual.
End RFJointSelect.
