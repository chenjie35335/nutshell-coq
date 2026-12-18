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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import RFPortJointZeroPath.
From NutFixed Require Import RFPortJointSignature.
Module RFJointWriterDefined.
Import CSRRead RFJointZeroPath MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Definition stages:=[::(70155%num,19546%num);(70156%num,19553%num);(70157%num,21887%num);(70158%num,24051%num);(70159%num,26247%num);(70160%num,28418%num);(70161%num,30588%num);(70162%num,45101%num);(70163%num,45108%num);(70164%num,45115%num);(70165%num,45344%num);(70166%num,50429%num);(70167%num,50556%num);(70168%num,50690%num);(70169%num,50816%num);(70170%num,50951%num);(70171%num,51075%num);(70172%num,51196%num);(70173%num,51328%num);(70174%num,51449%num);(70175%num,51581%num);(70176%num,51699%num);(70177%num,51822%num);(70178%num,51943%num);(70179%num,52061%num);(70180%num,52255%num);(70181%num,52447%num);(70182%num,52573%num);(70183%num,52876%num);(70184%num,53286%num);(70185%num,53552%num);(70186%num,53958%num);(70187%num,53967%num);(70188%num,53980%num);(70189%num,54166%num);(70190%num,54351%num);(70191%num,54536%num);(70192%num,54719%num);(70193%num,54835%num);(70194%num,54947%num);(70195%num,55099%num);(70196%num,55254%num);(70197%num,55407%num);(70198%num,55526%num);(70199%num,55658%num);(70200%num,55697%num);(70201%num,55862%num);(70202%num,55992%num);(70203%num,56106%num);(70204%num,56163%num);(70205%num,56219%num);(70206%num,56241%num);(70207%num,56254%num);(70208%num,56275%num);(70209%num,56287%num);(70210%num,56615%num);(70211%num,57044%num);(70212%num,57309%num);(70213%num,57715%num);(70214%num,57840%num);(70215%num,57964%num);(70216%num,58088%num);(70217%num,58213%num);(70218%num,58338%num);(70219%num,58458%num);(70220%num,58577%num);(70221%num,58696%num);(70222%num,58815%num);(70223%num,59078%num);(70224%num,59479%num);(70225%num,59878%num);(70226%num,59887%num);(70227%num,59901%num);(70228%num,59908%num);(70229%num,60025%num);(70230%num,60142%num);(70231%num,60262%num);(70232%num,60380%num);(70233%num,60497%num);(70234%num,60615%num);(70235%num,60735%num);(70236%num,60853%num);(70237%num,60971%num);(70238%num,61088%num);(70239%num,61203%num);(70240%num,61316%num);(70241%num,61429%num);(70242%num,61541%num);(70243%num,61653%num);(70244%num,61765%num);(70245%num,61878%num);(70246%num,61993%num);(70247%num,62106%num);(70248%num,62369%num);(70249%num,62631%num);(70250%num,62891%num);(70251%num,63291%num);(70252%num,63691%num);(70253%num,64094%num);(70254%num,64497%num);(70255%num,64884%num);(70256%num,64910%num);(70257%num,64936%num);(70258%num,64962%num);(70259%num,64988%num);(70260%num,65014%num);(70261%num,65038%num);(70262%num,65191%num);(70263%num,65339%num);(70264%num,65445%num)].
Definition top (xs:seq (VarOrder.T*VarOrder.T)):=if xs is a::_ then ref a.1 else num 1 [::true].
Fixpoint checks (xs:seq (VarOrder.T*VarOrder.T)):=
 if xs is a::r then hit a.1 (gate (ref a.2) blank (top r)) && checks r else true.
Definition coverage k:=(RFJointSignature.gate k \in map snd stages).
Lemma verified:checks stages /\ all coverage RFJointSignature.columns /\
 hit 70154%num (gate (ref 11610%num) (top stages) blank) /\ hit 50243%num (ref 70154%num).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma through xs g:checks xs -> List.In g (map snd xs) -> is_zero (Store.acc g s)=false ->
 is_zero (C.value (top xs) s te)=true.
Proof.
 elim:xs=> [|[v c] t IH];first by move=> _ []. cbn [checks map]. move=> /andP[H Ok] In On.
 change (is_zero (Store.acc v s)=true).
 have [_ V]:=read snap _ _ H ltac:(destruct t;reflexivity).
 rewrite V. apply zero_fit. apply mux;first by move=> _.
 rewrite T.value_ref. move=> Zero. case:In=>[D|L];last exact (IH Ok L On).
 subst g. by rewrite Zero in On.
Qed.
Theorem legal k:List.In k RFJointSignature.columns -> is_zero (Store.acc (RFJointSignature.gate k) s)=false ->
 cold s 50243%num.
Proof.
 move=> K On. have [A [B [D E]]]:=verified.
 have In:=N.all_list_member _ _ _ _ B K. unfold coverage in In.
 have Clean:=through _ _ A (N.mem_to_list_in _ _ In) On.
 apply (RFJointZeroPath.alias snap _ _ E). unfold cold.
 have [_ V]:=read snap _ _ D Logic.eq_refl. rewrite V. apply zero_fit.
 apply mux; [by move=>_|by move=>_].
Qed.
End Actual.
Print Assumptions legal.
End RFJointWriterDefined.
