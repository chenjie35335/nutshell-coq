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
From NutFixed Require Import EventPortMuxLogic EventPortMuxCertificate.
From NutFixed Require Import FixedCSRSelect CSRPortFaultFold.
Module CSRPortFaultBlank.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone EventPortMuxLogic.EventPortMuxLogic.
Definition tree:seq gate:=[::((70264%num,65445%num),(0%num,1%num));((70263%num,65339%num),(0%num,70264%num));((70262%num,65191%num),(0%num,70263%num));((70261%num,65038%num),(0%num,70262%num));((70260%num,65014%num),(0%num,70261%num));((70259%num,64988%num),(0%num,70260%num));((70258%num,64962%num),(0%num,70259%num));((70257%num,64936%num),(0%num,70258%num));((70256%num,64910%num),(0%num,70257%num));((70255%num,64884%num),(0%num,70256%num));((70254%num,64497%num),(0%num,70255%num));((70253%num,64094%num),(0%num,70254%num));((70252%num,63691%num),(0%num,70253%num));((70251%num,63291%num),(0%num,70252%num));((70250%num,62891%num),(0%num,70251%num));((70249%num,62631%num),(0%num,70250%num));((70248%num,62369%num),(0%num,70249%num));((70247%num,62106%num),(0%num,70248%num));((70246%num,61993%num),(0%num,70247%num));((70245%num,61878%num),(0%num,70246%num));((70244%num,61765%num),(0%num,70245%num));((70243%num,61653%num),(0%num,70244%num));((70242%num,61541%num),(0%num,70243%num));((70241%num,61429%num),(0%num,70242%num));((70240%num,61316%num),(0%num,70241%num));((70239%num,61203%num),(0%num,70240%num));((70238%num,61088%num),(0%num,70239%num));((70237%num,60971%num),(0%num,70238%num));((70236%num,60853%num),(0%num,70237%num));((70235%num,60735%num),(0%num,70236%num));((70234%num,60615%num),(0%num,70235%num));((70233%num,60497%num),(0%num,70234%num));((70232%num,60380%num),(0%num,70233%num));((70231%num,60262%num),(0%num,70232%num));((70230%num,60142%num),(0%num,70231%num));((70229%num,60025%num),(0%num,70230%num));((70228%num,59908%num),(0%num,70229%num));((70227%num,59901%num),(0%num,70228%num));((70226%num,59887%num),(0%num,70227%num));((70225%num,59878%num),(0%num,70226%num));((70224%num,59479%num),(0%num,70225%num));((70223%num,59078%num),(0%num,70224%num));((70222%num,58815%num),(0%num,70223%num));((70221%num,58696%num),(0%num,70222%num));((70220%num,58577%num),(0%num,70221%num));((70219%num,58458%num),(0%num,70220%num));((70218%num,58338%num),(0%num,70219%num));((70217%num,58213%num),(0%num,70218%num));((70216%num,58088%num),(0%num,70217%num));((70215%num,57964%num),(0%num,70216%num));((70214%num,57840%num),(0%num,70215%num));((70213%num,57715%num),(0%num,70214%num));((70212%num,57309%num),(0%num,70213%num));((70211%num,57044%num),(0%num,70212%num));((70210%num,56615%num),(0%num,70211%num));((70209%num,56287%num),(0%num,70210%num));((70208%num,56275%num),(0%num,70209%num));((70207%num,56254%num),(0%num,70208%num));((70206%num,56241%num),(0%num,70207%num));((70205%num,56219%num),(0%num,70206%num));((70204%num,56163%num),(0%num,70205%num));((70203%num,56106%num),(0%num,70204%num));((70202%num,55992%num),(0%num,70203%num));((70201%num,55862%num),(0%num,70202%num));((70200%num,55697%num),(0%num,70201%num));((70199%num,55658%num),(0%num,70200%num));((70198%num,55526%num),(0%num,70199%num));((70197%num,55407%num),(0%num,70198%num));((70196%num,55254%num),(0%num,70197%num));((70195%num,55099%num),(0%num,70196%num));((70194%num,54947%num),(0%num,70195%num));((70193%num,54835%num),(0%num,70194%num));((70192%num,54719%num),(0%num,70193%num));((70191%num,54536%num),(0%num,70192%num));((70190%num,54351%num),(0%num,70191%num));((70189%num,54166%num),(0%num,70190%num));((70188%num,53980%num),(0%num,70189%num));((70187%num,53967%num),(0%num,70188%num));((70186%num,53958%num),(0%num,70187%num));((70185%num,53552%num),(0%num,70186%num));((70184%num,53286%num),(0%num,70185%num));((70183%num,52876%num),(0%num,70184%num));((70182%num,52573%num),(0%num,70183%num));((70181%num,52447%num),(0%num,70182%num));((70180%num,52255%num),(0%num,70181%num));((70179%num,52061%num),(0%num,70180%num));((70178%num,51943%num),(0%num,70179%num));((70177%num,51822%num),(0%num,70178%num));((70176%num,51699%num),(0%num,70177%num));((70175%num,51581%num),(0%num,70176%num));((70174%num,51449%num),(0%num,70175%num));((70173%num,51328%num),(0%num,70174%num));((70172%num,51196%num),(0%num,70173%num));((70171%num,51075%num),(0%num,70172%num));((70170%num,50951%num),(0%num,70171%num));((70169%num,50816%num),(0%num,70170%num));((70168%num,50690%num),(0%num,70169%num));((70167%num,50556%num),(0%num,70168%num));((70166%num,50429%num),(0%num,70167%num));((70165%num,45344%num),(0%num,70166%num));((70164%num,45115%num),(0%num,70165%num));((70163%num,45108%num),(0%num,70164%num));((70162%num,45101%num),(0%num,70163%num));((70161%num,30588%num),(0%num,70162%num));((70160%num,28418%num),(0%num,70161%num));((70159%num,26247%num),(0%num,70160%num));((70158%num,24051%num),(0%num,70159%num));((70157%num,21887%num),(0%num,70158%num));((70156%num,19553%num),(0%num,70157%num));((70155%num,19546%num),(0%num,70156%num));((70154%num,11610%num),(70155%num,0%num));((50243%num,0%num),(70154%num,70154%num))].
Definition positions:seq nat:=[::32688;32689;32690;32691;32692;32693;32694;32695;32696;32697;32698;32699;32700;32701;32702;32703;32704;32705;32706;32707;32708;32709;32710;32711;32712;32713;32714;32715;32716;32717;32718;32719;32720;32721;32722;32723;32724;32725;32726;32727;32728;32729;32730;32731;32732;32733;32734;32735;32736;32737;32738;32739;32740;32741;32742;32743;32744;32745;32746;32747;32748;32749;32750;32751;32752;32753;32754;32755;32756;32757;32758;32759;32760;32761;32762;32763;32764;32765;32766;32767;32768;32769;32770;32771;32772;32773;32774;32775;32776;32777;32778;32779;32780;32781;32782;32783;32784;32785;32786;32787;32788;32789;32790;32791;32792;32793;32794;32795;32796;32797;32798;32799].
Lemma ready_tree: ready [::0%num;1%num] tree.
Proof. vm_compute;reflexivity. Qed.
Lemma binds:select positions=map statement tree.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma reached f:50243%num \in CSRPortFaultFold.CSRPortFaultFold.disabled [::FixedCSRSelect.FixedCSRSelect.op f] [::] [::0%num] tree.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table TE.vtyp tree.
Lemma member g:List.In g tree -> List.In (statement g) lo_module_0_stmts.
Proof.
 move=> M. have H:List.In (statement g) (map statement tree):=List.in_map statement tree g M.
 rewrite -binds in H. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 - move=> i X. exact (N.all_list_member _ _ _ _ bounds X).
 - exact H.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma actual:forall g,List.In g tree -> holds s g.
Proof.
 apply (EventPortMuxLogic.EventPortMuxLogic.sound choices phase te s _ ready_tree).
 move=> g M. exact (S.nodes snap _ _ (member g M)).
Qed.
Import CSRPortFaultFold.CSRPortFaultFold.
Theorem blank f:FixedCSRSelect.FixedCSRSelect.active s f=true -> test s 50243%num=false.
Proof.
 move=> Sel.
 have Go:test s (FixedCSRSelect.FixedCSRSelect.op f)=true.
 { rewrite /test (FixedCSRSelect.FixedCSRSelect.actual snap) Sel. by destruct f. }
 have None:controls s [::] false by move=> i [].
 have Found:=CSRPortFaultFold.CSRPortFaultFold.sound _ _ _ _ _ (single _ _ _ Go) None (zero s) actual.
 exact (Found _ (in_seq _ _ _ (reached f))).
Qed.
End Runtime.
Print Assumptions blank.
End CSRPortFaultBlank.
