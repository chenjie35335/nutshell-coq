From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone LoSelectedPath.
Definition reference_add_output_edges : seq selected_edge := [::
RefConnection (9113%num) (9912%num);
RefConnection (9912%num) (10237%num);
RefNode (10237%num) (14612%num);
MuxNode (14612%num) (@Eref VarOrder.T (9772%num)) (14782%num) (14781%num) true;
MuxNode (14782%num) (@Eref VarOrder.T (15276%num)) (15386%num) (15385%num) false;
MuxNode (15385%num) (@Eref VarOrder.T (16207%num)) (16317%num) (16316%num) false;
MuxNode (16316%num) (@Eref VarOrder.T (17133%num)) (17243%num) (17242%num) false;
MuxNode (17242%num) (@Eref VarOrder.T (18066%num)) (18176%num) (18175%num) false;
MuxNode (18175%num) (@Eref VarOrder.T (18992%num)) (19102%num) (19101%num) false;
MuxNode (19101%num) (@Eref VarOrder.T (19917%num)) (20005%num) (20004%num) false;
MuxNode (20004%num) (@Eref VarOrder.T (22386%num)) (22446%num) (22445%num) false;
MuxNode (22445%num) (@Eref VarOrder.T (22472%num)) (22532%num) (22531%num) false;
MuxNode (22531%num) (@Eref VarOrder.T (22568%num)) (22628%num) (22627%num) false;
MuxNode (22627%num) (@Eref VarOrder.T (22654%num)) (22714%num) (22713%num) false;
MuxNode (22713%num) (@Eref VarOrder.T (22754%num)) (22814%num) (22813%num) false;
MuxNode (22813%num) (@Eref VarOrder.T (22838%num)) (22898%num) (22897%num) false;
MuxNode (22897%num) (@Eref VarOrder.T (22919%num)) (22979%num) (22978%num) false;
MuxNode (22978%num) (@Eref VarOrder.T (23013%num)) (23073%num) (23072%num) false;
MuxNode (23072%num) (@Eref VarOrder.T (23094%num)) (23154%num) (23153%num) false;
MuxNode (23153%num) (@Eref VarOrder.T (23191%num)) (23251%num) (23250%num) false;
MuxNode (23250%num) (@Eref VarOrder.T (23269%num)) (23329%num) (23328%num) false;
MuxNode (23328%num) (@Eref VarOrder.T (23352%num)) (23412%num) (23411%num) false;
MuxNode (23411%num) (@Eref VarOrder.T (23433%num)) (23493%num) (23492%num) false;
MuxNode (23492%num) (@Eref VarOrder.T (23511%num)) (23571%num) (23570%num) false;
MuxNode (23570%num) (@Eref VarOrder.T (23665%num)) (23725%num) (23724%num) false;
MuxNode (23724%num) (@Eref VarOrder.T (23817%num)) (23877%num) (23876%num) false;
MuxNode (23876%num) (@Eref VarOrder.T (24204%num)) (24264%num) (24263%num) false;
MuxNode (24263%num) (@Eref VarOrder.T (24778%num)) (24838%num) (24837%num) false;
MuxNode (24837%num) (@Eref VarOrder.T (25100%num)) (25160%num) (25159%num) false;
MuxNode (25159%num) (@Eref VarOrder.T (25246%num)) (25306%num) (25305%num) false;
MuxNode (25305%num) (@Eref VarOrder.T (25391%num)) (25451%num) (25450%num) false;
MuxNode (25450%num) (@Eref VarOrder.T (25536%num)) (25596%num) (25595%num) false;
MuxNode (25595%num) (@Eref VarOrder.T (25679%num)) (25739%num) (25738%num) false;
MuxNode (25738%num) (@Eref VarOrder.T (25755%num)) (25815%num) (25814%num) false;
MuxNode (25814%num) (@Eref VarOrder.T (25830%num)) (25890%num) (25889%num) false;
MuxNode (25889%num) (@Eref VarOrder.T (25944%num)) (26004%num) (26003%num) false;
MuxNode (26003%num) (@Eref VarOrder.T (26061%num)) (26121%num) (26120%num) false;
MuxNode (26120%num) (@Eref VarOrder.T (26176%num)) (26236%num) (26235%num) false;
MuxNode (26235%num) (@Eref VarOrder.T (26257%num)) (26317%num) (26316%num) false;
MuxNode (26316%num) (@Eref VarOrder.T (26383%num)) (26443%num) (26442%num) false;
MuxNode (26442%num) (@Eref VarOrder.T (26510%num)) (26570%num) (26569%num) false;
MuxNode (26569%num) (@Eref VarOrder.T (26604%num)) (26664%num) (26663%num) false;
MuxNode (26663%num) (@Eref VarOrder.T (26790%num)) (26789%num) (26788%num) false;
MuxNode (26788%num) (@Eref VarOrder.T (26816%num)) (26815%num) (26814%num) false;
MuxNode (26814%num) (@Eref VarOrder.T (27167%num)) (27227%num) (27226%num) false;
MuxNode (27226%num) (@Eref VarOrder.T (27790%num)) (27850%num) (27849%num) false;
MuxNode (27849%num) (@Eref VarOrder.T (28347%num)) (28407%num) (28406%num) false;
MuxNode (28406%num) (@Eref VarOrder.T (28704%num)) (28764%num) (28763%num) false;
MuxNode (28763%num) (@Eref VarOrder.T (29060%num)) (29120%num) (29119%num) false;
MuxNode (29119%num) (@Eref VarOrder.T (29145%num)) (29205%num) (29204%num) false;
MuxNode (29204%num) (@Eref VarOrder.T (29230%num)) (29290%num) (29289%num) false;
MuxNode (29289%num) (@Eref VarOrder.T (29314%num)) (29374%num) (29373%num) false;
MuxNode (29373%num) (@Eref VarOrder.T (29398%num)) (29458%num) (29457%num) false;
MuxNode (29457%num) (@Eref VarOrder.T (29483%num)) (29543%num) (29542%num) false;
MuxNode (29542%num) (@Eref VarOrder.T (29563%num)) (29623%num) (29622%num) false;
MuxNode (29622%num) (@Eref VarOrder.T (29641%num)) (29701%num) (29700%num) false;
MuxNode (29700%num) (@Eref VarOrder.T (29719%num)) (29779%num) (29778%num) false;
MuxNode (29778%num) (@Eref VarOrder.T (29801%num)) (29861%num) (29860%num) false;
MuxNode (29860%num) (@Eref VarOrder.T (29881%num)) (29941%num) (29940%num) false;
MuxNode (29940%num) (@Eref VarOrder.T (29962%num)) (30022%num) (30021%num) false;
MuxNode (30021%num) (@Eref VarOrder.T (30039%num)) (30099%num) (30098%num) false;
MuxNode (30098%num) (@Eref VarOrder.T (30114%num)) (30174%num) (30173%num) false;
MuxNode (30173%num) (@Eref VarOrder.T (30189%num)) (30249%num) (30248%num) false;
MuxNode (30248%num) (@Eref VarOrder.T (31021%num)) (31081%num) (31080%num) false;
MuxNode (31080%num) (@Eref VarOrder.T (31377%num)) (31437%num) (31436%num) false;
MuxNode (31436%num) (@Eref VarOrder.T (31682%num)) (31742%num) (31741%num) false;
MuxNode (31741%num) (@Eref VarOrder.T (32041%num)) (32101%num) (32100%num) false;
MuxNode (32100%num) (@Eref VarOrder.T (32400%num)) (32460%num) (32459%num) false;
MuxNode (32459%num) (@Eref VarOrder.T (32893%num)) (32957%num) (32956%num) false;
MuxNode (32956%num) (@Eref VarOrder.T (33018%num)) (33081%num) (33080%num) false;
MuxNode (33080%num) (@Eref VarOrder.T (33131%num)) (33191%num) (33190%num) false;
MuxNode (33190%num) (@Eref VarOrder.T (33211%num)) (33271%num) (33270%num) false;
MuxNode (33270%num) (@Eref VarOrder.T (33289%num)) (33349%num) (33348%num) false;
MuxNode (33348%num) (@Eref VarOrder.T (33367%num)) (33427%num) (33426%num) false;
MuxNode (33426%num) (@Eref VarOrder.T (33445%num)) (33505%num) (33504%num) false;
MuxNode (33504%num) (@Eref VarOrder.T (33522%num)) (33582%num) (33581%num) false;
MuxNode (33581%num) (@Eref VarOrder.T (33599%num)) (33659%num) (33658%num) false;
MuxNode (33658%num) (@Eref VarOrder.T (33676%num)) (33736%num) (33735%num) false;
MuxNode (33735%num) (@Eref VarOrder.T (33754%num)) (33814%num) (33813%num) false;
MuxNode (33813%num) (@Eref VarOrder.T (33834%num)) (33894%num) (33893%num) true;
MuxNode (33894%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (15936%num))) (33902%num) (33893%num) true;
RefNode (33902%num) (33903%num)].
Definition reference_add_output_positions : seq nat := [::54455;54028;51718;51623;51071;50152;49233;48306;47387;46468;43937;43855;43762;43679;43582;43501;43423;43332;43254;43160;43085;43005;42927;42852;42704;42556;42106;41392;41003;40861;40720;40579;40438;40365;40293;40183;40070;39959;39882;39763;39639;39549;39405;39384;38925;38112;37410;36982;36555;36473;36391;36310;36229;36147;36070;35995;35920;35841;35764;35686;35612;35540;35468;34430;34003;33627;33197;32767;32198;32077;31965;31888;31813;31738;31663;31589;31515;31441;31366;31289;31254;31252].
Lemma reference_add_output_actual_ast :
 map edge_statement reference_add_output_edges =
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_add_output_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_add_output_connected :
 path_connected (9113%num) (33903%num) reference_add_output_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem reference_add_output_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) reference_add_output_edges ->
 Store.acc (9113%num) store = DAC.fit (Fuint 64) (Store.acc (33903%num) store).
Proof.
 move=> Ready. exact (selected_path_value choices phase path te store _ _ (33903%num) Ready reference_add_output_connected).
Qed.
Print Assumptions reference_add_output_path_value.
