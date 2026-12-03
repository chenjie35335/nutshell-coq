package top

import nutcore._
import firrtl.annotations.{CircuitName, ModuleName}
import firrtl.transforms.FlattenAnnotation
import firrtl.transforms.formal.DontAssertSubmoduleAssumptionsAnnotation

/** Export the synchronized DUT without converting submodule assumptions to assertions. */
object EmitNutCoreCoq extends App {
  (FormalSettings() ++ InOrderSettings()).foreach { Settings.settings += _ }
  val target = args.headOption.getOrElse("verification")
  (new chisel3.stage.ChiselStage).emitChirrtl(
    new NutCore()(NutCoreConfig()), Array("--target-dir", target + "/source"))
  val lowered = (new firrtl.stage.FirrtlStage).execute(
    Array("--input-file", target + "/source/NutCore.fir",
      "--annotation-file", target + "/source/NutCore.anno.json",
      "--target-dir", target, "--output-file", "NutCore.lo.fir",
      "--compiler", "low", "--custom-transforms", "firrtl.transforms.Flatten"),
    Seq(FlattenAnnotation(ModuleName("NutCore", CircuitName("NutCore"))),
      DontAssertSubmoduleAssumptionsAnnotation))
  val circuit = lowered.collectFirst {
    case firrtl.stage.FirrtlCircuitAnnotation(c) => c
  }.getOrElse(sys.error("FIRRTL stage returned no circuit"))
  val top = circuit.modules.find(_.name == circuit.main).get
  def hasInstance(s: firrtl.ir.Statement): Boolean = s match {
    case _: firrtl.ir.DefInstance => true
    case _ => var found = false; s.foreachStmt { child => found ||= hasInstance(child) }; found
  }
  top match {
    case m: firrtl.ir.Module => require(!hasInstance(m.body), "top was not fully flattened")
    case _ => sys.error("top is external")
  }
  // Flatten retains unused original module definitions. Only the top is reachable.
  val flat = circuit.copy(modules = Seq(top))
  java.nio.file.Files.write(java.nio.file.Paths.get(target, "NutCore.lo.fir"),
    ("FIRRTL version 1.2.0\n" + flat.serialize).getBytes(java.nio.charset.StandardCharsets.UTF_8))
}
