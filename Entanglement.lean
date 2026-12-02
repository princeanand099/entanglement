import Entanglement.SymPowerSOSFast
import Entanglement.LowDimK2Base

private lemma test_tiny_sos :
    Entanglement.SymPower.checkPackedNatSOS
      Entanglement.LowDimK2.adj2
      (Entanglement.LowDimK2.mulTable2 6)
      16 1 384 448
      [(1, [(0, 1)], [])]
      (fun _ => (0, 1)) = false := by
  decide +kernel
