import FrozenIdealScalar
import A1C9IdealPositive
import MixtureTransfer

namespace A1C9.VirtualCharacter

theorem frozen_idealRate_positive {I : Type} [Fintype I] [AddCommGroup I]
    (hn : 2 < Fintype.card I) :
    0 < A1C9.idealRate (A1C9.addTranslate : I → I → I) := by
  classical
  rw [idealRate_eq_photonPolynomial]
  exact photonPolynomial_positive hn

end A1C9.VirtualCharacter
