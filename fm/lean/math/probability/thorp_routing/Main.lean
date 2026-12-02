import probability.thorp_routing.adaptive.Main
import probability.thorp_routing.casimir.Main
import probability.thorp_routing.contact.Main
import probability.thorp_routing.dense.Main
import probability.thorp_routing.harmonic.Main
import probability.thorp_routing.high_tail.Main
import probability.thorp_routing.smoothing.Main
import probability.thorp_routing.sparse_saving.Main
import probability.thorp_routing.tail.Main

namespace OAI

theorem ThorpNine.main :
    ThorpNine.Adaptive.Thorp.AdaptiveBounds.MainStatement ∧
    ThorpNine.Casimir.Thorp.CasimirBounds.MainStatement ∧
    ThorpNine.Dense.Thorp.DenseTruncation.MainStatement ∧
    ThorpNine.Contact.Thorp.SparseContact.MainStatement ∧
    ThorpNine.Harmonic.Thorp.HarmonicBounds.MainStatement ∧
    ThorpNine.Smoothing.Thorp.StrongSmoothing.MainStatement ∧
    ThorpNine.Tail.Thorp.StrongTail.MainStatement ∧
    ThorpNine.HighTail.Thorp.HighHeight.MainStatement ∧
    ThorpNine.SparseSaving.Thorp.SparseRegime.MainStatement := by
  exact ⟨ThorpNine.Adaptive.Thorp.AdaptiveBounds.adaptive_main,
    ThorpNine.Casimir.Thorp.CasimirBounds.casimir_main,
    ThorpNine.Dense.Thorp.DenseTruncation.dense_truncation,
    ThorpNine.Contact.Thorp.SparseContact.uniform_sparse_contact,
    ThorpNine.Harmonic.Thorp.HarmonicBounds.harmonic_cycle_main,
    ThorpNine.Smoothing.Thorp.StrongSmoothing.strong_smoothing,
    ThorpNine.Tail.Thorp.StrongTail.strong_tail,
    ThorpNine.HighTail.Thorp.HighHeight.high_tail,
    ThorpNine.SparseSaving.Thorp.SparseRegime.exponential_sparse_saving⟩

end OAI
