import Gln.GaussianModel.Varieties.Descent.RegularSmoothing
import Gln.GaussianModel.Varieties.Descent.ThreeBundles
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v : Window R S γ.n} (A : Arm γ K v) (E : Extension γ γ')
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ'.filter

def Extension.ofHom (h : γ.Hom γ') : Extension γ γ' := ⟨UltraPower.reindex h.index h.tendsto, h.index, funext h.n_eq, UltraPower.reindex_mk⟩

structure State where
  home : Frame
  apart : home ⫫ A.frame
  α : ℕ → 𝕌 →+ 𝕍
  hom (i) : HomOn A.ring (α i)
  spect (i) {x} : Lies (.range A.frame) x → α i x = E.ι x
  lies (i) {T x} : T ⊆ .range A.frame → Lies (v.sites ∪ T) x → Lies (.range home ∪ T) (α i x)
  commute {i j} {g : Sym} : i ≠ j → g • home = home → g • A.frame ⫫ A.frame → ∀ a ∈ A.ring, ∀ b ∈ A.ring, Commute (α i a) (g • α j b)
  exact (i) (a : ℤ) : 1 ≤ a → a + S.width < K.high → ((v.var γ.filter).map (α i)).Exact ⊤ a
  rational (i) : IsRat γ'.emb.toOpHom (((v.var γ.filter).map (α i)).deg K.centre ⊓ kernel (α i <| A.g ·) ⊓ along E.ι.toRingHom ((A.m.var γ.filter).deg K.centre))

abbrev Arm.head := (v.var γ.filter).deg K.centre ⊓ A.first.chain _ v.1 A.m.1

abbrev Probe.wild {B : Heart.Bundle R S.width} {L} (P : Probe B γ.n L) (W : Problem S 𝕌 Unit) := lim γ.filter P.totalAt ⊓ P.v.sol id W

variable (γ) in
structure IsWild (a₀ : ℕ) (l : Frame) (W : Problem S 𝕌 Unit) : Prop where
  countable : W.Countable
  marks : ∀ c ∈ W, ∃ j : Option S.Spot, j.elim .zero (·.mark) = c.1
  lies : W.LiesOn (.range l)
  defect (a : S.ι → ℝ) : (∀ k, a₀ ≤ a k) → γ.all.defect W a = 0
end GaussianVarieties.Descent
