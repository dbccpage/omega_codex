import Gln.GaussianModel.RankTwo.Multipliers.Balls.Subsystems
import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GreatestMinimiser

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

structure Probe (K : Ground) where
  sites : Set Site
  countable : sites.Countable
  (ideal part source kernel : (Fun K.k).Sub Unit)
  price : ℝ
  on_ideal : On sites ideal
  on_part : On sites part
  on_source : On sites source
  on_kernel : On sites kernel
  ideal_mem : K.S.V.field ideal
  part_mem : K.S.V.const part
  source_mem : K.S.V.const source
  kernel_mem : K.S.V.field kernel
  ideal_le : ideal ≤ source
  part_le : part ≤ source
  price_pos : 0 < price
  pos : 0 < exc part kernel

namespace Probe
variable {K : Ground} (p : Probe K) {N A N' A' Q : (Fun K.k).Sub Unit} {S : Set Site}

def value (N A : (Fun K.k).Sub Unit) : (Fun K.k).Sub Unit :=
  p.part ⊓ (p.ideal ⊓ N ⊔ minimiser K.S.V.const p.price (p.source ⊓ N) (p.kernel ⊔ A))

@[irreducible] def jets (X : Sys (Fun K.k)) : Sys (Fun K.k) :=
  letI h := X.exists_off p.countable
  sys (p.part ⊓ h.choose) (p.value h.choose h.choose_spec.choose)

@[simps] def copy (g : Perm Site) : Probe K where
  sites := g '' p.sites
  countable := p.countable.image g
  ideal := perm g p.ideal
  part := perm g p.part
  source := perm g p.source
  kernel := perm g p.kernel
  price := p.price
  on_ideal := On.image p.on_ideal g
  on_part := On.image p.on_part g
  on_source := On.image p.on_source g
  on_kernel := On.image p.on_kernel g
  ideal_mem := K.S.V.field.perm_mem g p.ideal_mem
  part_mem := K.S.V.const.perm_mem g p.part_mem
  source_mem := K.S.V.const.perm_mem g p.source_mem
  kernel_mem := K.S.V.field.perm_mem g p.kernel_mem
  ideal_le := by simpa using p.ideal_le
  part_le := by simpa using p.part_le
  price_pos := p.price_pos
  pos := by simpa using p.pos

theorem _root_.RankTwoForms.Jets.perm_minimiser {Ω : Lin} [Sited Ω] [Complete Ω] {k : SubField Ω} {N : Ω.Sub Unit} {Λ : ℝ} (n : k N) (l : 0 ≤ Λ) (g A) :
    perm g (minimiser k Λ N A) = minimiser k Λ (perm g N) (perm g A) := by
  refine ((isMinimiser n l A).perm g).le_minimiser.antisymm ?_
  have := ((isMinimiser (k.perm_mem g n) l (perm g A)).perm g⁻¹).le_minimiser
  simpa using (perm g).mono this

theorem value_copy (n : K.S.V.const N) (g) : (p.copy g).value (perm g N) (perm g A) = perm g (p.value N A) := by
  simp [value, Jets.perm_minimiser (K.S.V.const.inf p.source_mem n) p.price_pos.le]

theorem value_perm (n : K.S.V.const N) {g : Perm Site} (h : ∀ s ∈ p.sites, g s = s) : p.value (perm g N) (perm g A) = perm g (p.value N A) := by
  rw [← p.value_copy n]
  simp [value, On.fixed p.on_ideal h, On.fixed p.on_part h, On.fixed p.on_source h, On.fixed p.on_kernel h]

theorem jets_sys (c : K.S.V.const N) (n : On p.sitesᶜ N) (a : On p.sitesᶜ A) : p.jets (sys N A) = sys (p.part ⊓ N) (p.value N A) := by
  unfold jets
  obtain ⟨T, -, d, m, b, e⟩ := ((sys N A).exists_off p.countable).choose_spec.choose_spec
  obtain ⟨g, h, x, y⟩ := Jets.exists_perm_fix p.countable e.symm n a (On.compl m d) (On.compl b d)
  refine (sys_eq_iff.2 ⟨g, ?_, ?_⟩).symm
  · simp [On.fixed p.on_part h, x]
  · rw [← p.value_perm c h, x, y]

theorem jets_copy {X : Sys (Fun K.k)} (x : K.S.V.const X.source) (g) : (p.copy g).jets X = p.jets X := by
  obtain ⟨N, A, T, -, d, n, a, rfl⟩ := X.exists_off p.countable
  rw [Sys.source_mem_sys] at x
  have off {Z : (Fun K.k).Sub Unit} (z : On T Z) : On (p.copy g).sitesᶜ (perm g Z) := g.image_compl _ ▸ On.image (On.compl z d) g
  rw [p.jets_sys x (On.compl n d) (On.compl a d), ← sys_perm g N, jets_sys _ (K.S.V.const.perm_mem g x) (off n) (off a), p.value_copy x, ← sys_perm g (p.part ⊓ N)]
  simp [-sys_perm]

theorem isMinimiser (n : K.S.V.const N) (A) : IsMinimiser K.S.V.const p.price (p.source ⊓ N) (p.kernel ⊔ A)
    (minimiser K.S.V.const p.price (p.source ⊓ N) (p.kernel ⊔ A)) := Maass.isMinimiser (K.S.V.const.inf p.source_mem n) p.price_pos.le _

theorem value_le (n : K.S.V.const N) (A) : p.value N A ≤ p.part ⊓ N :=
  inf_le_inf_left _ (sup_le inf_le_right ((p.isMinimiser n A).le.trans inf_le_right))

theorem value_mem (n : K.S.V.const N) (A) : K.S.V.field (p.value N A) :=
  K.S.V.field.inf (K.S.V.le p.part_mem) (Class.sup _ (K.S.V.field.inf p.ideal_mem (K.S.V.le n)) (K.S.V.le (p.isMinimiser n A).mem))

theorem on_value (n : On S N) (a : On S A) : On (p.sites ∪ S) (p.value N A) := by
  have := p.on_ideal; have := p.on_part; have := p.on_source; have := p.on_kernel
  have : On (p.sites ∪ S) (minimiser K.S.V.const p.price (p.source ⊓ N) (p.kernel ⊔ A)) := on_minimiser p.price_pos.le (by sites) (by sites)
  unfold value; sites

theorem value_mono (n : K.S.V.const N) (n' : K.S.V.const N') (l : N ≤ N') (a : A ≤ A') : p.value N A ≤ p.value N' A' :=
  inf_le_inf_left _ (sup_le_sup (inf_le_inf_left _ l) (minimiser_mono (K.S.V.const.inf p.source_mem n) (K.S.V.const.inf p.source_mem n') p.price_pos.le le_rfl
    (inf_le_inf_left _ l) (sup_le_sup_left a _)))

theorem value_const (c : K.S.V.const N) (q : K.S.V.const Q) (n : On S N) (a : On S A) (o : On (p.sites ∪ S)ᶜ Q) : p.value (N ⊓ Q) A = p.value N A ⊓ Q := by
  have := p.on_ideal; have := p.on_source; have := p.on_kernel
  have : On (p.sites ∪ S) (minimiser K.S.V.const p.price (p.source ⊓ N) (p.kernel ⊔ A)) := on_minimiser p.price_pos.le (by sites) (by sites)
  rw [value, value, ← inf_assoc p.source, Jets.minimiser_inf K.S.V.rich (K.S.V.const.inf p.source_mem c) q p.price_pos _ _ o, inf_assoc p.part,
    Indep.sup_inf, inf_assoc] <;> sites

theorem value_inf_le (c : K.S.V.const N) (q : K.S.V.const Q) (n : On S N) (a : On S A) (o : On (p.sites ∪ S)ᶜ Q) (A') :
    p.value N A ⊓ Q ≤ p.value (N ⊓ Q) (A ⊔ A') :=
  p.value_const c q n a o ▸ p.value_mono (K.S.V.const.inf c q) (K.S.V.const.inf c q) le_rfl le_sup_left

end Probe
end RankTwoForms
