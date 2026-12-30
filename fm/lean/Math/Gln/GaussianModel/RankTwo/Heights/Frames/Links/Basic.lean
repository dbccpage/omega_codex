import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.BalancedLatticeValues

noncomputable section
namespace RankTwoForms.Heights.Huge
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set Space

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j}
  {N N' M : Space ℋ.K ℋ.Q.P} {v : Weight ℋ.Q.P} {A : ℋ.Q.P → ℋ.K.Sub Unit} {m : ℋ.Q.P → ℝ} {X X' : ℋ.K.Mod Unit} {R : ℋ.K.Sub Unit} {H η η' c c' μ : ℝ}

theorem _root_.RankTwoForms.Heights.Space.Valid.share_inf (m : M.Valid) (v : Weight ℋ.Q.P) (r : On M.sitesᶜ R) (a : ∀ z, On M.sitesᶜ (A z)) :
    v.share (fun z => M.kernel z ⊔ A z) (M.source ⊓ R) = M.rank * v.share A R := by
  simp only [Weight.share, excess_inf_sup_of_on_compl₂ m.source_on (m.kernel_on _) r (a _), m.rank_eq, Weight.const_mul]

theorem _root_.RankTwoForms.Heights.Space.carries_mul_iff [v.IsMean] (m : M.Valid) (n : N.Valid) (n' : N'.Valid) (d : Disjoint M.sites N.sites)
    (d' : Disjoint M.sites N'.sites) (a : ∀ z, On M.sitesᶜ (A z)) (k : ∀ z, N'.kernel z ≤ A z) (p : 0 ≤ H) :
    (M * N).Carries (M * N') v (fun z => M.kernel z ⊔ A z) H η ↔ N.Carries N' v A H η := by
  rw [carries_iff (m.mul n' d') (fun z => sup_le_sup_left (k z) _) p, m.lenShare_mul_eq_rank_mul_lenShare_sup (On.compl n.source_on d) (On.compl n'.source_on d') a,
    carries_iff n' k p, mul_rank, mul_left_comm, mul_le_mul_iff_right₀ m.rank_pos]

namespace Link
variable (h : ℋ.Link N N' A H η)
include h

protected theorem symm : ℋ.Link N' N A H η :=
  ⟨h.valid', h.valid, h.sites.symm, h.rank.symm, h.sites ▸ h.kernel_on, fun z => sup_comm (N.kernel z) _ ▸ h.le z, fun v m => (h.carries v m).symm⟩

protected theorem mono (p : 0 ≤ H) (l : η ≤ η') : ℋ.Link N N' A H η' :=
  have := h.valid.rank_pos
  have := h.valid'.rank_pos
  { h with carries v m := (h.carries v m).imp (·.trans (by gcongr)) (·.trans (by gcongr)) }

protected theorem mul (m : M.Valid) (d : Disjoint M.sites N.sites) (p : 0 ≤ H) : ℋ.Link (M * N) (M * N') (fun z => M.kernel z ⊔ A z) H η := by
  have d' := h.sites ▸ d
  have a z := On.compl (h.kernel_on z) d
  have k z := sup_le_iff.1 (h.le z)
  refine ⟨m.mul h.valid d, m.mul h.valid' d', by simp [h.sites], by simp [h.rank], fun z => Class.sup _ (On.inl (m.kernel_on z)) (On.inr (h.kernel_on z)),
    fun z => sup_le (sup_le_sup_left (k z).1 _) (sup_le_sup_left (k z).2 _), fun v i => ?_⟩
  have := isMean_of_mem i
  exact (h.carries v i).imp (carries_mul_iff m h.valid h.valid' d d' a (fun z => (k z).2) p).2 (carries_mul_iff m h.valid' h.valid d' d a (fun z => (k z).1) p).2

end Link

variable (ℋ) in
structure Multiplier (N N' : Space ℋ.K ℋ.Q.P) (R : ℋ.K.Sub Unit) (H η c : ℝ) : Prop where
  nonneg : 0 ≤ H
  link : ∃ A, ℋ.Link N N' A H η ∧ ∀ v ∈ ℋ.means, v.share A R ≤ η * N.rank
  rel_on : On N.sites R
  fills : N.Fills N' R H c
  fills' : N'.Fills N R H c

theorem Link.multiplier {N : Bool → Space ℋ.K ℋ.Q.P} (h : ℋ.Link (N true) (N false) A H η) (m : M.Valid) (d : Disjoint M.sites (N true).sites) (p : 0 ≤ H)
    (r : On (M * N true).sites R) (s : ∀ v ∈ ℋ.means, v.share (fun z => M.kernel z ⊔ A z) R ≤ η * (M * N true).rank)
    (f : ∀ k, (M * N k).Fills (M * N !k) R H c) : ℋ.Multiplier (M * N true) (M * N false) R H η c := ⟨p, ⟨_, h.mul m d p, s⟩, r, f true, f false⟩

namespace Multiplier
variable (h : ℋ.Multiplier N N' R H η c)
include h

theorem valid : N.Valid := h.link.choose_spec.1.valid
theorem valid' : N'.Valid := h.link.choose_spec.1.valid'
theorem sites_eq : N.sites = N'.sites := h.link.choose_spec.1.sites
theorem rank_eq : N.rank = N'.rank := h.link.choose_spec.1.rank

protected theorem symm : ℋ.Multiplier N' N R H η c :=
  ⟨h.nonneg, h.link.imp fun _ k => ⟨k.1.symm, h.rank_eq ▸ k.2⟩, h.sites_eq ▸ h.rel_on, h.fills', h.fills⟩

protected theorem mono (l : η ≤ η') (k : c ≤ c') : ℋ.Multiplier N N' R H η' c' :=
  have := h.valid.rank_pos
  have := h.valid'.rank_pos
  ⟨h.nonneg, h.link.imp fun _ a => ⟨a.1.mono h.nonneg l, fun v m => (a.2 v m).trans (by gcongr)⟩, h.rel_on, h.fills.trans (by gcongr), h.fills'.trans (by gcongr)⟩

protected theorem mul (m : M.Valid) (d : Disjoint M.sites N.sites) : ℋ.Multiplier (M * N) (M * N') (M.source ⊓ R) H η (rk M.source / M.rank * c) := by
  obtain ⟨A, a, s⟩ := h.link
  have n := On.compl h.valid.source_on d
  have n' := On.compl h.valid'.source_on (h.sites_eq ▸ d)
  have r := On.compl h.rel_on d
  refine ⟨h.nonneg, ⟨_, a.mul m d h.nonneg, fun v i => ?_⟩, Class.inf _ (On.inl m.source_on) (On.inr h.rel_on), h.fills.mul m n n' r h.nonneg,
    h.fills'.mul m n' n r h.nonneg⟩
  rw [m.share_inf v r fun z => On.compl (a.kernel_on z) d]
  exact (mul_le_mul_of_nonneg_left (s v i) m.rank_pos.le).trans_eq (by simp; ring)

theorem lies_carry {T} (x : Lies T X) : Lies (N.sites ∪ T) (N.carry N' R H X) := by
  have := h.valid.source_on
  have := h.sites_eq ▸ h.valid'.source_on
  have := h.rel_on
  unfold carry null Space.lat; sites

theorem mul_carry (m : M.Valid) (d : Disjoint M.sites N.sites) (x : Lies M.sitesᶜ X) :
    M.lat * N.carry N' R H X = (M * N).carry (M * N') (M.source ⊓ R) H (M.lat * X) := by
  have n := On.compl h.valid.source_on d
  have n' := On.compl h.valid'.source_on (h.sites_eq ▸ d)
  have r := On.compl h.rel_on d
  have s := m.source_on
  have z : Lies M.sitesᶜ (N.null N' R H) := by unfold null Space.lat; sites
  rw [carry, carry, ← m.mul_null n n' r, m.lat_mul_lat n', mul_inf_eq (by unfold Space.lat; sites) (by unfold Space.lat; sites),
    mul_sup_eq (by unfold Space.lat; sites) (by unfold Space.lat; sites)]

theorem share_le (i : v ∈ ℋ.means) (o : ∀ z, m z ∈ Icc 0 H) (x : X ≤ N.lat) (l : X' ≤ N.carry N' R H X) : N'.share v m X' ≤ N.share v m X + 2 * η * H := by
  obtain ⟨A, a, s⟩ := h.link
  have := isMean_of_mem i
  have p := h.valid.rank_pos
  have k := (a.carries v i).1.lenShare_le h.valid' a.le x (l.trans carry_le) (l.trans inf_le_right) h.nonneg o
  rw [← h.rank_eq] at k
  rw [Space.share, Space.share, ← h.rank_eq, div_add' _ _ _ p.ne']
  gcongr ?_ / _
  linarith [mul_le_mul_of_nonneg_left (s v i) h.nonneg]

theorem lenHull_le (i : v ∈ ℋ.means) (o : ∀ z, m z ∈ Icc 0 H) (x : X ≤ N.lat) (x' : X' ≤ N'.lat) (l : 0 ≤ μ) :
    v.lenHull μ X' (N'.vanish m) ≤ v.lenHull μ X (N.vanish m) + len X' (N.carry N' R H X) + 2 * η * H * μ * N.rank := by
  obtain ⟨A, a, s⟩ := h.link
  have := isMean_of_mem i
  have k := (a.carries v i).1.lenHull_le (R := R) h.valid' a.le x x' h.nonneg o l
  rw [← h.rank_eq, ← len_carry x'] at k
  linarith [mul_le_mul_of_nonneg_left (s v i) (mul_nonneg l h.nonneg)]

theorem lenHull_lat_le (i : v ∈ ℋ.means) (o : ∀ z, m z ∈ Icc 0 H) (l : 0 ≤ μ) :
    v.lenHull μ N'.lat (N'.vanish m) ≤ v.lenHull μ N.lat (N.vanish m) + (c + 2 * η * H * μ) * N.rank := by
  have := h.fills.len_carry_le h.nonneg (Within.refl N.lat)
  rw [len_self, ← h.rank_eq] at this
  linarith [h.lenHull_le i o le_rfl le_rfl l]

end Multiplier
end RankTwoForms.Heights.Huge
