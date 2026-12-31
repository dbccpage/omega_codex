import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.ProductFibre
import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.NearFormulaCuts
import Gln.GaussianModel.RankTwo.Descent.Pairing.Defs

noncomputable section
namespace RankTwoForms.Descent.Newton
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory ValuedField Points Presented
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Y : Presented K S}
  {M : Y.Fibre f} {Q : Quadrics S f} {α β : Lattices.Lat → ℝ} {Λ κ a e u u' v v' C ε : ℝ} {U : Set Lattices.Lat} {p : ℝ × ℝ}

def areaOver (α β : Lattices.Lat → ℝ) (U : Set Lattices.Lat) (u u' : ℝ) : ℝ :=
  (∫ x in U, α x * β x) + u * (∫ x in U, β x) + u' * (∫ x in U, α x) + u * u' * volume.real U

theorem area_eq (s c) (mα : Measurable α) (mβ : Measurable β) (bα : Bdd α) (bβ : Bdd β) (u : MeasurableSet U) :
    area s c α β U = areaOver α β U (c 0 + s.1) (c 1 + 2 * s.2) + areaOver α β Uᶜ (c 0 + 2 * s.1) (c 1 + s.2) := by
  have int {φ : Lattices.Lat → ℝ} {μ : Measure _} [IsFiniteMeasure μ] (m : Measurable φ) (b : Bdd φ) : Integrable φ μ :=
    b.elim fun C c => .of_bound m.aestronglyMeasurable C (.of_forall c)
  have e (U u u') : areaOver α β U u u' = ∫ x in U, (α x + u) * (β x + u') := by
    simp only [show ∀ x, (α x + u) * (β x + u') = α x * β x + u * β x + u' * α x + u * u' from fun x => by ring]
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, areaOver, mul_comm (u * u')]
    all_goals exact int (by fun_prop) (by fun_prop)
  have : Measurable (U.indicator (1 : Lattices.Lat → ℝ)) := measurable_one.indicator u
  have : Bdd (U.indicator (1 : Lattices.Lat → ℝ)) := (Bdd.const 1).indicator U
  rw [e, e, area, ← integral_add_compl u (int (by fun_prop) (by fun_prop))]
  congr 1
  · exact setIntegral_congr_fun u fun x m => by simp only [Set.indicator_of_mem m, Pi.one_apply]; ring
  · exact setIntegral_congr_fun u.compl fun x (m : x ∉ U) => by norm_num [m]

namespace Factor
variable (O : Factor M Q)

theorem good {X} (h : M.HasDim Q 0 Λ (α * β) e ∧ M.HasDim Q (blocksOf p a 0) (a * Λ) (a * β ·) (a * e) ∧
      M.HasDim Q (blocksOf p 0 a) (a * Λ) (a * α ·) (a * e) ∧ M.HasDim Q (blocksOf p a a) (a ^ 2 * Λ) (fun _ => a ^ 2) (a ^ 2 * e))
    (r : Q.HasRect X (exc (Fun.const K O.N) O.𝒜) U a p u u' ε) (m : MeasurableSet U) (a0 : 0 < a) (u0 : 0 ≤ u) (u0' : 0 ≤ u') (e0 : 0 ≤ e)
    (le : (1 + u) * (1 + u') ≤ κ) :
    O.product.Good (Q.above U) X 1 (Y.unit * (exc (Fun.const K O.N) (fnOver S f O.B) * (areaOver α β U u u' - κ * e) -
      κ * |Λ| * (O.δ + 3 * O.gap + 3 * exc (Fun.const K O.N) O.𝒜 * ε))) (Y.unit * (κ * |Λ|)) := by
  obtain ⟨⟨h₀, h₁, h₂, h₃⟩, η, small, r⟩ := And.intro h r
  have := Y.pos; have l := le_abs_self Λ; have := M.nonneg O.takes; have : 0 ≤ O.gap := dist_nonneg
  have := exc_nonneg (Fun.const K O.N) (fnOver S f O.B); have := (Q.above U).mass_nonneg
  have ⟨_, _, _, _⟩ := r.left.generates
  have : 0 ≤ κ := le_trans (by positivity) le
  have k := O.full (Λ' := a ^ 2 * |Λ|) h₃ (by gcongr) (by positivity) m
  rw [show blocksOf p a a = blocksOf p a 0 + blocksOf p 0 a by simp [blocksOf, blocks], Q.plain_add, Samp.map_mul, Multiset.card_add, pow_add] at k
  have c (u : ℝ) : u / a * 2 ^ ⌊a / p.1⌋₊ * (1 / 2) ^ (blocksOf p a 0).card = u / a := by simp [blocksOf, blocks]
  have c' (u : ℝ) : u / a * 2 ^ ⌊a / p.1⌋₊ * (1 / 2) ^ (blocksOf p 0 a).card = u / a := by simp [blocksOf, blocks]
  have k₀ := O.full h₀ l (abs_nonneg _) m
  rw [Q.plain_zero, Samp.map_one, Multiset.card_zero, pow_zero] at k₀
  refine (Product.good_of_hasDoubleCut (Λ := Y.unit * ((1 + u) * (1 + u') * |Λ|)) r k₀ (O.full (Λ' := a * |Λ|) h₁ (by gcongr) (by positivity) m)
    (O.full (Λ' := a * |Λ|) h₂ (by gcongr) (by positivity) m) k (by simp) (by simp) (by simp) (by simp) (by rw [c, c']; field_simp)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity)).mono ?_ (by gcongr)
  grw [← small, ← le, ← le, c, c']
  simp only [integral_const_mul, setIntegral_const, smul_eq_mul, areaOver, Pi.mul_apply]
  exact le_of_eq (by field_simp; ring)

theorem excess_product_le : exc (O.product.W ⊓ O.product.N) O.product.J ≤ exc (Y.source ⊓ O.N) O.J := by
  have := M.on_basis; have := O.on_R
  have w : On M.sites M.source := M.iso.target ▸ Class.map _ M.on_basis
  have n : On (O.T \ M.sites) O.N := O.iso.source ▸ Class.map _ O.on_R
  have n' : On (O.T \ M.sites) O.N' := O.iso.target ▸ Class.map _ O.on_R
  have a := relImage_inf_pow (Z := O.N) M.iso (by sites) Y.source
  have b := relImage_inf_pow (Z := M.source) O.iso (by sites) O.N
  simp only [pow_unit, M.iso.relImage_source, O.iso.relImage_source] at a b
  rw [← M.iso.excess_relImage inf_le_left bot_le, a, inf_comm M.source, ← O.iso.excess_relImage inf_le_left bot_le, b, inf_comm O.N']
  exact (congrArg (exc · _) (red.map_inf_of_indep (by sites))).ge.trans (red.excess_spec_le ..)

end Factor

def Bounds (M : Y.Fibre f) (P : Sys (Fun K) → Prop) (δ Λ c : ℝ) : Prop := ∀ ⦃N 𝒜 B J d ρ⦄, P (sys (Fun.const K N) 𝒜) → M.Takes J B d →
  On M.sitesᶜ N → On M.sitesᶜ 𝒜 → On M.sitesᶜ B → dist (Fun.const K N ⊓ 𝒜) (Fun.const K N ⊓ fnOver S f B) ≤ δ * ρ →
  |exc (Fun.const K N) (fnOver S f B) - ρ| ≤ δ * ρ → Y.unit * (c * ρ - Λ * d) ≤ exc (Y.source ⊓ N) J

theorem price_exists_newton_inequality_complement (h : M.HasDegrees Q α β e) (meas : MeasurableSet U) (le : (1 + u) * (1 + u') ≤ κ) (le' : (1 + v) * (1 + v') ≤ κ)
    (pos : 0 ≤ e ∧ 0 ≤ u ∧ 0 ≤ u' ∧ 0 ≤ v ∧ 0 ≤ v' ∧ 0 ≤ C) : ∃ Λ ≥ 0, ∀ c < areaOver α β U u u' + areaOver α β Uᶜ v v' - 2 * κ * e,
      ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ a in atTop, ∀ᶠ p in late,
        Bounds M (Splits Q U a p ((1 - δ) * u) ((1 - δ) * u') ((1 - δ) * v) ((1 - δ) * v') (C * δ)) δ Λ c := by
  obtain ⟨⟨Λ, h⟩, e0, _, _, _, _, _⟩ := And.intro h pos
  have : 0 ≤ κ := le_trans (by positivity) le
  refine ⟨2 * κ * |Λ|, by positivity, fun c lt => ?_⟩
  let m (δ : ℝ) := areaOver α β U ((1 - δ) * u) ((1 - δ) * u') + areaOver α β Uᶜ ((1 - δ) * v) ((1 - δ) * v') - 2 * κ * e
  have near : ∀ᶠ δ in 𝓝 0, c < m δ - δ * (|m δ| + (6 + 21 * C) * κ * |Λ|) :=
    continuousAt_const.eventually_lt (by simp only [m, areaOver]; fun_prop) (by simpa [m] using lt)
  filter_upwards [nhdsWithin_le_nhds near, Ioo_mem_nhdsGT zero_lt_one] with δ (near : _ < _) ⟨δ0, δ1⟩
  have := sub_pos.2 δ1
  have shrink {u : ℝ} (p : 0 ≤ u) : (1 - δ) * u ≤ u := mul_le_of_le_one_left p (by linarith)
  filter_upwards [h, eventually_gt_atTop 0] with a h a0
  filter_upwards [h] with p h N 𝒜 B J d ρ ⟨L, G, ⟨_, ev, lattice⟩, sub, r, r', small⟩ takes oN o𝒜 oB gap rank
  obtain ⟨b, _, vb, rfl⟩ := Sample.evaluates_iff.1 ev
  obtain ⟨N', R, iso, rfl⟩ := Samp.iso_iff.1 lattice
  obtain ⟨⟨T₁, i₁, c₁, oN⟩, T₂, i₂, c₂, o𝒜⟩ := And.intro (On.exists_countable oN) (On.exists_countable o𝒜)
  obtain ⟨⟨T₃, c₃, oJ, ob⟩, ⟨T₄, c₄, oR⟩, T₅, c₅, oB'⟩ := And.intro (exists_common_sites J b) (And.intro (exists_on R) (exists_on B))
  obtain ⟨g, fix, dj⟩ := exists_perm_disjoint (c₁.union c₂) (c₃.union c₄) M.countable (by sites)
  have eN := On.fixed (On.inl oN) fix
  have T {ι} [Finite ι] {X : K.Sub ι} (o : On (T₃ ∪ T₄) X) : On ((M.sites ∪ T₃ ∪ T₅ ∪ g '' (T₃ ∪ T₄)) \ M.sites) (perm g X) := by sites
  let O : Factor M Q := ⟨N, perm g N', J, perm g R, B, 𝒜, fun z => perm g (b z), d, _, ((M.countable.union c₃).union c₅).union ((c₃.union c₄).image g),
    by sites, T (On.inr oR), by sites, fun z => T (On.inl (ob z)), by sites, by simpa [eN] using iso.hom (perm g).toHom,
    On.fixed (On.inr o𝒜) fix ▸ vb.copy g, takes⟩
  have fibre : (sampledSystem₂ N' fun z => R.relImage (b z)).map red = sampledSystem₂ O.product.N O.product.A := by
    rw [← sampled_perm g, Samp.map_sampled_of_le _ fun z => (perm g).mono iso.relImage_le]; simp only [Hom.map_relImage]; rfl
  simp only [fibre, Sys.rank_sys] at sub r r' small
  have k := (Product.add_sub_le_rankModulo_of_separating sub (O.good h r meas a0 (by positivity) (by positivity) e0 (le_trans (by gcongr <;> exact shrink ‹_›) le))
    (O.good h r' meas.compl a0 (by positivity) (by positivity) e0 (le_trans (by gcongr <;> exact shrink ‹_›) le'))).trans O.excess_product_le
  have close := neg_le_of_abs_le O.abs_sub_le
  dsimp only [O, Factor.gap] at k close
  have ρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_right (dist_nonneg.trans gap) δ0
  have x : exc (Fun.const K N) 𝒜 ≤ 3 * ρ := by linear_combination close + gap + le_of_abs_le rank + 2 * ρ * δ1.le
  have y := neg_le_of_abs_le ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right rank (abs_nonneg (m δ))))
  have := Y.pos
  dsimp only [m] at near y
  linear_combination k + Y.unit * (ρ * near.le + y + |Λ| * κ * (small + 6 * gap + 7 * C * δ * x))

end RankTwoForms.Descent.Newton
