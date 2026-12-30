import Gln.GaussianModel.RankTwo.Congruence.Fibre.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.SubsystemPair
import Gln.GaussianModel.RankTwo.Congruence.Fibre.MeanOrder
import Gln.GaussianModel.RankTwo.Congruence.Fibre.UniformProportion

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points ValuedField Filter Topology Leaf Leaf.Column
variable {τ : Scale} {L Ω K : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  [Tensor K] [ValuedField K] {Φ : Far W} {𝓜 : Integers.Model S Y Φ} {O A X} (h : 𝓜.Has O A X) {r ε : ℝ}
include h

theorem exists_core {M : 𝓜.E.Sub Unit} {v κ ζ D : ℝ} (m : On 𝓜.line.sitesᶜ M) (v0 : 0 ≤ v) (k0 : 0 ≤ κ) (z0 : 0 < ζ) (e : 0 < ε)
    (dim : Φ.gauss.hull (ζ⁻¹ * κ) (𝓜.up M) (red <| A ·) + ε ≤ D) : ∃ Z ≤ M, On 𝓜.line.sitesᶜ Z ∧ rk Z ≤ v ∧
      Φ.gauss.hull κ (𝓜.up M) (red <| A ·) ≤ Φ.gauss.hull κ (𝓜.up Z) (red <| A ·) + max (D - v) 0 + ζ * D + ε := by
  obtain ⟨J, -, cost⟩ := 𝓜.minimiser h M (ζ⁻¹ * κ) (by positivity) ε e
  obtain ⟨U, l, c, o⟩ := On.exists_countable m
  obtain ⟨V, cV, j⟩ := exists_on J
  obtain ⟨g, fix, d⟩ := exists_copy (c.union X.countable) (cV.mono Set.sdiff_subset) 𝓜.line.countable Set.disjoint_sdiff_right
  have off : On 𝓜.line.sitesᶜ (perm g J) := On.mono (On.image j g) (by have := X.disjoint; simp only [Set.disjoint_left] at d this; grind)
  rw [← (perm g).excess_hom_eq, On.fixed (On.inl o) fix, ← Integers.share_perm_eq (S := U ∪ X.sites) _ _ (fun z => red.on (On.inr (𝓜.on_kernel h z))) fix, ← SitedFieldEmbedding.map_perm] at cost
  generalize perm g J = J at cost off
  obtain ⟨Z, i, o, rank, near⟩ := exists_small 𝓜.line.countable m off v0 e
  have a := Φ.gauss.hull_le_add_excess κ (𝓜.up M) (𝓜.up (J ⊔ Z)) (red <| A ·)
  rw [Emb.excess_hom_eq, Hom.map_sup] at a
  have s := mul_nonneg (by positivity : 0 ≤ ζ⁻¹ * κ) (Φ.gauss.share_nonneg (red <| A ·) (𝓜.up J))
  have b : κ * Φ.gauss.share (red <| A ·) (𝓜.up J) ≤ ζ * D := by rw [← inv_mul_le_iff₀ z0]; linarith [exc_nonneg M J]
  have : max (exc M J - v) 0 ≤ max (D - v) 0 := by gcongr; linarith
  exact ⟨Z, i, o, rank, by linarith [Φ.gauss.hull_sup_le (𝓜.up J) (𝓜.up Z) (red <| A ·) k0, Φ.gauss.hull_le_mul κ (𝓜.up J) (red <| A ·)]⟩

theorem Pair.types {M Z} (p : Pair 𝓜.line.sites (Φ.gauss.share (red <| A ·) <| 𝓜.up ·) r ε M Z) {T : Setting K 𝓜.leaf} {φ} {f : Component.Level}
    {m o b ρ η ζ δ : ℝ} (orders : Orders 𝓜 A X M (fun j Λ => o - ρ * ![f, 0] j Λ) r b m ζ) (type : Descent.IsType φ) (near : ∀ Λ, |ρ * (f Λ - φ Λ)| ≤ ζ)
    (link : T.O.Linked) (rank : O.rank = r) (r0 : 0 < r) (m0 : 0 ≤ m) (le : o ≤ m) (z : 2 * ζ ≤ η)
    (loss : (Rows.mean T.𝒰 fun g => |X.r g - r|) = 0 →
      ∀ Z, ∀ᶠ θ in atTop, ((Rows.mean T.𝒰).prod (ultrafilterLimitMean (T.S.point T.ρ)) fun z => exc Z (T.V.tube X z) - excMod θ Z (T.V.tube X z)) ≤ δ)
    (small : (m + 1) * (r - Φ.gauss.share (red <| A ·) (𝓜.up (M 0 ⊔ M 1)) + ε + δ) ≤ η * r) :
    ∃ ν o', Tame ν ∧ T.Sized X r ν ∧ T.Typed X r (fun g => o' g - p.factor * ρ * φ g) η (lat (T.V.emb (𝓜.down (p.sys true)))) ∧
      T.Typed X r o' η (lat (T.V.emb (𝓜.down (p.sys false)))) ∧ Rows.mean T.𝒰 ν - Rows.mean T.𝒰 o' ≤ b - o + η := by
  obtain ⟨ν, c, tν, tc, deg, slack, short⟩ := orders p.part fun k a => ⟨p.off k a, p.le k a⟩
  have z0 := (abs_nonneg _).trans (near default)
  have tφ : Tame fun g : Lattices.G => φ g :=
    ⟨type.measurable.comp (by fun_prop), type.bdd.comp _, fun g => by simpa using congrArg φ (Lattices.mk_mul_slide g 1)⟩
  have sized : T.Sized X r ν := ⟨r0, by simpa [𝓜.rank h, rank] using Integers.Leaves.ae_leafShare h T.le ⊤,
    deg.sharp _ (.of_forall fun g => (le_abs_self _).trans (tν.bdd.choose_spec g))⟩
  have key (k) : T.Typed X r (fun g => o - c g / r - Φ.gauss.share (red <| A ·) (𝓜.up (p.part k 0)) / r * ρ * φ g) η (lat (T.V.emb (𝓜.down (p.sys k)))) := by
    obtain ⟨e, s, l⟩ := short k
    have be := s.bdd
    have := Integers.Frames.Mostly.mean_le ⟨e, s, fun _ => le_rfl⟩ T.le
    refine typed (e := fun g => e g + ζ * r) link sized (((Tame.const o).sub (tc.div_const r)).sub ((Tame.const _).mul tφ))
      (𝓜.down.on (p.off_sys k)) m0 (by fun_prop) (fun g => by positivity [s.nonneg g])
      (by simp; nlinarith) (fun g => ?_) tν (loss sized.rank _) (le_trans ?_ small)
    · have a := l g
      have sum := p.sum_le k
      rw [show Finset.univ.sup (p.part k) = p.sys k by simp [Finset.univ_fin2, sys]] at a
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, MeasureTheory.SimpleFunc.coe_zero, Pi.zero_apply] at a sum
      have s0 := Φ.gauss.share_nonneg (red <| A ·) (𝓜.up (p.part k 0))
      have s1 := Φ.gauss.share_nonneg (red <| A ·) (𝓜.up (p.part k 1))
      generalize Φ.gauss.share (red <| A ·) (𝓜.up (p.part k 0)) = σ at *
      linear_combination a + mul_le_mul_of_nonneg_right sum (sub_nonneg.2 le) + σ * (abs_le.1 (near g)).2 + ζ * (sum + s1) -
        ρ * φ g * mul_div_cancel₀ σ r0.ne' - mul_div_cancel₀ (c g) r0.ne'
    · gcongr _ * (?_ + _); rw [Integers.Leaves.share_tubes h T.le (T.generic _), sys]; linarith [p.generates k]
  refine ⟨ν, _, tν, sized, ?_, key false, ?_⟩
  · convert key true using 2; rw [factor]; ring
  have : (Rows.mean T.𝒰 fun g => r * ν g + c g) ≤ r * b + ζ * r := le_of_tendsto (Rows.tendsto_mean T.le _) (T.le slack)
  have : Rows.mean T.𝒰 c / r ≤ b + ζ - Rows.mean T.𝒰 ν := by rw [div_le_iff₀ r0]; simp at this; linarith
  simp [Rows.mean_lattice T.le φ type.measurable type.bdd, type.mean]; linarith

end RankTwoForms.Congruence.Fibre
