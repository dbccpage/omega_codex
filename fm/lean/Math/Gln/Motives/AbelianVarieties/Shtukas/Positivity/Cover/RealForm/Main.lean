import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.UnitaryToReal
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.UnitaryRepresentation
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Realise
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open ShtukaTheory.Positive.Cover Matrix
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

theorem exists_cover (F : Fit Zn c γ) (m : Motive) : ∃ (G : QGroup) (π₀ : Onto 𝒵 (Z.flow G)) (r : URep G),
    (∀ x, π₀ (𝒵.real x) = Z.tau x) ∧ Embeds r ∧ HasCoords G ∧ Nonempty (Form c γ m π₀) ∧
      ∃ (m' : Motive) (F : Form c γ m' π₀), m'.V.S = m.V.S ∧ m'.V.G = ⊤ ∧ F.H = ⊤ ∧ Function.Injective F.π := by
  classical
  have := Tied.arith F.toTied
  obtain ⟨m', top, S, ind⟩ := exists_motive m
  obtain ⟨t, ht, one, sum⟩ := exists_transversal m
  obtain ⟨O, π, mem, _, frob⟩ := exists_unitary F.isMatch F.realised m
  obtain ⟨l, lift, l1⟩ : ∃ l : GalQ → phases 𝒵, (∀ σ, γ (l σ).1 = σ) ∧ l 1 = 1 :=
    ⟨fun σ => phase (Function.surjInv F.surjective σ * (Function.surjInv F.surjective 1)⁻¹),
      fun σ => by rw [map_phase]; simp [Function.surjInv_eq F.surjective], by simp⟩
  obtain ⟨K, f, r, cf, onto, embeds, tr, H, b, hH, hb, unitary, lip⟩ := exists_induced π (t := fun a => l (t a))
    (fun g => (existsUnique_congr fun a => (mem _).trans (by simp [lift])).2 (ht (γ g.1))) (one.imp fun a e => by simp [e, l1])
  have inj : Function.Injective r.σ := embeds.choose_spec.2.injective
  obtain ⟨Y, hY⟩ : ∃ Y : Onto 𝒵 (Z.flow K), ∀ z, (Y z).g = f (phase z) := by
    refine ⟨⟨⟨.mk' (fun z => (⟨𝒵.pos z, f (phase z)⟩ : Z K)) fun x y => Z.ext (𝒵.pos_mul ..) (map_mul (f.comp phase) ..),
      Z.continuous_mk 𝒵.continuous_pos (cf.comp continuous_phase)⟩, fun z => ?_, fun _ => rfl⟩, fun _ => rfl⟩
    obtain ⟨g, e⟩ := onto z.g
    refine ⟨𝒵.real z.t * g.1, Z.ext ?_ ?_⟩
    · change 𝒵.pos _ = _
      simp [𝒵.mem_ker.1 g.2]
    · change f (phase _) = _
      rw [map_mul, phase_real, one_mul, phase_coe, e]
  replace frob : Almost c fun p u => p.1 ∉ m.V.S ∧ ∀ F, (γ u)⁻¹ * F ∈ GaussianFoundations.Motives.inertia p.1 → ∀ (j : ℕ) a,
      (p : ℂ) ^ j * (extend π ((l (t a))⁻¹ * phase u ^ j * l (t a))).trace = emb₂ (char m ((t a)⁻¹ * F ^ j * t a)) := by
    filter_upwards [frob] with p h
    filter_upwards [ae_all_iff.2 fun a => h.2 (l (t a))] with v k u i z
    exact ⟨h.1, fun F n j a => by rw [k a u i z j, lift, char_congr m p.2 h.1 n]⟩
  refine ⟨K, Y, r, fun x => Z.ext ((Y.pos_hom _).trans (𝒵.pos_real x)) (by rw [hY, phase_real, map_one]; rfl), embeds, embeds.coords,
    ⟨π.ι, H, b, ?_, unitary, lip, frob.mono fun q k => k.mono fun v k u i z F fr n => ?_⟩, m',
    ⟨r.ι, ⊤, r.σ, fun _ _ _ _ => map_mul .., fun γ => by rw [← r.inv, ← map_mul, inv_mul_cancel, map_one], ?_,
      frob.mono fun q k => k.mono fun v k u i z F fr n => ⟨by simp [top], fun h => ?_⟩⟩, S, top, rfl, inj⟩
  · simp only [onto.forall, hH]
    intro g a h c
    rw [← map_mul, hb _ a, hb _ c, hb _ (mul_mem a c), ← map_mul]
    rfl
  · obtain ⟨s, c⟩ := k u i z
    have a : phase u ∈ O ↔ F ∈ m.V.G := by
      rw [mem, map_phase, ← mul_mem_cancel_right (inertia_le_G m q.2 s n), mul_inv_cancel_left]
    rw [hY, hH]
    refine ⟨a, fun h j => ?_⟩
    obtain ⟨P, w⟩ := exists_isWeil m q.2 s fr h
    obtain ⟨x, e, -⟩ := w.trace j
    obtain ⟨o, one⟩ := one
    have d := c F n j o
    simp only [one, l1, inv_one, one_mul, mul_one] at d
    rw [e, map_intCast, extend_mem π (pow_mem (a.2 h) j)] at d
    refine ⟨x, e, Eq.trans ?_ d⟩
    rw [hb _ (a.2 h), ← map_pow]
    rfl
  · obtain ⟨c, le, -⟩ := embeds
    exact ⟨c, fun k k' i j => (dist_eq_norm ..).ge.trans
      ((dist_pi_le_iff (by positivity)).1 ((dist_pi_le_iff (by positivity)).1 (le.dist_le_mul k k') i) j)⟩
  · obtain ⟨s, c⟩ := k u i z
    obtain ⟨P, w⟩ := exists_isWeil m' q.2 (S ▸ s) fr h
    intro j
    obtain ⟨x, e, -⟩ := w.trace j
    refine ⟨x, e, ?_⟩
    rw [hY, ← map_pow, ← map_pow, tr, Finset.mul_sum, ← map_intCast emb₂, ← e, ind, sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => c F n j a

end ShtukaTheory.Positive.Realise
