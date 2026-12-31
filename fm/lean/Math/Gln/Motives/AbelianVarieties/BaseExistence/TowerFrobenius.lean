import Gln.Motives.AbelianVarieties.BaseExistence.StabiliserUnits
import Gln.Motives.AbelianVarieties.BaseExistence.SelectedPrimes
import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open GaussianVarieties.Pascal GaussianVarieties.Setting GaussianVarieties.Ground

theorem inv_smul_mem {G A : Type*} [Group G] [Finite G] [MulAction G A] {g : G} {s : Set A} (h : ∀ x ∈ s, g • x ∈ s) : ∀ x ∈ s, g⁻¹ • x ∈ s := by
  obtain ⟨k, e⟩ : g⁻¹ ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g))
  rw [← show g ^ k = g⁻¹ from e]
  clear e
  induction k with
  | zero => simp
  | succ k ih => exact fun x m => by rw [pow_succ, mul_smul]; exact ih _ (h x m)

theorem smul_mem_of_not_unit {n p : ℕ} {𝔭 : Ideles.Place (layer n)} (ne : p ≠ 0) {σ : GalQ}
    (h : ∀ a ∈ localRing 𝔭, σ (p * a) ∈ localRing 𝔭 → σ (p * a) ≠ 0 → (σ (p * a))⁻¹ ∉ localRing 𝔭) : ∀ x ∈ 𝔭.asIdeal, GalQ.res (layer n) σ • x ∈ 𝔭.asIdeal := by
  intro x m
  by_contra out
  have ne' : (p : layer n) ≠ 0 := mod_cast ne
  have small : 𝔭.valuation (layer n) (x : layer n) < 1 := (𝔭.valuation_lt_one_iff_mem x).2 m
  have unit : 𝔭.valuation (layer n) (GalQ.res (layer n) σ x) = 1 :=
    (𝔭.valuation_le_one (GalQ.res (layer n) σ • x)).antisymm (le_of_not_gt fun l => out ((𝔭.valuation_lt_one_iff_mem _).1 l))
  obtain ⟨e, lt⟩ := exists_pow_lt₀ small (Units.mk0 _ ((𝔭.valuation (layer n)).ne_zero_iff.2 ne'))
  have int : 𝔭.valuation (layer n) ((x : layer n) ^ e / p) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ lt.le zero_le
  have eq : σ (p * algebraMap (layer n) Qbar ((x : layer n) ^ e / p)) = algebraMap (layer n) Qbar (GalQ.res (layer n) σ x ^ e) := by
    rw [← map_natCast (algebraMap (layer n) Qbar), ← map_mul, mul_div_cancel₀ _ ne', ← map_pow (GalQ.res (layer n) σ)]
    generalize (x : layer n) ^ e = y
    exact (coe_res σ y).symm
  have one : 𝔭.valuation (layer n) (GalQ.res (layer n) σ x ^ e) = 1 := by rw [map_pow, unit, one_pow]
  replace h := h _ ⟨_, int, rfl⟩
  rw [eq] at h
  generalize GalQ.res (layer n) σ x ^ e = y at one h
  refine h ⟨y, one.le, rfl⟩ ?_ ⟨y⁻¹, ?_, map_inv₀ ..⟩
  · rw [map_ne_zero]
    rintro rfl
    simp at one
  · exact ((map_inv₀ ..).trans (by rw [one, inv_one])).le

variable [GaussianVarieties.Ground]

theorem ae_keeps {n} {p : Nat.Primes} {𝔭 : Ideles.Place (layer n)} (mem : (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) :
    ∀ᵐ v, 0 < order (matrices.splitting.part n 𝔭) v → ∀ z, Fixes z v → modulus z = p → ∀ x ∈ 𝔭.asIdeal, GalQ.res (layer n) (galOf z)⁻¹ • x ∈ 𝔭.asIdeal := by
  filter_upwards [ae_not_unit (part_localRing matrices mem)] with v h pos z fix mod
  have k := smul_mem_of_not_unit (𝔭 := 𝔭) (σ := galOf z) p.2.ne_zero (h pos z fix mod)
  have k' := inv_smul_mem (g := GalQ.res (layer n) (galOf z)) (s := (𝔭.asIdeal : Set (𝓞 (layer n)))) fun x m => k x m
  rw [map_inv (GalQ.res (layer n))]
  exact fun x m => k' x m

open GaussianFoundations.Galois in
theorem exists_galExt (σ : GalQ) : ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, field matrices X → galExt g X = numberFields σ X := by
  obtain ⟨f, -, onto, e⟩ := numberFields.exists_onto galExt ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => Iff.rfl) fun _ _ _ ⟨_, x, k⟩ => k ▸ field_le x
  obtain ⟨g, rfl⟩ := onto σ
  exact ⟨g, fun x => e g x⟩

open GaussianFoundations.Galois in
theorem exists_fixes_of_period {v u} (h : u ∈ Arakelov.Places.tower.act.periods v) :
    ∃ z, Fixes z v ∧ z.1.toAdd = (Flow.prod GalQ).pos u ∧ (galOf z)⁻¹ = Flow.snd GalQ u := by
  obtain ⟨g, e⟩ := exists_galExt (Flow.snd GalQ u)
  obtain ⟨H, _, E, k, -⟩ := RankTwoForms.exists_subgroup galExt Θ.constants_le theta_le field_le
  have moved {ι : Type} [Finite ι] {X : L.Sub ι} (x : field matrices X) :
      flow ((Flow.prod GalQ).pos u) (galExt g X) = translate matrices ((Flow.prod GalQ).pos u) (Flow.snd GalQ u)⁻¹ X := by
    rw [e x, Arakelov.Places.translate_eq x]
  obtain ⟨a, fix⟩ := E.conjugate_point (act (.ofAdd ((Flow.prod GalQ).pos u), g⁻¹)) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (Integers.point v) (Integers.point v) fun ι _ X x => by
    rw [act_apply, inv_inv, toAdd_ofAdd, moved x]
    exact (h ι X x).symm
  have apply {ι : Type} [Finite ι] {X : L.Sub ι} (x : Kbar X) :
      act (.ofAdd ((Flow.prod GalQ).pos u), (a.1 * g)⁻¹) X = flow ((Flow.prod GalQ).pos u) (galExt g (E a X)) := by
    rw [act_apply, inv_inv, toAdd_ofAdd, galExt.mul_apply _ _ x, k]
  refine ⟨(.ofAdd ((Flow.prod GalQ).pos u), (a.1 * g)⁻¹), fun _ _ X x => ?_, rfl, inv_eq_iff_eq_inv.2 (translate_injective (t := (Flow.prod GalQ).pos u) fun X x => ?_)⟩
  · have := fix x
    rw [act_apply, inv_inv, toAdd_ofAdd] at this
    rw [apply x]
    exact this.symm
  · refine .trans ?_ (act_eq (.ofAdd ((Flow.prod GalQ).pos u), (a.1 * g)⁻¹) x)
    rw [apply (field_le x), (E.fixed_iff.1 x).2, moved x]

theorem ae_isFrobenius (p : Nat.Primes) : ∀ᵐ v, 0 < order (matrices.splitting.div p) v → ∀ z, Fixes z v → modulus z = p → IsFrobenius p (galOf z)⁻¹ := by
  filter_upwards [Arakelov.Places.ae_periods, Arakelov.Places.ae_over] with v h o pos z fix mod
  exact Arakelov.Places.isFrobenius (Arakelov.Places.likely_over (P := fun p v => Arakelov.Places.periods v = .zmultiples (Real.log p))
    (Arakelov.Places.ae_periods.mono fun _ h p o => h.1 (some p) o)) (h.1 (some p) ((o (some p)).2 pos)) fix mod

theorem atPrimes_tower : AtPrimes matrices.splitting Arakelov.Places.tower.act.periods (Flow.snd GalQ) := by
  intro p n 𝔭 mem
  obtain ⟨m, l, frob⟩ := exists_layer_isFrob mem
  have keeps := (eventually_all_finite (finite_over m p)).2 fun 𝔓 h => ae_keeps h
  filter_upwards [keeps, ae_exists_divides matrices.splitting l mem, ae_isFrobenius p,
    order_inf (matrices.splitting.part_nonneg n 𝔭) (matrices.splitting.div_nonneg p)] with v keeps up is inf pos u per e
  obtain ⟨z, fix, time, gal⟩ := exists_fixes_of_period per
  have mod : modulus z = p := by rw [modulus_apply, time, e, Real.exp_log (Nat.cast_pos.2 p.2.pos)]
  obtain ⟨𝔓, d, pos'⟩ := up pos
  have mem' : (p.1 : 𝓞 (layer m)) ∈ 𝔓.asIdeal := by simpa using Ideal.mem_comap.1 (Eq.ge d mem)
  rw [inf_eq_left.2 (part_le_div _ mem)] at inf
  rw [← gal]
  exact frob 𝔓 d _ (is (pos.trans_le (inf.le.trans (min_le_right ..))) z fix mod) (keeps 𝔓 mem' pos' z fix mod)

end AbelianMotives.BaseExistence₄
