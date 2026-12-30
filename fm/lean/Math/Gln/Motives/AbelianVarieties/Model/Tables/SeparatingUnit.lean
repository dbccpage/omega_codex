import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

noncomputable section
namespace ShtukaTheory.Galois
open NumberField IsDedekindDomain
open Weights.Field (placeOf)

section
variable {v : AlgebraicPrime} (h : v.p.Prime) {x y : Qbar}
include h

theorem abs_eq_one_of_sub (a : v.abs (x - y) < 1) (e : v.abs y = 1) : v.abs x = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun l => ((AlgebraicPrime.abs_lt_one_congr h a).1 l).ne e)
  simpa using (AlgebraicPrime.isNonarchimedean h (x - y) y).trans (max_le a.le e.le)

theorem abs_pow_sub_pow (a : v.abs (x - y) < 1) (e : v.abs y = 1) (n : ℕ) : v.abs (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + y ^ n * (x - y) by ring]
    exact (AlgebraicPrime.isNonarchimedean h _ _).trans_lt (by simp [abs_eq_one_of_sub h a e, e, ih, a])

end

variable (K : IntermediateField ℚ Qbar) [NumberField K]

def placeBelow (v : AlgebraicPrime) (h : v.p.Prime) : HeightOneSpectrum (𝓞 K) :=
  placeOf (algebraMap (𝓞 K) (𝓞 Qbar)) (v.ideal h) h (AlgebraicPrime.p_mem_ideal h)

variable {K}

theorem mem_placeBelow {v : AlgebraicPrime} {h : v.p.Prime} {x : 𝓞 K} : x ∈ (placeBelow K v h).asIdeal ↔ v.abs ((x : K) : Qbar) < 1 :=
  Iff.rfl

theorem placeBelow_eq_iff {u v : AlgebraicPrime} (hu : u.p.Prime) (hv : v.p.Prime) (e : v.p = u.p) :
    placeBelow K v hv = placeBelow K u hu ↔ ∃ g ∈ K.fixingSubgroup, g • u = v := by
  constructor
  · intro k
    have : IsGalois K Qbar := IsGalois.tower_top_of_isGalois ℚ K Qbar
    obtain ⟨g, hg⟩ := Weights.Field.exists_smul_mem_iff (placeBelow K u hu).asIdeal (v.ideal hv) (u.ideal hu)
      ⟨by rw [← k]; rfl⟩ ⟨rfl⟩
    refine ⟨(g.restrictScalars ℚ).symm, fun x => g.symm.commutes x, ?_⟩
    exact AlgebraicPrime.ext_ideal hu e fun x hx => hg ⟨x, hx⟩
  · rintro ⟨g, hg, rfl⟩
    ext x
    have : g.symm ((x : K) : Qbar) = (x : K) := K.fixingSubgroup.inv_mem hg (x : K)
    rw [mem_placeBelow, mem_placeBelow, AlgebraicPrime.smul_abs, this]

theorem exists_near {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime) (t : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∃ α : K, ∀ (v : AlgebraicPrime) (m : v.p ∈ A), v.abs (α - t (placeBelow K v (hA _ m))) < 1 := by
  have ne : Ideal.span {((∏ q ∈ A, q : ℕ) : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact Finset.prod_ne_zero_iff.2 fun q m => (hA q m).ne_zero
  have fin := Ideal.finite_factors ne
  obtain ⟨α, hα⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := fin.toFinset)
    (fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal) (fun _ => 1) (fun w _ => w.prime)
    (fun w _ w' _ n e => n (HeightOneSpectrum.ext e)) fun w => (t w : 𝓞 K)
  refine ⟨α, fun v m => ?_⟩
  have mem : placeBelow K v (hA _ m) ∈ fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine Ideal.dvd_span_singleton.2 (mem_placeBelow.2 ?_)
    have := (AlgebraicPrime.abs_intCast_lt_iff (hA _ m) (∏ q ∈ A, q : ℕ)).2 (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun q => q) m))
    rw [Int.cast_natCast] at this
    exact this
  have := hα _ mem
  rw [pow_one, mem_placeBelow] at this
  exact this

theorem exists_unit {D : Subgroup GalQ} (o : IsOpen (D : Set GalQ)) {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime ∧ 5 ≤ q) {u : AlgebraicPrime} (m : u.p ∈ A) :
    ∃ α : Qbar, (∀ g ∈ D, g α = α) ∧ (∀ v : AlgebraicPrime, v.p ∈ A → v.abs α = 1) ∧
      ∀ v : AlgebraicPrime, v.p = u.p → (v.abs (α ^ (u.p / 2) - 1) < 1 ↔ ∃ g ∈ D, g • u = v) := by
  classical
  obtain ⟨K, _, rfl⟩ := exists_fixingSubgroup o
  obtain ⟨hu, five⟩ := hA _ m
  have := Fact.mk hu
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective.exists.1
    (FiniteField.exists_nonsquare (F := ZMod u.p) (by rw [ZMod.ringChar_zmod_n]; omega))
  have n0 : (n : ZMod u.p) ≠ 0 := fun e => hn (e ▸ .zero)
  let t (w : HeightOneSpectrum (𝓞 K)) : ℤ := if Weights.Field.below w = u.p ∧ w ≠ placeBelow K u hu then n else 1
  have bel (v : AlgebraicPrime) (h : v.p.Prime) : Weights.Field.below (placeBelow K v h) = v.p := Weights.Field.below_placeOf ..
  obtain ⟨α, near⟩ := exists_near (fun q m => (hA q m).1) t
  have unit (v : AlgebraicPrime) (h : v.p.Prime) : v.abs (t (placeBelow K v h)) = 1 := by
    simp only [t, bel]
    split_ifs with c
    · exact AlgebraicPrime.abs_intCast_eq_one h fun d => n0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (c.1 ▸ d))
    · simp
  refine ⟨α, fun g hg => hg α, fun v hv => abs_eq_one_of_sub (hA _ hv).1 (near v hv) (unit v _), fun v e => ?_⟩
  have hv : v.p.Prime := e ▸ hu
  have k : v.abs (α ^ (u.p / 2) - t (placeBelow K v hv) ^ (u.p / 2)) < 1 :=
    abs_pow_sub_pow hv (near v (e ▸ m)) (unit v _) _
  rw [← placeBelow_eq_iff hu hv e]
  refine ⟨fun h => by_contra fun ne => hn ((ZMod.euler_criterion _ n0).2 ?_), fun c => by simpa [t, c] using k⟩
  rw [show t (placeBelow K v hv) = n from ite_eq_left ⟨(bel v hv).trans e, ne⟩, v.abs.map_sub] at k
  have d := (AlgebraicPrime.abs_intCast_lt_iff hv (n ^ (u.p / 2) - 1)).1 (by simpa using AlgebraicPrime.abs_sub_lt_trans hv k h)
  rw [e, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at d
  simpa [sub_eq_zero] using d

end ShtukaTheory.Galois
