import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusCycles
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.Main

noncomputable section
namespace Automorphic.Tower
open Equiv MulAction Function
variable {Y Z ι X : Type} [Group Y] [Group Z] (G : Subgroup Y) (π : Y →* Z) {θ u v x y : Y}

def Alike (u v : Y) : Prop := ∃ s : G, π (s * u * s⁻¹) = π v

def Cycles (θ : Y) (t : ι → Y) (f : ι → ℕ) : Prop :=
  ∃ g : ι → Y, (∀ i, π ((g i)⁻¹ * θ * g i) = π (t i)) ∧ Bijective fun x : Σ i, Fin (f i) => θ ^ x.2.1 • (g x.1 : Y ⧸ G)

variable {G}

def Through (φ : G → X) : Prop := ∀ (w : G) u, π w = π u → ∃ h : u ∈ G, φ ⟨u, h⟩ = φ w

variable {π} {t : ι → Y} {f : ι → ℕ} {w : ι → G}

theorem Alike.symm : Alike G π u v → Alike G π v u := fun ⟨s, e⟩ => ⟨s⁻¹, by simp [← e, mul_assoc]⟩

theorem Alike.pow (h : Alike G π u v) (n : ℕ) : Alike G π (u ^ n) (v ^ n) := h.imp fun s e => by simp [← e]

theorem Through.comp {X' : Type} {φ : G → X} (h : Through π φ) (k : X → X') : Through π (k ∘ φ) := fun w u e => (h w u e).imp fun _ => congrArg k

theorem Through.alike {φ : G → X} (h : Through π φ) (cl : ∀ w s, φ (s * w * s⁻¹) = φ w) (w : G) : Alike G π w u → ∃ h : u ∈ G, φ ⟨u, h⟩ = φ w :=
  fun ⟨s, e⟩ => cl w s ▸ h _ _ e

theorem alike_of_smul (k : ℤ) (e : θ ^ k • (x : Y ⧸ G) = y) (a : π (x⁻¹ * θ * x) = π u) (b : π (y⁻¹ * θ * y) = π v) : Alike G π u v :=
  ⟨⟨y⁻¹ * (θ ^ k * x), QuotientGroup.eq.1 e.symm⟩, by rw [map_mul, map_mul, ← a, ← b, ← map_mul, ← map_mul, Subgroup.coe_inv]; congr 1; group⟩

theorem smul_coset : u • (x : Y ⧸ G) = x ↔ x⁻¹ * u * x ∈ G := by rw [eq_comm, mul_assoc]; exact QuotientGroup.eq

variable [Fintype ι] [G.FiniteIndex]

theorem exists_cycles (onto : Surjective π) (conj : ∀ i, IsConj (π θ) (π (t i))) (pos : ∀ i, 0 < f i) (mem : ∀ i u, π (t i ^ f i) = π u → u ∈ G)
    (sep : ∀ i j, Alike G π (t i) (t j) → i = j) (few : cycles (toPermHom Y (Y ⧸ G) θ) ≤ Nat.card ι) (sum : ∑ i, f i = G.index) : Cycles G π θ t f := by
  have ex i : ∃ g, π (g⁻¹ * θ * g) = π (t i) := (onto.exists.1 (isConj_iff.1 (conj i))).elim fun g e => ⟨g⁻¹, by simpa⟩
  choose g e using ex
  refine ⟨g, e, ?_⟩
  simpa only [← map_pow] using! bijective_cycles (c := fun i => (g i : Y ⧸ G)) pos
    (fun i => by rw [← map_pow]; exact smul_coset.2 (mem i _ (by rw [map_pow, ← e]; simpa using conj_pow (a := (π (g i))⁻¹))))
    (fun i j ⟨k, h⟩ => sep i j (alike_of_smul k (by rwa [← map_zpow] at h) (e i) (e j))) few sum

omit [Fintype ι] [G.FiniteIndex] in
theorem Cycles.exists_alike (h : Cycles G π θ t f) (onto : Surjective π) (c : IsConj (π θ) (π u)) : ∃ i, Alike G π (t i) u := by
  obtain ⟨g, e, b⟩ := h
  obtain ⟨y, c⟩ := onto.exists.1 (isConj_iff.1 c)
  obtain ⟨⟨i, k⟩, h⟩ := b.2 (y⁻¹ : Y)
  exact ⟨i, alike_of_smul (y := y⁻¹) k.1 (by simpa using h) (e i) (by simpa)⟩

theorem Cycles.ind_eq (h : Cycles G π θ t f) (onto : Surjective π) (pos : ∀ i, 0 < f i) (pow : ∀ i, t i ^ f i = w i) {φ : G → ℂ} (th : Through π φ)
    (cl : ∀ w s, φ (s * w * s⁻¹) = φ w) {j : ℕ} (c : IsConj (π θ ^ j) (π u)) : ind φ u = ∑ i, if f i ∣ j then f i * φ (w i ^ (j / f i)) else 0 := by
  wlog eq : π θ ^ j = π u generalizing θ
  · obtain ⟨g, e, b⟩ := h
    obtain ⟨y, c⟩ := onto.exists.1 (isConj_iff.1 c)
    exact this (θ := y * θ * y⁻¹) ⟨(y * g ·), by simp [← e, mul_assoc], by simpa [comp_def, ← mul_assoc] using (MulAction.bijective y).comp b⟩
      (by simpa only [map_mul, map_inv, conj_pow, c] using .refl _) (by simpa)
  obtain ⟨g, e, b⟩ := h
  rw [ind, ← finsum_comp _ b, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun i => ?_
  have alike (k : ℕ) (y : Y) (h : θ ^ k • (g i : Y ⧸ G) = y) : Alike G π (t i ^ j) (y⁻¹ * u * y) :=
    ((alike_of_smul k (by simpa using h) (e i) rfl).pow j).imp fun _ k => k.trans (by simpa [← eq] using conj_pow (a := (π y)⁻¹))
  have fix (n : ℕ) (w : G) (k : Alike G π w (t i ^ n)) : θ ^ n • (g i : Y ⧸ G) = g i :=
    smul_coset.2 (th.alike cl w (k.imp fun _ k => k.trans (by rw [map_pow, ← e]; simpa using conj_pow (a := (π (g i))⁻¹)))).1
  split_ifs with d
  · refine (Fintype.sum_congr _ (fun _ => φ (w i ^ (j / f i))) fun k => ?_).trans (by simp)
    obtain ⟨m, e⟩ := th.alike cl (w i ^ (j / f i)) (by rw [G.coe_pow, ← pow, ← pow_mul, Nat.mul_div_cancel' d]; exact alike k _ (Quotient.out_eq _).symm)
    exact (dite_eq_left m).trans e
  refine Fintype.sum_eq_zero _ fun k => dite_eq_right fun m => d (Nat.dvd_of_mod_eq_zero ?_)
  refine congrArg (·.2.1) (@b.1 ⟨i, j % f i, j.mod_lt (pos i)⟩ ⟨i, 0, pos i⟩ ?_)
  simpa using ((isPeriodicPt_smul_iff.2 (fix j ⟨_, m⟩ (alike k _ (Quotient.out_eq _).symm).symm)).mod
    (isPeriodicPt_smul_iff.2 (fix (f i) (w i) ⟨1, by simp [← pow]⟩))).eq

end Automorphic.Tower
