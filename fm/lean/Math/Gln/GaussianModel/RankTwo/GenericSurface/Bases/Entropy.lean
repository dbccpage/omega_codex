import Gln.GaussianModel.MaassForms.Descent.Counting.Multiplicities
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Layers

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Yomdin Real
open Descent.Counting (Profile area profile_min area_min area_congr)

variable {h f g φ : ℝ → ℝ} {τ μ ν Λ Λ' c : ℝ}

theorem area_sum {α : Type*} (s : Finset α) (w : α → ℝ) {f : α → ℝ → ℝ} (p : ∀ a, Profile (f a)) :
    area (fun u => ∑ a ∈ s, w a * f a u) = ∑ a ∈ s, w a * area (f a) := by
  simpa [area] using intervalIntegral.integral_finsetSum fun a (_ : a ∈ s) => ((p a).integrable le_rfl zero_le_one).const_mul (w a)

theorem area_le (l : List (ℝ × (ℝ → ℝ))) (H : ∀ u, 1 ≤ u → 0 ≤ (l.map fun p => p.1 * p.2 u).sum) (p : ∀ p ∈ l, Profile p.2) :
    0 ≤ (l.map fun p => p.1 * area p.2).sum := by
  simp only [← Fin.sum_univ_fun_getElem] at H ⊢
  rw [← area_sum _ _ fun _ => p _ (List.getElem_mem _), area, intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x m => H _ ((one_le_inv₀ m.1).2 m.2)

def cutoff (τ : ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ := if τ ≤ u then h u else 0

structure IsMonotoneSubidentityPrice (φ : ℝ → ℝ) : Prop where
  mono {u v} : 0 ≤ u → u ≤ v → φ u ≤ φ v
  nonneg {u} : 0 ≤ u → 0 ≤ φ u
  le_self {u} : 0 ≤ u → φ u ≤ u

theorem IsMonotoneSubidentityPrice.id : IsMonotoneSubidentityPrice fun u => u := ⟨fun _ l => l, fun l => l, fun _ => le_rfl⟩
theorem IsMonotoneSubidentityPrice.min (l : 0 ≤ μ) : IsMonotoneSubidentityPrice (min μ) := have p := profile_min l; ⟨p.1, p.2, p.3⟩
theorem IsMonotoneSubidentityPrice.cutoff (p : IsMonotoneSubidentityPrice φ) (τ) : IsMonotoneSubidentityPrice (cutoff τ φ) := by constructor <;> grind [Bases.cutoff, IsMonotoneSubidentityPrice]

theorem IsMonotoneSubidentityPrice.profile (q : IsMonotoneSubidentityPrice φ) (p : Profile h) : Profile fun u => h (φ u) :=
  ⟨fun a b => p.1 (q.2 a) (q.1 a b), fun a => p.2 (q.2 a), fun a => (p.3 (q.2 a)).trans (q.3 a), p.4.imp fun _ b _ a => b _ (q.2 a)⟩

def jump (τ u : ℝ) : ℝ := if τ ≤ u then τ else 0

theorem profile_jump (l : 0 ≤ τ) : Profile (jump τ) := by refine ⟨?_, ?_, ?_, τ, ?_⟩ <;> grind [jump]

theorem area_jump (l : 1 ≤ τ) : area (jump τ) = 1 := by
  have p : 0 < τ := by linarith
  rw [area, intervalIntegral.integral_congr_ae (g := {x | x ≤ τ⁻¹}.indicator fun _ => τ) (.of_forall fun x m => ?_),
    intervalIntegral.integral_indicator ⟨by positivity, inv_le_one_of_one_le₀ l⟩]
  · simp [p.ne']
  rw [Set.uIoc_of_le zero_le_one] at m
  simp [jump, Set.indicator, le_inv_comm₀ p m.1]

theorem area_gap (p : Profile f) (q : Profile g) (le : ∀ u, 1 ≤ u → g u ≤ f u) (l : 1 ≤ Λ) (l' : Λ ≤ Λ') :
    (f Λ - g Λ') * (Λ⁻¹ - Λ'⁻¹) ≤ area f - area g := by
  have a : 0 < Λ := by linarith
  have b : 0 < Λ' := by linarith
  have := area_le [(1, f), (-1, g), (-(f Λ - g Λ') / Λ, jump Λ), ((f Λ - g Λ') / Λ', jump Λ')] (fun u o => by
    have := le u o; have := @p.mono Λ u; have := @q.mono u Λ'
    simp [jump, a.ne', b.ne']; grind) (by simp [p, q, profile_jump, a.le, b.le])
  simp [area_jump l, area_jump (l.trans l')] at this
  linear_combination this

variable {Ω : Lin} [Tensor Ω] {k F F' : SubField Ω} {X Y : Sys Ω}

def mean (k : SubField Ω) (X : Sys Ω) (φ : ℝ → ℝ) : ℝ := area fun u => X.hull k (φ u)

def ent (k : SubField Ω) (X : Sys Ω) : ℝ := mean k X (fun u => u) - 1

def cap (k : SubField Ω) (X : Sys Ω) (ν : ℝ) : ℝ := mean k X (min ν) - 1

def spread (k : SubField Ω) (X : Sys Ω) (ν : ℝ) : ℝ := ent k X + log ν - 2 * cap k X ν

def Near (k : SubField Ω) (X : Sys Ω) (κ ε : ℝ) : Prop := ∀ Λ ≥ 0, |X.hull k Λ - min κ Λ| ≤ ε * Λ

theorem profile (x : k X.source) : Profile (X.hull k) := ⟨Sys.hull_mono, Sys.hull_nonneg, Sys.hull_le x, _, fun _ => Sys.hull_le_size⟩

theorem isSuperadditive_mean (p : IsMonotoneSubidentityPrice φ) (y : k Y.source) : IsSuperadditive k F fun X => (X * Y).rank * mean k (X * Y) φ := by
  have q {X : Sys Ω} (x : k X.source) := p.profile (profile (Sys.source_mem_mul x y))
  refine ⟨fun {X} x => mul_nonneg (Sys.rank_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun u m => (q x.1).2 (inv_nonneg.2 m.1)),
    fun {C N A} c n a l => ?_⟩
  let t (c : ℝ) (X : Sys Ω) := (c * (X * Y).rank, fun u => (X * Y).hull k (φ u))
  have := area_le [t 1 (sys N A), t (-1) (sys C A), t (-1) (sys N (A ⊔ C))] (fun u o => by
    have z := p.2 (zero_le_one.trans o)
    simp [t, -Sys.rank_mul, Sys.rank_mul_hull, Sys.source_mem_mul, c, n, y, z]
    linarith [Sys.mul_add_quot c z l A Y]) (by simp [t, q, c, n])
  simp only [t, mean, List.map, List.sum_cons, List.sum_nil] at this ⊢
  linarith

theorem mul_min_le (p : 0 < ν) (l : 0 ≤ Λ) : X.hull k ν / ν * min ν Λ ≤ X.hull k Λ := by
  obtain a | a := le_total ν Λ
  · simpa [a, p.ne'] using Sys.hull_mono p.le a
  · simpa [a, p.ne', div_mul_comm] using Sys.mul_hull_le (X := X) (k := k) p.le (div_nonneg l p.le) (div_le_one_of_le₀ a p.le)

theorem le_mean (x : k X.source) (p : IsMonotoneSubidentityPrice φ) (t : 1 ≤ τ) (m : 0 < μ) (c0 : 0 ≤ c) (H : ∀ u ≥ 0, c * min μ u ≤ X.hull k (φ u)) :
    c * (1 + log μ - log τ) ≤ mean k X (cutoff τ φ) := by
  have t0 : 0 < τ := by linarith
  have q := (p.cutoff τ).profile (profile x)
  obtain l | l := le_total τ μ
  · have := area_le [(1, fun u => X.hull k (cutoff τ φ u)), (-c, min μ), (c, min τ), (-c, jump τ)] (fun u o => by
      have := H u (by linarith)
      obtain a | a := le_or_gt τ u
      · simpa [cutoff, jump, a]
      · simp [cutoff, jump, a.not_ge, a.le, a.le.trans l]) (by simp [q, profile_min, profile_jump, m.le, t0.le])
    simp [area_jump t, area_min t, area_min (t.trans l)] at this
    unfold mean; linarith
  · have := area_le [(1, fun u => X.hull k (cutoff τ φ u)), (-(c * μ / τ), jump τ)] (fun u o => by
      obtain a | a := le_or_gt τ u
      · simpa [cutoff, jump, a, l.trans a, t0.ne'] using H u (by linarith)
      · simp [cutoff, jump, a.not_ge]) (by simp [q, profile_jump, t0.le])
    simp [area_jump t] at this
    unfold mean; linear_combination this + c * (log_le_sub_one_of_pos (div_pos m t0) - log_div m.ne' t0.ne')

theorem cap_le_log (x : k X.source) (l : 1 ≤ ν) : cap k X ν + (1 - X.hull k ν / ν) ≤ log ν := by
  have p : 0 < ν := by linarith
  have := area_le [(1, min ν), (-1, fun u => X.hull k (min ν u)), (X.hull k ν / ν - 1, jump ν)] (fun u o => by
    obtain a | a := le_or_gt ν u
    · simp [jump, a, sub_mul, p.ne']; linarith
    · simpa [jump, a.not_ge, a.le] using Sys.hull_le x (by linarith)) (by simp [(IsMonotoneSubidentityPrice.min p.le).profile (profile x), profile_min, profile_jump, p.le])
  simp [area_jump l, area_min l] at this
  unfold cap mean; linarith

theorem cap_le (x : k X.source) (l : 1 ≤ ν) : cap k X ν ≤ log ν := by
  have p : 0 ≤ ν := by linarith
  linarith [cap_le_log x l, div_le_one_of_le₀ (Sys.hull_le x p) p]

theorem cap_add_le (x : k X.source) (l : 1 ≤ ν) (le : ν ≤ Λ) : cap k X ν + (X.hull k Λ - X.hull k ν) / Λ ≤ ent k X := by
  have p : 0 < ν := by linarith
  have q : 0 < Λ := by linarith
  have := area_le [(1, X.hull k), (-1, fun u => X.hull k (min ν u)), (-((X.hull k Λ - X.hull k ν) / Λ), jump Λ)] (fun u o => by
    obtain a | a := le_or_gt Λ u
    · simp [jump, a, le.trans a, q.ne']; linarith [Sys.hull_mono (X := X) (k := k) q.le a]
    · simpa [jump, a.not_ge] using Sys.hull_mono (by positivity) (by simp)) (by simp [(IsMonotoneSubidentityPrice.min p.le).profile (profile x), profile x, profile_jump, q.le])
  simp [area_jump (l.trans le)] at this
  unfold cap ent mean; linarith

theorem cap_mono (x : k X.source) (z : 0 ≤ ν) (l : ν ≤ μ) : cap k X ν ≤ cap k X μ := by
  simpa [cap, mean] using area_le [(1, fun u => X.hull k (min μ u)), (-1, fun u => X.hull k (min ν u))]
    (fun u o => by simpa using Sys.hull_mono (by positivity) (by gcongr)) (by simp [(IsMonotoneSubidentityPrice.min z).profile, (IsMonotoneSubidentityPrice.min (z.trans l)).profile, profile x])

theorem cap_le_ent (x : k X.source) (l : 1 ≤ ν) : cap k X ν ≤ ent k X := by simpa using cap_add_le x l le_rfl

theorem cap_eq (x : k X.source) (l : 1 ≤ ν) (e : X.hull k ν = ν) : cap k X ν = log ν := by
  have p : 0 < ν := by linarith
  rw [cap, mean, area_congr (g := min ν) fun u z => ?_, area_min l, add_sub_cancel_left]
  exact (Sys.hull_le x (by positivity)).antisymm (by simpa [e, p.ne'] using mul_min_le (X := X) (k := k) p (le_min p.le z))

theorem ent_nonneg (x : X.Over k F) : 0 ≤ ent k X := by
  simpa [cap_eq x.1 le_rfl (x.hull_of_le_one zero_le_one le_rfl)] using cap_le_ent x.1 le_rfl

theorem near_of_spread (x : k X.source) (l : 1 ≤ ν) (s : spread k X ν ≤ c) : Near k X ν c := fun Λ z => by
  have p : 0 < ν := by linarith
  have a := cap_le_log x l; have b := cap_le_ent x l; have d := cap_le x l
  have c0 : 0 ≤ c := by unfold spread at s; linarith
  have e : 1 - c ≤ X.hull k ν / ν := by unfold spread at s; linarith
  have m : 0 ≤ min ν Λ := by positivity
  refine abs_le.2 ⟨by linear_combination mul_min_le (X := X) (k := k) p z + min ν Λ * e + c * min_le_right ν Λ, ?_⟩
  obtain le | le := le_total ν Λ
  · have : (X.hull k Λ - X.hull k ν) / Λ ≤ c := by unfold spread at s; linarith [cap_add_le x l le]
    rw [min_eq_left le]; linarith [(div_le_iff₀ (by linarith)).1 this, Sys.hull_le x p.le]
  · rw [min_eq_right le]; linarith [Sys.hull_le x z, mul_nonneg c0 z]

theorem ent_le (x : k X.source) (l : 1 ≤ ν) (t : 1 ≤ τ) (c0 : 0 ≤ c) (s : X.size / X.rank ≤ c * τ) (H : ∀ Λ ≥ 0, X.hull k Λ ≤ c * Λ + ν) :
    ent k X ≤ log ν + c * (1 + log τ) := by
  have := area_le [(-1, X.hull k), (1, min ν), (c, min τ)] (fun u o => by
    have z := zero_le_one.trans o
    have := H u z; have := Sys.hull_le x z; have := Sys.hull_le_size (X := X) (k := k) z; have : 0 ≤ c * min τ u := by positivity
    simp; obtain a | a := min_choice ν u <;> obtain b | b := min_choice τ u <;> rw [b] at this ⊢ <;> linarith) (by simp [profile x, profile_min, zero_le_one.trans l, zero_le_one.trans t])
  simp [area_min l, area_min t] at this
  unfold ent mean; linarith

variable [Complete Ω] (r : k.Rich) (x : k X.source) (y : Y.Over k F)
include r x y

theorem mean_le_mul (p : IsMonotoneSubidentityPrice φ) : mean k X φ ≤ mean k (X * Y) φ := by
  simpa [mean] using area_le [(1, fun u => (X * Y).hull k (φ u)), (-1, fun u => X.hull k (φ u))]
    (fun u o => by simpa using Sys.hull_le_mul r x y (p.2 (by linarith))) (by simp [p.profile, profile x, profile (Sys.source_mem_mul x y.1)])

theorem ent_le_mul : ent k X ≤ ent k (X * Y) := sub_le_sub_right (mean_le_mul r x y .id) _

theorem cap_le_mul (l : 0 ≤ ν) : cap k X ν ≤ cap k (X * Y) ν := sub_le_sub_right (mean_le_mul r x y (.min l)) _

end RankTwoForms.Bases
