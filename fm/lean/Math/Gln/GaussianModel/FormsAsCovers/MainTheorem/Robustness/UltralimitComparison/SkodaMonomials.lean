import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.UniversalSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations.Laurent Grand Grand.Limit Model.Over
open scoped Pointwise
variable {P E : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} [AddCommGroup E]

theorem convex_nsmul {A : P → ℝ} (h : IsConvex A) (n : ℕ) : IsConvex (n • A) := nsmul_mem (S := (convex P).Convex) h n

theorem sections_sup_le {A B D : P → ℝ} (a : IsConvex A) (b : IsConvex B) (c : IsConvex D) :
    Y.secs (A ⊔ B + (d • (A ⊔ B) + D)) ≤ Y.secs (A + (d • (A ⊔ B) + D)) ⊔ Y.secs (B + (d • (A ⊔ B) + D)) := by
  obtain ⟨R, r, rfl⟩ : ∃ R, IsConvex R ∧ (d + 1) • R = D := ⟨_, Divisors.smul_mem (c := (d + 1 : ℝ)⁻¹) (by positivity) c, by match_scalars; field_simp⟩
  rintro _ ⟨s, m, rfl⟩
  have := Y.all.skoda (s := s) (Divisors.add_mem a r) (Divisors.add_mem b r)
  rw [← sup_add] at this
  obtain ⟨u, x, v, y, w, -, e⟩ := this (by convert (show s ∈ Y.all.sec _ from m) using 2; module)
  exact Submodule.mem_sup.2 ⟨_, ⟨u, show u ∈ Y.all.sec _ by convert x using 2; module, rfl⟩, _, ⟨v, show v ∈ Y.all.sec _ by convert y using 2; module, rfl⟩,
    by simp [← e, show Y.all.X = 0 from rfl]⟩

def span₀ (v : E → P → ℝ) (s : Finset E) : P → ℝ := s.fold (· ⊔ ·) 0 v

theorem exists_split (v : E → P → ℝ) (c : ∀ ψ, IsConvex (v ψ)) (s : Finset E) : (IsConvex (span₀ v s) ∧ 0 ≤ span₀ v s) ∧ ∃ C, IsConvex C ∧ 0 ≤ C ∧ (∃ k : ℕ, C ≤ k • span₀ v s) ∧
    ∀ t ≥ (0 : ℝ), ∀ D, IsConvex D → Y.secs (t • span₀ v s + (t • C + D)) ≤ Y.secs (t • C + D) ⊔ ⨆ ψ ∈ s, Y.secs (t • v ψ + (t • C + D)) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨Divisors.unit_mem (zero_mem _), le_rfl⟩, 0, Divisors.unit_mem (zero_mem _), le_rfl, ⟨0, by simp⟩, by simp [span₀]⟩
  | cons ψ s new h =>
    obtain ⟨⟨cs, ps⟩, C, cC, pC, ⟨k, le⟩, h⟩ := h
    have top := convex_nsmul (Divisors.sup_mem (c ψ) cs) d
    rw [show span₀ v (s.cons ψ new) = v ψ ⊔ span₀ v s from Finset.fold_cons _]
    refine ⟨⟨Divisors.sup_mem (c ψ) cs, le_sup_of_le_right ps⟩, _, Divisors.add_mem top cC, add_nonneg (nsmul_nonneg (le_sup_of_le_right ps) d) pC,
      ⟨d + k, (add_le_add le_rfl (le.trans (nsmul_le_nsmul_right le_sup_right k))).trans (add_smul ..).ge⟩, fun t p D cD => ?_⟩
    have := sections_sup_le (Y := Y) (Divisors.smul_mem p (c ψ)) (Divisors.smul_mem p cs) (Divisors.add_mem (Divisors.smul_mem p cC) cD)
    rw [show t • v ψ ⊔ t • span₀ v s = t • (v ψ ⊔ span₀ v s) from funext fun _ => (mul_max_of_nonneg _ _ p).symm, smul_comm d] at this
    replace h := h t p _ (Divisors.add_mem (Divisors.smul_mem p top) cD)
    rw [add_left_comm (t • C)] at h
    simp only [smul_add, add_assoc, Finset.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    exact this.trans ((sup_le_sup_left h _).trans (sup_left_comm ..).le)

theorem exists_monomials (v : E → P → ℝ) (c : ∀ ψ, IsConvex (v ψ)) (s : Finset E) : ∃ k : ℕ, ∀ t ≥ (0 : ℝ), ∀ A : Set Y.Fn, (∃ a ∈ A, ∃ b ∈ Y.secs 0, a * b = 1) →
    (∀ ψ ∈ s, ∃ a ∈ A, ∃ b ∈ Y.secs (-(t • v ψ)), a * b = 1) → ∀ (n : ℕ) (D), IsConvex D →
      Y.secs ((n * t) • span₀ v s + D) ≤ ⨆ a ∈ A ^ n, (Y.secs ((k * t) • span₀ v s + D)).map (Variety.lmul Y.C a) := by
  obtain ⟨⟨cs, -⟩, C, cC, pC, ⟨k, le⟩, h⟩ := exists_split (Y := Y) v c s
  refine ⟨k, fun t p A one inv n D cD => le_trans (IsCleared.sections_le_of_le (add_le_add le_rfl (le_add_of_nonneg_left (smul_nonneg p pC)))) ?_⟩
  induction n with
  | zero => exact fun a m => Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by simp) ⟨a, IsCleared.sections_le_of_le (by grw [le]; exact le_of_eq (by module)) m, one_mul a⟩)
  | succ n ih =>
    replace h := h t p _ (Divisors.add_mem (Divisors.smul_mem (c := n * t) (by positivity) cs) cD)
    rw [add_left_comm (t • C)] at h
    have key {a} (m : a ∈ A) := ih.trans (iSup₂_le fun b i => show _ ≤ (⨆ a ∈ A ^ (n + 1), (Y.secs ((k * t) • span₀ v s + D)).map (Variety.lmul Y.C a)).comap (Variety.lmul Y.C a) by
      rintro _ ⟨z, j, rfl⟩; exact Submodule.mem_iSup_of_mem (a * b) (Submodule.mem_iSup_of_mem (pow_succ' A n ▸ Set.mul_mem_mul m i) ⟨z, j, mul_assoc ..⟩))
    refine (IsCleared.sections_le_of_le (le_of_eq (by push_cast; module))).trans (h.trans (sup_le (fun z m => ?_) (iSup₂_le fun ψ i z m => ?_)))
    · obtain ⟨a, x, b, y, e⟩ := one
      exact Set.mem_of_eq_of_mem (show z = a * (b * z) by rw [← mul_assoc, e, one_mul]) (key x (IsCleared.sections_le_of_le (zero_add _).le (mul_mem_sections_add y m)))
    obtain ⟨a, x, b, y, e⟩ := inv ψ i
    exact Set.mem_of_eq_of_mem (show z = a * (b * z) by rw [← mul_assoc, e, one_mul]) (key x (IsCleared.sections_le_of_le (neg_add_cancel_left ..).le (mul_mem_sections_add y m)))

theorem eventually_sections_eq_bot₂ {Z D : P → ℝ} (z : IsConvex Z) (c : IsConvex D) (big : Filter.Tendsto (fun n : ℕ => X.vol (X.first + (n : ℝ) • Z)) .atTop .atTop) :
    ∀ᶠ n : ℕ in .atTop, Y.secs (D - (n : ℝ) • Z) = ⊥ := (big.eventually_gt_atTop (X.vol (X.first + D))).mono fun n lt => eq_bot_iff.2 <| by
  rintro _ ⟨s, rfl | ⟨V, _, near, l, -⟩, rfl⟩; · simp
  refine (lt.not_ge (Model.Effective.vol_le ((Model.Effective.of_convex near.1).mono (l.trans (by simp))) ?_ ?_)).elim
  exacts [Divisors.add_mem X.isConvex_first (Divisors.smul_mem n.cast_nonneg z), Divisors.add_mem X.isConvex_first c]

theorem exists_rows (v : E → P → ℝ) (c : ∀ ψ, IsConvex (v ψ)) (s : Finset E) {A : Set Y.Fn} (one : 1 ∈ A) (inv : ∀ ψ ∈ s, ∃ a ∈ A, ∃ b ∈ Y.secs (-v ψ), a * b = 1)
    (big : Filter.Tendsto (fun n : ℕ => X.vol (X.first + (n : ℝ) • span₀ v s)) .atTop .atTop) : ∃ k : ℕ, ∀ D, IsConvex D → ∀ a b : ℕ, ∀ᶠ n : ℕ in .atTop,
      Y.secs (D + ((a - b) * n : ℝ) • span₀ v s) ≤ ⨆ x ∈ {x ∈ A ^ ((a - b) * n) | b ≤ a}, (Y.secs ((k : ℝ) • span₀ v s + D)).map (Variety.lmul Y.C x) := by
  obtain ⟨⟨convex, pos⟩, -⟩ := exists_split (Y := Y) v c s
  refine (exists_monomials (Y := Y) v c s).imp fun k h D cD a b => (eventually_sections_eq_bot₂ (Y := Y) convex cD big).mono fun n zero => ?_
  obtain l | l := le_or_gt b a
  · simpa [l, add_comm D] using h 1 zero_le_one A ⟨1, one, 1, by simpa using emb_const_mem_sections (Y := Y) 1, mul_one _⟩ (by simpa) ((a - b) * n) D cD
  have : (a + 1 : ℝ) ≤ b := mod_cast l
  refine ((IsCleared.sections_le_of_le ?_).trans zero.le).trans bot_le
  rw [sub_eq_add_neg D, ← neg_smul]; gcongr; nlinarith [n.cast_nonneg (α := ℝ)]

end FormsAsCovers.Summit.Robustness.Bridge
