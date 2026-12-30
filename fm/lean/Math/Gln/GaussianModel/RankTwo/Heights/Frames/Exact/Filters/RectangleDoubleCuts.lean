import Gln.GaussianModel.RankTwo.Foundations.Cuts.Rectangle
import Gln.GaussianModel.RankTwo.Foundations.Cuts.FromRelations
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Minimiser

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Samp Finset
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {X Y Z V V' : Samp K P} {a b x v v' μ ε γ θ C : ℝ} {S T T' U : Set Site} {N J : K.Sub Unit}
  {A B B' : P → K.Sub Unit} {g g' : ℕ → Equiv.Perm Site}

structure IsRect (w : Weight P) (X V V' : Samp K P) (x v v' a b μ C ε γ : ℝ) : Prop where
  pos : 0 < x ∧ 0 < v ∧ 0 < v' ∧ 0 < a ∧ 0 < b ∧ 0 < μ ∧ 0 < C ∧ 0 < ε ∧ 0 < γ
  rank : X.HasRank w x ∧ V.HasRank w v ∧ V'.HasRank w v'
  size : V.size = 1 ∧ V'.size = 1
  fine : 1 ≤ γ * a ∧ 1 ≤ γ * b
  le_one : γ ≤ 1
  large : 1 + γ⁻¹ ≤ C
  small : C ^ 6 * ε ≤ γ
  productVanishingBound : ∀ η ≥ ε, (X * V').SurvivingShareLE w V a (η * (x * v' * v)) (C * η * (x * v'))
  dies' : ∀ η ≥ ε, (X * V).SurvivingShareLE w V' b (η * (x * v * v')) (C * η * (x * v))
  mult : (X * V * V').MultLE w μ (ε * (x * v * v'))
  low : (1 - γ) * (a * v * (b * v' * μ)) * x ≤ X.hull w (a * v * (b * v' * μ))

theorem rk_cut_ge (h : Copies S T g) (n : On S N) : ∀ k : ℕ, rk N - rk (cut g J (range k) N) ≤ k * exc N J
  | 0 => by simp
  | k + 1 => by
    have e : exc (cut g J (range k) N) (perm (g k) J) ≤ exc N J := by
      grw [cut_le]; nth_rw 1 [← On.fixed n (h.fix k)]; simp
    have := rk_sup_add_inf (cut g J (range k) N) (perm (g k) J)
    rw [exc] at e
    rw [cut_succ, Moves.act_eq_perm]; push_cast; linarith [rk_cut_ge h n k]

theorem on_cut_of (h : Copies S T g) (n : On (S ∪ U) N) (j : On (S ∪ T) J) (u : ∀ k, g k '' T ⊆ U) (s) : On (S ∪ U) (cut g J s N) :=
  Class.cut _ n fun k _ => On.mono (On.image j (g k)) <| by
    rw [Set.image_union]; exact Set.union_subset_union (Set.image_subset_iff.2 fun s m => by simpa [h.fix k s m]) (u k)

theorem cutsTo_top [HasLim A] [HasLim B] {t η : ℝ} {k : ℕ} {D} (h : Copies S T g) (n : On S N) (a : ∀ z, On S (A z)) (b : ∀ z, On T (B z))
    (j : On (S ∪ T) J) (l : t ≤ k) (e : w.share (fun z => A z ⊔ B z) J ≤ η) (i : D ≤ cut g J (range k) N) :
    (sampledSystem₂ N A).CutsTo w (sampledSystem₂ ⊤ B) t η (sampledSystem₂ D A) 1 := by
  have := (cutsTo_cut h n a (Class.top _) b j le_top (by simp) (range k) w).isPart_trans (IsSub.isPart ⟨D, _, A, ‹_›, i, rfl, rfl⟩)
  simpa using this.mono (by simpa using l) (le_trans (by gcongr; simp) e)

variable [Complete K] [IsRich K]

theorem exists_relations [HasLim A] {d d₀ δ : ℝ} (h : (sampledSystem₂ N A).DimLE w d δ) (n : On S N) (a : ∀ z, On S (A z)) (l : d ≤ 2 * d₀) (c : 1 + γ⁻¹ ≤ C)
    (p : 0 < γ := by positivity) (q : 0 < δ := by positivity) (r : 0 < d₀ := by positivity) :
    ∃ J ≤ N, On S J ∧ exc N J ≤ d + 2 * γ * d₀ ∧ w.share A J ≤ C * δ := by
  have pos : 0 < 2 * γ * d₀ / δ := by positivity
  have m := w.isMinimiser (2 * γ * d₀ / δ) N A
  have k := h.hull_le _ pos.le
  rw [hull_sampled (w := w) N A, ← m.eq, div_mul_cancel₀ _ q.ne'] at k
  refine ⟨_, m.le, w.on_minimiser _ n a pos.le, by linarith [mul_nonneg pos.le (w.share_nonneg A (w.minimiser (2 * γ * d₀ / δ) N A))], le_of_mul_le_mul_left ?_ pos⟩
  grw [← c, show 2 * γ * d₀ / δ * ((1 + γ⁻¹) * δ) = 2 * d₀ + 2 * γ * d₀ by field_simp; ring]
  linarith [exc_nonneg N (w.minimiser (2 * γ * d₀ / δ) N A)]

namespace IsRect
variable [w.IsMean] (h : IsRect w X V V' x v v' a b μ C ε γ)
include h

omit [Complete K] [IsRich K] [w.IsMean] in
theorem le (i j : ℕ) (l : i ≤ j := by omega) : C ^ i * ε ≤ C ^ j * ε := by
  obtain ⟨-, -, -, -, -, -, -, _, p⟩ := h.pos
  gcongr; linarith [h.large, inv_pos.2 p]

omit [Complete K] [IsRich K] [w.IsMean] in
theorem self_le (j : ℕ) : ε ≤ C ^ j * ε := by simpa using h.le 0 j

theorem hasDoubleCut (p : 0 < θ) (l : θ ≤ 1) : X.HasDoubleCut w V V' ((1 - θ) * a) ((1 - θ) * b) x (9 * γ / θ ^ 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, g⟩ := h.pos
  exact hasDoubleCut_of_rectangle (C := C) (ε := ε) (μ := μ) (by simpa using h.productVanishingBound) (by simpa using h.dies') (by simpa using h.mult) h.rank.1.le h.rank.2.1
    h.rank.2.2 (by simpa using h.low) (by simpa [h.size] using h.fine.1) (by simpa [h.size] using h.fine.2) (by linarith [h.large, inv_pos.2 g])
    ((h.le 4 6).trans h.small) h.le_one l (by simp [h.size]) (by simp [h.size])

theorem generates (p : 0 < θ) (l : θ ≤ 1) (c : X.CutsTo w V ((1 - θ) * a) (C ^ 2 * ε * (x * v)) Y 1)
    (c' : Y.CutsTo w V' ((1 - θ) * b) (C ^ 4 * ε * (x * v')) Z 1) (k : X.size - Z.size ≤ (1 - θ ^ 2 + 14 * γ) * (a * v * (b * v' * μ) * x)) :
    (1 - 19 * γ / θ ^ 2) * x ≤ w Z.rank := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h.pos
  obtain ⟨kx, kv, kv'⟩ := h.rank
  have : 0 < V.size := by simp [h.size]
  have : 0 < V'.size := by simp [h.size]
  have z := c'.isPart.trans c.isPart
  have m := (((h.dies' _ (h.self_le 4)).isPart (c.isPart.mul_right V)).cutsTo ((c'.mul_right kv.le).mono le_rfl (by linarith))).multLE
    ((h.mult.isPart ((z.mul_right V).mul_right V')).mono le_rfl (by linear_combination x * v * v' * h.self_le 4)) kv'.le (by linear_combination b * p.le)
  have m := ((((h.productVanishingBound _ (h.self_le 5)).mono (η' := C ^ 5 * ε * (x * v) * v') (δ' := γ * x * v') le_rfl (by linarith)
    (by linear_combination x * v' * h.small)).of_mul kv').cutsTo (c.mono le_rfl (by linear_combination x * v * h.le 2 5))).isPart c'.isPart
    |>.multLE (m.mono (μ' := (θ + γ) * b * v' * μ) (by rw [h.size.2]; linear_combination v' * μ * h.fine.2)) kv.le (by linear_combination a * p.le)
  rw [show a - (1 - θ) * a = θ * a by ring, h.size.1, inv_one] at m
  have m := (m.mono (μ' := (θ + γ) * a * v * ((θ + γ) * b * v' * μ)) (by gcongr; linarith [h.fine.1]) le_rfl).dimLE.hull_le (a * v * (b * v' * μ))
  have kz : w Z.rank ≤ x := by simpa using (z.rankLE kx.le).mean_le
  have eq : 19 * γ / θ ^ 2 * θ ^ 2 = 19 * γ := by field_simp
  refine le_of_mul_le_mul_left (a := a * v * (b * v' * μ) * θ ^ 2) ?_ (by positivity)
  linear_combination m + z.hull_le_add w (a * v * (b * v' * μ)) + k + h.low +
    a * v * (b * v' * μ) * ((2 * θ * γ + γ ^ 2) * kz + x * (2 * γ * l + γ * h.le_one - eq))

omit h in
theorem exists_cut [HasLim A] [HasLim B] [HasLim B'] (h : IsRect w (sampledSystem₂ N A) (sampledSystem₂ ⊤ B) (sampledSystem₂ ⊤ B') x v v' a b μ C ε γ) (p : 0 < θ) (l : θ ≤ 1)
    (n : On S N) (k : ∀ z, On S (A z)) (o : ∀ z, On T (B z)) (o' : ∀ z, On T' (B' z)) (s : Copies S T g) (s' : Copies (S ∪ U) T' g') (u : ∀ k, g k '' T ⊆ U) :
    ∃ J ≤ N, ∃ J' ≤ N, On (S ∪ T) J ∧ On (S ∪ U ∪ T') J' ∧ w.share (fun z => A z ⊔ B z) J ≤ C ^ 2 * ε * (x * v) ∧
      w.share (fun z => A z ⊔ B' z) J' ≤ C ^ 4 * ε * (x * v') ∧
      rk N - rk (cut g' J' (range ⌈(1 - θ) * b⌉₊) (cut g J (range ⌈(1 - θ) * a⌉₊) N)) ≤ (1 - θ ^ 2 + 14 * γ) * (a * v * (b * v' * μ) * x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h.pos
  obtain ⟨kx, kv, kv'⟩ := h.rank
  have := sub_nonneg.2 l
  have : 0 < (sampledSystem₂ ⊤ B).size := by simp
  have : 0 < (sampledSystem₂ ⊤ B').size := by simp
  have m := (((h.dies' ε le_rfl).multLE h.mult kv'.le).mono (μ' := (1 + γ) * (b * v' * μ))
    (by rw [h.size.2]; linear_combination v' * μ * h.fine.2) le_rfl).dimLE
  rw [(kx.mul kv).mean_eq, Weight.IsMean.mass_eq, one_mul, sampled_mul_of_disjoint s.disjoint n k (Class.top _) o, inf_top_eq] at m
  obtain ⟨J, i, j, e, r⟩ := exists_relations (d₀ := b * v' * μ * (x * v)) m (On.inl n) (fun z => Class.sup _ (On.inl (k z)) (On.inr (o z)))
    (by linear_combination b * v' * μ * (x * v) * h.le_one) h.large
  replace r : _ ≤ C ^ 2 * ε * (x * v) := r.trans_eq (by ring)
  have c := cutsTo_top s n k o j (Nat.le_ceil ((1 - θ) * a)) r le_rfl
  have y := on_cut_of s (On.inl n) j u (range ⌈(1 - θ) * a⌉₊)
  have my := h.mult.isPart ((c.isPart.mul_right _).mul_right _)
  rw [mul_right_comm] at my
  have m := ((h.productVanishingBound _ (h.self_le 2)).cutsTo ((c.mul_right kv'.le).mono le_rfl (by linarith))).multLE
    (my.mono le_rfl (by linear_combination x * v * v' * h.self_le 2)) kv.le (by linear_combination a * p.le)
  have m := (m.mono (μ' := (θ + γ) * (a * v * μ)) (by rw [h.size.1]; linear_combination v * μ * h.fine.1) le_rfl).dimLE.mono
    (d' := (θ + γ) * (a * v * μ) * (x * v')) (by grw [((c.isPart.rankLE kx.le).mul kv'.le).mean_le]; simp) le_rfl
  rw [sampled_mul_of_disjoint s'.disjoint y (fun z => On.inl (k z)) (Class.top _) o', inf_top_eq] at m
  obtain ⟨J', i', j', e', r'⟩ := exists_relations (d₀ := a * v * μ * (x * v')) m (On.inl y) (fun z => Class.sup _ (On.inl (On.inl (k z))) (On.inr (o' z)))
    (by linear_combination a * v * μ * (x * v') * (h.le_one + l)) h.large
  refine ⟨J, i, J', i'.trans cut_le, j, j', r, r'.trans_eq (by ring), ?_⟩
  have ceil {a : ℝ} (p : 0 < a) (f : 1 ≤ γ * a) : ⌈(1 - θ) * a⌉₊ ≤ (1 - θ + γ) * a := by linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 - θ) * a by positivity)]
  have k₁ := rk_cut_ge (J := J) s n ⌈(1 - θ) * a⌉₊
  have k₂ := rk_cut_ge (J := J') s' y ⌈(1 - θ) * b⌉₊
  replace k₁ := k₁.trans (mul_le_mul (ceil ‹_› h.fine.1) e (exc_nonneg ..) (by positivity))
  replace k₂ := k₂.trans (mul_le_mul (ceil ‹_› h.fine.2) e' (exc_nonneg ..) (by positivity))
  linear_combination k₁ + k₂ + a * v * (b * v' * μ) * x * (6 * γ * h.le_one + 5 * γ * p.le + ‹0 < γ›.le)

end IsRect
end RankTwoForms.Heights.ExactFrameFilter
