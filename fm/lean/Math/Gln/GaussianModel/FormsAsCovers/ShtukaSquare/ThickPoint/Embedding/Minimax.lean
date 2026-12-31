import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.GeometricallyIrreducible

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open GaussianFoundations Filter Topology

variable {X : Type*} {Ω : Lin} [Ranked Ω] {f g : X → ℝ} {Λ η : ℝ}

def Bdd (f : X → ℝ) : Prop := ∃ c, ∀ z, |f z| ≤ c

theorem Bdd.const (c : ℝ) : Bdd fun _ : X => c := ⟨_, fun _ => le_rfl⟩
theorem Bdd.add : Bdd f → Bdd g → Bdd fun z => f z + g z | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, fun z => (abs_add_le ..).trans (add_le_add (a z) (b z))⟩
theorem Bdd.mul (c : ℝ) : Bdd f → Bdd fun z => c * f z | ⟨_, a⟩ => ⟨_, fun z => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (a z) (abs_nonneg c))⟩
theorem Bdd.of_mem {c} (h : ∀ z, f z ∈ Set.Icc 0 c) : Bdd f := ⟨c, fun z => (abs_of_nonneg (h z).1).trans_le (h z).2⟩

structure IsMean (m : (X → ℝ) → ℝ) : Prop where
  const (c : ℝ) : m (fun _ => c) = c
  add {f g : X → ℝ} : Bdd f → Bdd g → m (fun z => f z + g z) = m f + m g
  mul (c : ℝ) {f : X → ℝ} : Bdd f → m (fun z => c * f z) = c * m f
  mono {f g : X → ℝ} : Bdd f → Bdd g → (∀ z, f z ≤ g z) → m f ≤ m g

theorem IsMean.exists_lt {m} (h : IsMean m) (b : Bdd f) (l : m f < η) : ∃ z, f z < η := by
  by_contra! k; exact l.not_ge ((h.const η).ge.trans (h.mono (.const η) b k))

theorem exists_affine {h : ℝ → ℝ} {s : ℝ} (p : 0 < s) (up : h (Λ + s) ≤ h Λ + s) (mono : ∀ t ≥ Λ, h t ≤ h (t + s)) (k : ℕ) :
    ∃ t ∈ Set.Icc Λ (Λ + k * s), 2 * h (t + s) - h t - h (t + s + s) ≤ s / (k + 1) := by
  obtain ⟨j, m, l⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_add_one (n := k)) (g := fun _ => s / (k + 1)) <|
    (Finset.sum_range_sub' (fun j : ℕ => h (Λ + j * s + s) - h (Λ + j * s)) _).trans_le <| by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (by positivity), Nat.cast_zero, zero_mul, add_zero]
      linarith [mono (Λ + (k + 1) * s) (le_add_of_nonneg_right (by positivity))]
  refine ⟨Λ + j * s, ⟨le_add_of_nonneg_right (by positivity), by gcongr; exact Finset.mem_range_succ_iff.1 m⟩, ?_⟩
  rw [Nat.cast_succ, add_one_mul, ← add_assoc] at l; linarith

structure IsShare (e : ℕ → X → Ω.Sub Unit → ℝ) : Prop where
  mem : ∀ θ z C, e θ z C ∈ Set.Icc 0 1
  mono : ∀ z C, Monotone (e · z C)
  sub : ∀ θ z C D, e θ z (C ⊔ D) + e θ z (C ⊓ D) ≤ e θ z C + e θ z D
  lip : ∀ θ z C D, e θ z C ≤ e θ z D + exc C D

theorem excess_mem_Icc (C D : Ω.Sub Unit) : exc C D ∈ Set.Icc 0 1 := ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (by simpa using rk_le_card C)⟩

variable {m : (X → ℝ) → ℝ} (μ : IsMean m) {e : ℕ → X → Ω.Sub Unit → ℝ} (h : IsShare e) {b : ℝ}
include μ h

set_option maxHeartbeats 400000 in
theorem minimax (z : 0 ≤ Λ) (p : 0 < η) (big : ∀ C : X → Ω.Sub Unit, (Set.range C).Finite → ∃ θ, b ≤ m (fun z => exc ⊤ (C z)) + Λ * m fun z => e θ z (C z)) :
    ∃ θ, ∀ C : X → Ω.Sub Unit, (Set.range C).Finite → b - η ≤ m (fun z => exc ⊤ (C z)) + Λ * m fun z => e θ z (C z) := by
  let S := {C : X → Ω.Sub Unit // (Set.range C).Finite}
  have const (C) : (Set.range fun _ : X => (C : Ω.Sub Unit)).Finite := Set.finite_range_const
  have : Nonempty S := ⟨_, const ⊤⟩
  have be (θ) (C : X → _) : Bdd fun z => e θ z (C z) := .of_mem fun _ => h.mem ..
  have bc (C : X → Ω.Sub Unit) : Bdd fun z => exc ⊤ (C z) := .of_mem fun _ => excess_mem_Icc ..
  have unit {f} (k : ∀ z, f z ∈ Set.Icc 0 1) : m f ∈ Set.Icc 0 1 :=
    ⟨(μ.const 0).ge.trans (μ.mono (.const _) (.of_mem k) (k · |>.1)), (μ.mono (.of_mem k) (.const _) (k · |>.2)).trans (μ.const 1).le⟩
  obtain ⟨c, r, ec, er⟩ : ∃ (c : S → ℝ) (r : ℕ → S → ℝ), (∀ C, c C = m fun z => exc ⊤ (C.1 z)) ∧ ∀ θ C, r θ C = m fun z => e θ z (C.1 z) := ⟨_, _, fun _ => rfl, fun _ _ => rfl⟩
  have mc (C) : c C ∈ Set.Icc 0 1 := ec C ▸ unit fun _ => excess_mem_Icc ..
  have mr (θ C) : r θ C ∈ Set.Icc 0 1 := er θ C ▸ unit fun _ => h.mem ..
  have mono {θ θ'} (l : θ ≤ θ') (C) : r θ C ≤ r θ' C := by rw [er, er]; exact μ.mono (be ..) (be ..) fun _ => h.mono _ _ l
  have pair (C D : S) : ∃ U V : S, c U + c V = c C + c D ∧ ∀ θ, r θ U + r θ V ≤ r θ C + r θ D ∧ r θ C + c U ≤ r θ D + c D ∧ c C ≤ c V ∧ c D ≤ c V := by
    refine ⟨⟨C.1 ⊔ D.1, (C.2.image2 (· ⊔ ·) D.2).subset (Set.range_subset_iff.2 fun z => ⟨_, ⟨z, rfl⟩, _, ⟨z, rfl⟩, rfl⟩)⟩,
      ⟨C.1 ⊓ D.1, (C.2.image2 (· ⊓ ·) D.2).subset (Set.range_subset_iff.2 fun z => ⟨_, ⟨z, rfl⟩, _, ⟨z, rfl⟩, rfl⟩)⟩, ?_⟩
    simp only [ec, er, ← μ.add (bc _) (bc _), ← μ.add (be _ _) (be _ _), ← μ.add (be _ _) (bc _)]
    refine ⟨congrArg m (funext fun z => ?_), fun θ => ⟨μ.mono ((be ..).add (be ..)) ((be ..).add (be ..)) fun _ => h.sub .., μ.mono ((be ..).add (bc _)) ((be ..).add (bc _)) fun z => ?_,
      μ.mono (bc _) (bc _) fun _ => excess_mono₃ le_rfl inf_le_left, μ.mono (bc _) (bc _) fun _ => excess_mono₃ le_rfl inf_le_right⟩⟩
    · simp only [exc, top_sup_eq, Pi.sup_apply, Pi.inf_apply]; linarith [rk_sup_add_inf (C.1 z) (D.1 z)]
    · have := h.lip θ z (C.1 z) (D.1 z)
      simp only [exc, top_sup_eq, Pi.sup_apply] at this ⊢; linarith
  obtain ⟨H, lo, hi⟩ : ∃ H : ℝ → ℝ, (∀ t ≥ 0, ∀ δ > 0, ∀ᶠ θ in atTop, ∀ C, H t - δ ≤ c C + t * r θ C) ∧ ∀ t ≥ 0, ∀ δ > 0, ∀ θ, ∃ C, c C + t * r θ C < H t + δ := by
    have below {t} (p : 0 ≤ t) (θ) : BddBelow (.range fun C => c C + t * r θ C) := ⟨0, Set.forall_mem_range.2 fun C => add_nonneg (mc C).1 (mul_nonneg p (mr θ C).1)⟩
    refine ⟨fun t => ⨆ θ, ⨅ C, c C + t * r θ C, fun t p δ q => ?_, fun t p δ q θ => exists_lt_of_ciInf_lt (lt_add_of_le_of_pos (le_ciSup (f := fun θ => ⨅ C, c C + t * r θ C)
      ⟨1 + t, Set.forall_mem_range.2 fun θ => (ciInf_le (below p θ) this.some).trans (add_le_add (mc _).2 (mul_le_of_le_one_right p (mr ..).2))⟩ θ) q)⟩
    obtain ⟨θ, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ θ, ⨅ C, c C + t * r θ C) q)
    exact (eventually_ge_atTop θ).mono fun _ k C => l.le.trans ((ciInf_le (below p θ) C).trans (by grw [mono k C]))
  have step {t t'} (p : 0 ≤ t) (q : 0 ≤ t') : H t' ≤ H t + max (t' - t) 0 := le_of_forall_pos_le_add fun δ k => by
    obtain ⟨θ, l⟩ := (lo t' q _ (half_pos k)).exists
    obtain ⟨C, k⟩ := hi t p _ (half_pos k) θ
    linarith [l C, mul_le_mul (le_max_left (t' - t) 0) (mr θ C).2 (mr θ C).1 (le_max_right ..)]
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt p (2 + (Λ + 2) * (2 * Λ + 3))
  obtain ⟨k, fine⟩ := exists_nat_one_div_lt ε0
  obtain ⟨s, s0, short⟩ := exists_pos_mul_lt (lt_min ε0 one_pos) (k + 1 : ℝ)
  obtain ⟨t, ⟨t0, t1⟩, flat⟩ := exists_affine (h := H) s0 (by simpa [s0.le] using step z (add_nonneg z s0.le))
    (fun t l => by simpa [s0.le] using step (add_nonneg (z.trans l) s0.le) (z.trans l)) k
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt (lt_min ε0 (mul_pos s0 ε0)) (4 : ℝ)
  rw [lt_min_iff] at short tiny
  replace flat := flat.trans (show _ ≤ s * ε by grw [← fine, mul_one_div])
  have u0 : 0 ≤ t + s := by linarith
  obtain ⟨θ, l₀, l₁, l₂⟩ := ((lo t (z.trans t0) δ δ0).and ((lo _ u0 δ δ0).and (lo (t + s + s) (by linarith) δ δ0))).exists
  obtain ⟨C, nC⟩ := hi _ u0 δ δ0 θ
  obtain ⟨θ', low⟩ := big C.1 C.2
  obtain ⟨D, nD⟩ := hi _ u0 δ δ0 (max θ θ')
  obtain ⟨U, V, eq, sub⟩ := pair C D
  have nD' : c D + (t + s) * r θ D < H (t + s) + δ := by grw [mono (le_max_left θ θ') D]; exact nD
  have both := mul_le_mul_of_nonneg_left (sub θ).1 u0
  have near : r θ U - r θ V ≤ 2 * ε := le_of_mul_le_mul_left (by linarith [l₀ U, l₂ V]) s0
  have u1 : t + s ≤ Λ + 1 := by linarith
  have gap : c V - c U ≤ (2 * Λ + 3) * ε := by linarith [l₁ U, mul_le_mul_of_nonneg_left near u0, mul_le_mul_of_nonneg_right u1 ε0.le]
  obtain ⟨-, lip, a₁, a₂⟩ := sub (max θ θ')
  rw [← ec, ← er] at low
  grw [mono (le_max_right θ θ') C] at low
  have far := step z u0
  rw [max_eq_left (by linarith)] at far
  have last : b ≤ H Λ + η - ε + δ := by
    linarith [mul_le_mul_of_nonneg_right (show Λ ≤ t + s by linarith) (mr (max θ θ') C).1, mul_le_mul_of_nonneg_left (show r (max θ θ') C - r (max θ θ') D ≤ (2 * Λ + 3) * ε by linarith) u0,
      mul_le_mul_of_nonneg_right u1 (show 0 ≤ (2 * Λ + 3) * ε by positivity)]
  exact (lo Λ z δ δ0).exists.imp fun θ l C f => by have := l ⟨C, f⟩; rw [ec, er] at this; linarith

theorem exists_depth (z : 0 ≤ Λ) (p : 0 < η) {g : Ω.Sub Unit → ℝ} (le : ∀ θ z C, e θ z C ≤ g C) (lim : ∀ C, ∀ δ > 0, ∀ᶠ θ in atTop, g C - δ ≤ m (e θ · C)) :
    ∃ θ, ∀ 𝒞 : Finset (Ω.Sub Unit), ∃ φ, Bdd φ ∧ 0 ≤ φ ∧ m φ ≤ η ∧ ∀ z, ∀ C ∈ 𝒞, ⨅ D, exc ⊤ D + Λ * g D ≤ exc ⊤ C + Λ * e θ z C + φ z := by
  classical
  obtain ⟨o, -⟩ := μ.exists_lt (.const 0) ((μ.const 0).trans_lt one_pos)
  have be (θ) (C : X → _) : Bdd fun z => e θ z (C z) := .of_mem fun _ => h.mem ..
  have bc (C : X → Ω.Sub Unit) : Bdd fun z => exc ⊤ (C z) := .of_mem fun _ => excess_mem_Icc ..
  have inf (C) := ciInf_le (f := fun D => exc ⊤ D + Λ * g D) ⟨0, Set.forall_mem_range.2 fun D => add_nonneg (exc_nonneg ..) (mul_nonneg z ((h.mem 0 o D).1.trans (le ..)))⟩ C
  have q : 0 < η / 3 := by positivity
  obtain ⟨N, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ D, exc ⊤ D + Λ * g D) q)
  generalize ⨅ D, exc ⊤ D + Λ * g D = b at *
  have sum (𝒞 : Finset (Ω.Sub Unit)) : ∀ δ > 0, ∀ᶠ θ in atTop, ∃ φ, Bdd φ ∧ 0 ≤ φ ∧ m φ ≤ δ ∧ ∀ z, ∀ C ∈ 𝒞, g C ≤ e θ z C + φ z := by
    induction 𝒞 using Finset.induction with
    | empty => exact fun δ p => .of_forall fun _ => ⟨_, .const 0, le_rfl, (μ.const 0).trans_le p.le, by simp⟩
    | insert C 𝒞 _ ih =>
      refine fun δ p => ((ih _ (half_pos p)).and (lim C _ (half_pos p))).mono fun θ ⟨⟨φ, b, z, l, k⟩, n⟩ => ?_
      have b' := (be θ fun _ => C).mul (-1)
      refine ⟨_, (b.add (.const (g C))).add b', fun x => ?_, ?_, fun x => (Finset.forall_mem_insert ..).2 ⟨by linarith [show 0 ≤ φ x from z x], fun D i => by linarith [k x D i, le θ x C]⟩⟩
      · change 0 ≤ _ + _; linarith [show 0 ≤ φ x from z x, le θ x C]
      · rw [μ.add (b.add (.const _)) b', μ.add b (.const _), μ.mul _ (be θ fun _ => C), μ.const]; linarith
  refine (minimax μ h (b := b - η / 3) z q fun C f => ?_).imp fun θ low 𝒞 => ?_
  · obtain ⟨δ, d, small⟩ := exists_pos_mul_lt q Λ
    obtain ⟨θ, φ, bφ, -, l, k⟩ := (sum f.toFinset δ d).exists
    have := μ.mono (.const b) ((bc C).add (((be θ C).add bφ).mul Λ)) fun x => (inf (C x)).trans (by grw [k x (C x) (by simp)])
    rw [μ.const, μ.add (bc C) (((be θ C).add bφ).mul Λ), μ.mul _ ((be θ C).add bφ), μ.add (be θ C) bφ] at this
    exact ⟨θ, by linarith [mul_le_mul_of_nonneg_left l z]⟩
  choose C mem least using fun x => (insert N 𝒞).exists_min_image (fun C => exc ⊤ C + Λ * e θ x C) (by simp)
  have b' := (bc C).add ((be θ C).mul Λ)
  refine ⟨_, (Bdd.const (b + η / 3)).add (b'.mul (-1)), fun x => ?_, ?_, fun x D i => by linarith [least x D (Finset.mem_insert_of_mem i)]⟩
  · change 0 ≤ _ + _; linarith [least x N (by simp), mul_le_mul_of_nonneg_left (le θ x N) z]
  · rw [μ.add (.const _) (b'.mul _), μ.const, μ.mul _ b', μ.add (bc C) ((be θ C).mul Λ), μ.mul _ (be θ C)]
    linarith [low C ((insert N 𝒞).finite_toSet.subset (Set.range_subset_iff.2 mem))]

end FormsAsCovers.Blur.Thick.Embed
