import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.TruncatedHeightBoundCost
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.LimitVariety
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {ε τ : ℝ}

open Printed.Limits in
theorem exists_trunc_le_tilt (t : 0 ≤ τ) (e : 0 < ε) : ∃ τ' ≥ 0, ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)]
    (𝓕 : Varieties Ω (Fin 2)) (Y : ∀ n, (Ω n).Sub Unit), ∀ u > 0, (∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) →
      𝓕.trunc 𝓕.rulings (τ * u) Y ≤ 𝓕.corank Y * (∑ i, 𝓕.tilt (quot Y) i (τ' * u) + ε * u) := by
  by_contra! h
  choose I Ω _ _ 𝓕 Y u u0 y lt using fun j : ℕ => h j j.cast_nonneg
  have hi (j) := trunc_le_corank (𝓕 j).nef_rulings (mul_nonneg t (u0 j).le) (Y j)
  have w0 (j) : 0 < (𝓕 j).corank (Y j) := (corank_nonneg _).lt_of_ne fun z => by simpa [← z] using (lt j).trans_le (hi j)
  let S : Sequence Ω (Fin 2) := ⟨hyperfilter ℕ, 𝓕, u, u0⟩
  have o : S.limit.Over (glue fun j => quot (Y j)) := S.over_limit.2 (.of_forall fun j => over_quot (y j) (w0 j))
  obtain ⟨q, ⟨-, qτ⟩, (tq : Tendsto _ _ _)⟩ := (isCompact_Icc (a := 0) (b := τ)).ultrafilter_le_nhds'
    (S.𝒱.map fun j => (𝓕 j).trunc (𝓕 j).rulings (τ * u j) (Y j) / (𝓕 j).corank (Y j) / u j) (Eventually.of_forall (f := (S.𝒱 : Filter ℕ)) fun j =>
      ⟨div_nonneg (div_nonneg (trunc_nonneg (by simp) (mul_nonneg t (u0 j).le) _) (w0 j).le) (u0 j).le, (div_le_iff₀ (u0 j)).2 ((div_le_iff₀ (w0 j)).2 (hi j))⟩)
  have low (Λ : ℝ) (l : 0 ≤ Λ) : S.limit.tilt (glue fun j => quot (Y j)) 0 Λ + S.limit.tilt (glue fun j => quot (Y j)) 1 Λ + ε ≤ q := by
    refine le_of_tendsto_of_tendsto (((S.tendsto_tilt o 0 l).add (S.tendsto_tilt o 1 l)).add_const ε) tq ?_
    filter_upwards [Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop Λ)] with j (le : Λ ≤ j)
    have m (i) := (over_quot (y j) (w0 j)).tilt_mono i (mul_nonneg l (u0 j).le) (mul_le_mul_of_nonneg_right le (u0 j).le)
    have := (lt_div_iff₀' (w0 j)).2 (lt j)
    rw [Fin.sum_univ_two] at this
    simp only [S, le_div_iff₀ (u0 j), add_mul, div_mul_cancel₀ _ (u0 j).ne']
    linarith [m 0, m 1]
  have r := (o.rational (a := fun _ => q) (Fin.forall_fin_two.2 (forall_and.1 fun Λ : ℕ => by
    constructor <;> linarith [low Λ Λ.cast_nonneg, o.tilt_nonneg 0 Λ.cast_nonneg, o.tilt_nonneg 1 Λ.cast_nonneg]))).1
  have deg := le_of_tendsto (((r.tendsto_deg 0).add (r.tendsto_deg 1)).add_const ε) ((eventually_ge_atTop 0).mono low)
  have τ0 : 0 < τ := by have := low 0 le_rfl; simp only [tilt_zero] at this; linarith
  obtain ⟨θ, θ0, θ1, big⟩ := (show ∀ᶠ θ : ℝ in 𝓝 0, θ < 1 ∧ (1 + θ / 2) * (q - ε) < (1 - θ / 2) * q by
    apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [e])).exists_gt
  obtain ⟨x, x0, rfl⟩ : ∃ x > 0, τ = 2 * θ * x := ⟨τ / (2 * θ), by positivity, by field_simp⟩
  choose V v using fun j => (𝓕 j).exists_box (a := fun _ => x * u j) fun _ => (mul_pos x0 (u0 j)).le
  have box : S.limit.Box (glue V) fun _ => x := S.box_limit (.of_forall v) (by simp [S, (u0 _).ne'])
  have o' : S.limit.Over (glue fun j => V j * quot (Y j)) := box.even.over.mul o
  have l : 0 ≤ (1 + θ) ^ 2 * x ^ 2 := by positivity
  have lower : (1 - θ / 2) * x * q + x ^ 2 ≤ S.limit.hull (glue V * glue fun j => quot (Y j)) ((1 + θ) ^ 2 * x ^ 2) :=
    le_trans (le_of_tendsto_of_tendsto' ((tq.const_mul _).add_const _) (S.tendsto_hull o' l) fun j => by
      have u := u0 j
      have := (div_le_iff₀' (w0 j)).2 ((v j).cost_trunc_rulings_le_corank_mul_hull (by positivity) (y j) θ0.le θ1.le)
      rw [le_sub_iff_add_le, mul_pow, ← mul_assoc (_ ^ 2), ← mul_assoc (2 * θ)] at this
      simp only [S, Fintype.card_fin]
      exact (le_div_iff₀ (by positivity)).2 (le_trans (le_of_eq (by field_simp)) this)) (S.le_hull_limit o' l)
  linarith [box.cost_hull_mul_sub_le_deg r θ0.le, mul_lt_mul_of_pos_left big x0, mul_le_mul_of_nonneg_left deg (show 0 ≤ (1 + θ / 2) * x by positivity)]

theorem Sheaf.bdl_and_ht_le_of_tiltHt_le {L : Lin} [World L] {A : L.Sub Unit} {c : ℝ} (h : ∀ Λ, 0 ≤ Λ → tiltHt Λ A ≤ c) : Bdl A ∧ ht A ≤ c :=
  (Degrees.closed c).closure_subset <| Metric.mem_closure_iff.2 fun ε e => by
    have l : 0 ≤ (|c| + 1) / ε := by positivity
    obtain ⟨B, b, -, eq⟩ := exists_tiltHt' l A
    refine ⟨B, ⟨b, by linarith [h _ l, mul_nonneg l (dist_nonneg (x := B) (y := A))]⟩, lt_of_mul_lt_mul_left ?_ l⟩
    rw [dist_comm, div_mul_cancel₀ _ e.ne']
    linarith [h _ l, Degrees.ht_nonneg b, le_abs_self c]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {N A X Y : Ω.Sub Unit} {Λ c : ℝ}

@[simp] theorem corank_family (Y : Ω.Sub Unit) : V.family.corank (fun _ => Y) = 1 - rk Y := V.family.lim_const _
@[simp] theorem gap_family (X Y : Ω.Sub Unit) : V.family.gap (fun _ => X) (fun _ => Y) = dist X Y := V.family.lim_const _

theorem Sheaf.tilt_family (X : Sys Ω) (i Λ) : V.family.tilt (fun _ => X) i Λ = (V.height i).tilt X Λ := by
  change V.family.lim (fun _ => (V.height i).tilt X (Λ * 1) / 1) = _
  simp

theorem Sheaf.tilt_fixed (y : V.field Y) (i) (l : 0 ≤ Λ) :
    V.family.corank (fun _ => Y) * V.family.tilt (quot fun _ => Y) i Λ = tiltHt Λ ((V.height i).emb Y) := by
  rw [corank_family, tilt_family, ← excess_top_eq_one_sub_rank, Height.excess_mul_tilt_eq_tiltHt _ (Class.top _) y l]; simp

theorem Sheaf.rational_fixed (o : (sys N A).Over V.const V.field) (le : A ≤ N) (b : ∀ i, Bdl ((V.height i).emb A)) :
    V.family.Rational (fun _ => sys N A) ∧ ∀ i, V.family.deg (fun _ => sys N A) i = ht ((V.height i).emb A) / exc N A := by
  have ⟨n, a, p⟩ := Sys.over_sys.1 o
  have eq (i Λ) : V.family.tilt (fun _ => sys N A) i Λ = tiltHt Λ ((V.height i).emb A) / exc N A := by
    rw [tilt_family, Height.tilt_sys _ (V.le n) a, ← PHom.map_inf _ (V.le n) a, inf_eq_right.2 le]
  obtain ⟨r, d⟩ := Over.rational (𝓕 := V.family) (.of_forall fun _ => o) fun i Λ =>
    (eq i Λ).trans_le (div_le_div_of_nonneg_right (tiltHt_le_ht Λ.cast_nonneg (b i)) p.le)
  exact ⟨r, fun i => (d i).antisymm <| (div_le_iff₀ p).2
    (bdl_and_ht_le_of_tiltHt_le fun Λ l => (div_le_iff₀ p).1 (eq i Λ ▸ r.over.tilt_le_of_nat (r.tilt_le i) l)).2⟩

theorem subsheaf_family_iff : V.family.Subsheaf (fun _ => Y) ↔ V.field Y ∧ ∀ i, Bdl ((V.height i).emb Y) :=
  ⟨fun y => have f : V.field Y := y.field.exists.choose_spec; ⟨f, fun i => (Sheaf.bdl_and_ht_le_of_tiltHt_le fun _ l => Sheaf.tilt_fixed f i l ▸ y.tilt_le i l).1⟩,
    fun ⟨f, b⟩ => (subsheaf_of_tilt (𝓕 := V.family) (.of_forall fun _ => f) fun i Λ =>
      (Sheaf.tilt_fixed f i Λ.cast_nonneg).trans_le (tiltHt_le_ht Λ.cast_nonneg (b i))).1⟩

theorem Subsheaf.degree_family (y : V.family.Subsheaf fun _ => Y) (i) : V.family.degree i (V.family.chern fun _ => Y) = ht ((V.height i).emb Y) :=
  have ⟨f, b⟩ := subsheaf_family_iff.1 y
  ((subsheaf_of_tilt y.field fun i Λ => (Sheaf.tilt_fixed f i Λ.cast_nonneg).trans_le (tiltHt_le_ht Λ.cast_nonneg (b i))).2 i).antisymm
    (Sheaf.bdl_and_ht_le_of_tiltHt_le fun _ l => Sheaf.tilt_fixed f i l ▸ y.tilt_le i l).2

namespace Sheaf

variable (V) in
def tilts (Λ : ℝ) (Y : Ω.Sub Unit) : ℝ := ∑ i, tiltHt Λ ((V.height i).emb Y)

omit [Complete Ω] in
theorem tilts_mono (l : 0 ≤ Λ) (le : Λ ≤ c) (Y) : tilts V Λ Y ≤ tilts V c Y := Finset.sum_le_sum fun _ _ => tiltHt_mono l le _

theorem limit {X : ℕ → Ω.Sub Unit} (x : ∀ m, V.field (X m)) (t : Tendsto X atTop (𝓝 A)) (h : ∀ Λ, 0 ≤ Λ → ∀ᶠ m in atTop, tilts V Λ (X m) + τ * dist (X m) Y ≤ c) :
    (V.field A ∧ ∀ i, Bdl ((V.height i).emb A)) ∧ ∑ i, ht ((V.height i).emb A) + τ * dist A Y ≤ c := by
  have a : V.field A := (V.field.closed (ι := Unit)).mem_of_tendsto t (.of_forall x)
  have le (Λ) (l : 0 ≤ Λ) : tilts V Λ A + τ * dist A Y ≤ c := by
    have := (Continuous.tendsto (f := fun X => tilts V Λ A - 2 * Λ * dist A X + τ * dist X Y) (by fun_prop) A).comp t
    simpa using le_of_tendsto this (b := c) <| (h Λ l).mono fun m h => by
      have k (i) := tiltHt_le_add l ((V.height i).emb A) ((V.height i).emb (X m))
      simp only [(V.height _).emb.dist_eq a (x m), tilts, Fin.sum_univ_two, Function.comp] at k h ⊢
      linarith [k 0, k 1]
  have first (Λ') (l' : 0 ≤ Λ') := bdl_and_ht_le_of_tiltHt_le (A := (V.height 0).emb A) (c := c - τ * dist A Y - tiltHt Λ' ((V.height 1).emb A)) fun Λ l => by
    have := le (max Λ Λ') (by positivity)
    rw [tilts, Fin.sum_univ_two] at this
    linarith [tiltHt_mono l (le_max_left Λ Λ') ((V.height 0).emb A), tiltHt_mono l' (le_max_right Λ Λ') ((V.height 1).emb A)]
  have second := bdl_and_ht_le_of_tiltHt_le (A := (V.height 1).emb A) (c := c - τ * dist A Y - ht ((V.height 0).emb A)) fun Λ l => by linarith [(first Λ l).2]
  exact ⟨⟨a, Fin.forall_fin_two.2 ⟨(first 0 le_rfl).1, second.1⟩⟩, by rw [Fin.sum_univ_two]; linarith [second.2]⟩

theorem exists_term (V : Variety Ω (Fin 2)) (t : 0 ≤ τ) (l : 0 ≤ Λ) (h : V.family.trunc V.family.rulings τ (fun _ => Y) < c) :
    ∃ X, V.field X ∧ tilts V Λ X + τ * dist X Y ≤ c := by
  obtain ⟨X, x, eq⟩ := exists_trunc_eq V.family.nef_rulings one_pos (by simp) t fun _ => Y
  rw [dot_rulings] at eq
  obtain ⟨n, f, h⟩ := (x.field.and ((((tendsto_tiltHt_quot x.field 0 l).add (tendsto_tiltHt_quot x.field 1 l)).add
    ((tendsto_gap X fun _ => Y).const_mul τ)).eventually_le_const (u := c) (by linarith [x.tilt_le 0 l, x.tilt_le 1 l]))).exists
  simp only [Variety.family_unit, mul_one, div_one] at h
  exact ⟨X n, f, by rw [tilts, Fin.sum_univ_two]; exact h⟩

theorem exists_near (V : Variety Ω (Fin 2)) (t : 0 ≤ τ) (e : 0 < ε) (Y : Ω.Sub Unit) : ∃ X, (V.field X ∧ ∀ i, Bdl ((V.height i).emb X)) ∧
    ∑ i, ht ((V.height i).emb X) + τ * dist X Y ≤ V.family.trunc V.family.rulings τ (fun _ => Y) + 2 * ε := by
  choose p p0 h using fun m : ℕ => exists_trunc_le_tilt (τ := τ + 2 ^ m) (ε := ε / 4 * 2⁻¹ ^ m) (by positivity) (by positivity)
  generalize eq : V.family.trunc V.family.rulings τ (fun _ => Y) = c
  have l (m : ℕ) : 0 ≤ p m + m := add_nonneg (p0 m) m.cast_nonneg
  have step (m : ℕ) (X : Ω.Sub Unit) (x : V.field X) := exists_term V (Y := X) (τ := τ + 2 ^ m) (c := tilts V (p m + m) X + ε / 2 * 2⁻¹ ^ m)
    (by positivity) (l (m + 1)) (by
      have := h m _ _ V.family (fun _ => X) 1 one_pos (.of_forall fun _ => x)
      simp only [mul_one, mul_add, Finset.mul_sum, tilt_fixed x _ (p0 m)] at this
      rw [corank_family, ← tilts] at this
      have pos : 0 < ε / 4 * 2⁻¹ ^ m := by positivity
      linarith [tilts_mono (V := V) (p0 m) (le_add_of_nonneg_right m.cast_nonneg) X, mul_nonneg (rk_nonneg X) pos.le])
  choose! next f le using step
  obtain ⟨Z, z, start⟩ := exists_term V (Y := Y) (c := c + ε) t (l 0) (by linarith)
  let X (m : ℕ) : Ω.Sub Unit := m.rec Z next
  have inv (m) : V.field (X m) ∧ tilts V (p m + m) (X m) + τ * dist (X m) Y + ε * 2⁻¹ ^ m ≤ c + 2 * ε := by
    induction m with
    | zero => exact ⟨z, by change tilts V _ Z + τ * dist Z Y + _ ≤ _; rw [pow_zero]; linarith⟩
    | succ m ih =>
      refine ⟨f _ _ ih.1, ?_⟩
      rw [show X (m + 1) = next m (X m) from rfl, pow_succ]
      linarith [le m _ ih.1, ih.2, mul_le_mul_of_nonneg_left (dist_triangle (next m (X m)) (X m) Y) t, show 0 ≤ 2 ^ m * dist (next m (X m)) (X m) by positivity]
  have pos (m : ℕ) : 0 < ε * 2⁻¹ ^ m := by positivity
  obtain ⟨A, lim, -⟩ := exists_tendsto_of_geometric (X := X) (C := c + 2 * ε) (r := 2⁻¹) (by norm_num) fun m => by
    rw [inv_pow, le_mul_inv_iff₀ (by positivity), dist_comm, show X (m + 1) = next m (X m) from rfl]
    have : 0 ≤ tilts V _ (next m (X m)) := Finset.sum_nonneg fun _ _ => tiltHt_nonneg (l (m + 1)) _
    linarith [le m _ (inv m).1, (inv m).2, pos m, mul_nonneg t (dist_nonneg (x := X m) (y := Y)), mul_nonneg t (dist_nonneg (x := next m (X m)) (y := X m))]
  exact ⟨A, limit (inv · |>.1) lim fun Λ l => (tendsto_natCast_atTop_atTop.eventually_ge_atTop Λ).mono fun m h => by
    linarith [(inv m).2, pos m, tilts_mono (V := V) l (le_add_of_nonneg_of_le (p0 m) h) (X m)]⟩

end Sheaf

theorem exists_fixed_trunc_eq (V : Variety Ω (Fin 2)) (t : 0 ≤ τ) (Y : Ω.Sub Unit) : ∃ X, V.family.Subsheaf (fun _ => X) ∧
    V.family.dot V.family.rulings (V.family.chern fun _ => X) + τ * dist X Y = V.family.trunc V.family.rulings τ fun _ => Y := by
  have eq {X} (x : V.family.Subsheaf fun _ => X) : V.family.dot V.family.rulings (V.family.chern fun _ => X) = ∑ i, ht ((V.height i).emb X) := by
    simp only [dot_rulings, x.degree_family, Fin.sum_univ_two]
  have lo {X} (x : V.family.Subsheaf fun _ => X) := gap_family (V := V) X Y ▸ x.trunc_le V.family.nef_rulings t fun _ => Y
  let S : Super (Ω.Sub Unit) :=
    { P X := V.family.Subsheaf fun _ => X
      d X := -(V.family.dot V.family.rulings (V.family.chern fun _ => X) + τ * dist X Y)
      nonempty := ⟨⊤, .top⟩
      sup := .sup
      inf := .inf
      super {A B} a b := by
        have p : V.family.dot V.family.rulings (V.family.chern (fun _ => A ⊓ B) + V.family.chern fun _ => A ⊔ B) ≤ _ := V.family.nef_rulings.dot_mono (a.submodular b)
        have q := mul_le_mul_of_nonneg_left (gap_submodular (𝓕 := V.family) (fun _ => A) (fun _ => B) (fun _ => Y) fun _ => Y) t
        simp only [Pi.inf_def, Pi.sup_def, gap_family, inf_idem, sup_idem, map_add] at p q
        linarith
      bounded := ⟨_, fun _ x => neg_le_neg (lo x)⟩
      closed c := IsSeqClosed.isClosed fun X A x lim => by
        obtain ⟨a, le⟩ := Sheaf.limit (τ := τ) (Y := Y) (c := -c) (fun m => (subsheaf_family_iff.1 (x m).1).1) lim fun Λ l => .of_forall fun m => by
          have : Sheaf.tilts V Λ (X m) ≤ _ := Finset.sum_le_sum fun i _ => tiltHt_le_ht l ((subsheaf_family_iff.1 (x m).1).2 i)
          linarith [(x m).2, eq (x m).1]
        exact ⟨subsheaf_family_iff.2 a, by linarith [eq (subsheaf_family_iff.2 a)]⟩ }
  refine ⟨S.best 0, S.best_mem 0, le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (lo (S.best_mem 0))⟩
  obtain ⟨X, x, le⟩ := Sheaf.exists_near V t (half_pos e) Y
  have := S.gap_nonneg (subsheaf_family_iff.2 x) 0
  rw [Super.gap, S.H_eq] at this
  generalize S.best 0 = B at this ⊢
  simp only [S] at this
  linarith [eq (subsheaf_family_iff.2 x)]

theorem exists_bundle_near (t : 0 ≤ τ) (e : 0 < ε) : ∃ τ' ≥ 0, ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) (N A : Ω.Sub Unit), ∀ u > 0,
    V.const N → V.field A → ∃ B ≤ N, (V.field B ∧ ∀ i, Bdl ((V.height i).emb B)) ∧
      ∑ i, ht ((V.height i).emb B) + τ * u * dist B (N ⊓ A) ≤ ∑ i, tiltHt (τ' * u) ((V.height i).emb (N ⊓ A)) + ε * u * exc N A := by
  obtain ⟨τ', t', h⟩ := exists_trunc_le_tilt t e
  refine ⟨τ', t', fun Ω _ _ V N A u u0 n a => ?_⟩
  obtain ⟨Z, z, c⟩ := V.rich.exists_isCompl (V.rich.swaps_iff_le_exchangeable.1 V.swaps (V.le n))
  have na := V.field.inf (V.le n) a
  have f : V.field (N ⊓ A ⊔ Z) := Class.sup _ na (V.le z)
  obtain ⟨X, x, eq⟩ := exists_fixed_trunc_eq V (mul_nonneg t u0.le) (N ⊓ A ⊔ Z)
  have ⟨fx, b⟩ := subsheaf_family_iff.1 x
  have l := mul_nonneg t' u0.le
  replace h := eq.trans_le (h _ _ V.family _ u u0 (.of_forall fun _ => f))
  simp only [mul_add, Finset.mul_sum, Sheaf.tilt_fixed f _ l] at h
  refine ⟨N ⊓ X, inf_le_left, ⟨V.field.inf (V.le n) fx, fun i => by rw [PHom.map_inf _ (V.le n) fx]; exact Bdl.inf ((V.height i).neutral n).1 (b i)⟩, ?_⟩
  have d := mul_le_mul_of_nonneg_left (dist_inf_inf N X N (N ⊓ A ⊔ Z)) (mul_nonneg t u0.le)
  rw [Cut.inf_fill c, dist_self] at d
  rw [corank_family, ← Sheaf.excess_top_eq_one_sub_rank, Cut.excess_top_inf_sup_of_isCompl c] at h
  simp only [dot_rulings, x.degree_family, Fin.sum_univ_two, PHom.map_inf _ (V.le n) fx, PHom.map_sup _ na (V.le z)] at h ⊢
  have p (i) := tiltHt_sup_neutral l ((V.height i).neutral z) ((V.height i).emb (N ⊓ A))
  have q (i) : ht ((V.height i).emb N ⊓ (V.height i).emb X) ≤ ht ((V.height i).emb X) := by
    have m := (V.height i).neutral n
    linarith [ht_sup_add_inf m.1 (b i), m.2, Degrees.ht_nonneg (Bdl.sup m.1 (b i))]
  linarith [p 0, p 1, q 0, q 1]

end
end Maass.Varieties
