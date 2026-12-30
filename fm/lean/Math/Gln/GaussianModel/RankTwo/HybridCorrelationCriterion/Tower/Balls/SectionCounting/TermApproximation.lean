import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Lemmas
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.LocalProportions

noncomputable section
namespace RankTwoForms.Hybrid.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Varieties Multi
variable (A : Multi) (u : ℕ → ℕ) {n : ℕ}

def ray (X : Sys (MultiSurfaceFunctions n A.k)) : NS (A.scaled u n) := NS.mk (A.line u X)

def Under (X : Sys (MultiSurfaceFunctions n A.k)) (ξ : NS (A.scaled u n)) : Prop :=
  A.Fixed X ∧ ∃ Y, A.Fixed Y ∧ NS.cls (A.var n).family (fun _ => X) ≤ NS.cls (A.var n).family (fun _ => Y) ∧ ray A u Y ≤ ξ

variable {A u} [NeZero n] {X Y : Sys (MultiSurfaceFunctions n A.k)} {ξ η : NS (A.scaled u n)} {ε : ℝ}

theorem nef_ray (X : Sys (MultiSurfaceFunctions n A.k)) : (ray A u X).Nef := NS.nef_cls _

theorem ray_mul (x : A.Fixed X) (y : A.Fixed Y) : A.Fixed (X * Y) ∧ ray A u (X * Y) = ray A u X + ray A u Y :=
  ⟨Rational.mul x y, by simpa only [ray, line, mul_pow] using! NS.cls_mul (rational_line x u) (rational_line y u)⟩

theorem ray_prod {α : Type} {X : α → Sys (MultiSurfaceFunctions n A.k)} (x : ∀ a, A.Fixed (X a)) (s : Finset α) : A.Fixed (∏ a ∈ s, X a) ∧ ray A u (∏ a ∈ s, X a) = ∑ a ∈ s, ray A u (X a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Rational.one, by simp only [ray, line, Finset.prod_empty, one_pow]; exact (congrArg NS.mk cls_one).trans (map_zero _)⟩
  | cons a s _ h => simpa only [Finset.prod_cons, Finset.sum_cons, h.2] using ray_mul (u := u) (x a) h.1

theorem Under.of_le (x : A.Fixed X) (l : ray A u X ≤ ξ) : Under A u X ξ := ⟨x, X, x, le_rfl, l⟩

theorem Under.mono (h : Under A u X ξ) (l : ξ ≤ η) : Under A u X η := h.imp_right (·.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans l⟩)

theorem Under.mul : Under A u X ξ → Under A u Y η → Under A u (X * Y) (ξ + η) := fun ⟨x, _, v, a, b⟩ ⟨y, _, w, c, d⟩ =>
  ⟨Rational.mul x y, _, (ray_mul (u := u) v w).1, (NS.cls_mul x y).trans_le ((add_le_add a c).trans (NS.cls_mul v w).ge), (ray_mul v w).2.trans_le (add_le_add b d)⟩

theorem exists_near (y : η.Nef) (p : 0 < η.vol) (e : 0 < ε) : ∃ δ > (0 : ℝ), ∀ ξ : NS (A.scaled u n), ξ.Nef →
    (∀ s ≥ (0 : ℝ), (ξ + s • η).vol ≤ (η + s • η + δ • NS.H _).vol) → η.vol - δ ≤ ξ.vol → ‖ξ - η‖ ≤ ε := by
  by_contra! no
  choose x nef hi lo far using fun m : ℕ => no _ (Nat.one_div_pos_of_nat (n := m))
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have up (s : ℝ) := ((NS.continuous_vol_line (η + s • η) (NS.H _)).tendsto' 0 (η + s • η).vol (by simp)).comp z
  have v : Tendsto (fun m => (x m).vol) atTop (𝓝 η.vol) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using z.const_sub η.vol) (by simpa only [zero_smul, add_zero] using up 0) lo
      fun m => by simpa only [zero_smul, add_zero] using! hi m 0 le_rfl
  obtain ⟨m, h⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (NS.tendsto_of_vol (l := atTop) (.of_forall nef) y p fun s s0 => by
    have d := Fintype.card_ne_zero (α := Fin n × Fin 2)
    have t := ((v.rpow_const (p := (Fintype.card (Fin n × Fin 2) : ℝ)⁻¹) (.inl p.ne')).add_const ((s • η).vol ^ (Fintype.card (Fin n × Fin 2) : ℝ)⁻¹)).pow (Fintype.card (Fin n × Fin 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (t.trans_eq (congrArg _ ?_)) (up s) (fun m => ?_) (hi · s s0)
    · rw [show η + s • η = (1 + s) • η by module, NS.vol_smul, NS.vol_smul, Real.mul_rpow (by positivity) p.le, Real.pow_rpow_inv_natCast s0 d, ← one_add_mul, mul_pow,
        Real.rpow_inv_natCast_pow p.le d]
    · have := (nef m).vol_nonneg; have := (y.smul s0).vol_nonneg
      exact (pow_le_pow_left₀ (by positivity) (NS.minkowski (nef m) (y.smul s0)) _).trans (Real.rpow_inv_natCast_pow ((nef m).add (y.smul s0)).vol_nonneg d).le)).eventually_le_const e).exists
  exact h.not_gt (far m)

theorem exists_ample (A : Multi) (n) [NeZero n] (e : 0 < ε) : ∃ F : Sys (MultiSurfaceFunctions n A.k), A.Fixed F ∧
    ∀ u, (∀ i, 0 < u i) → Tendsto u (hyperfilter ℕ) atTop → NS.H _ ≤ ray A u F ∧ ray A u F ≤ (1 + ε) • NS.H _ := by
  have nef (j : Fin n) : Surf.Nef ((1 + ε / 2) • (1, 0) : (A.S j).SystemClass₂) := ((A.S j).nef_rulings zero_le_one).smul (by positivity)
  have (j : Fin n) : ∃ Y, (A.S j).Fixed Y ∧ ‖(1 + ε / 2) • (1, 0) - (A.S j).cls Y‖ ≤ ε / 4 := by
    obtain ⟨Y, l⟩ := Metric.mem_closure_range_iff.1 (nef j) (ε / 4) (by positivity)
    rw [dist_eq_norm] at l
    by_cases y : (A.S j).Fixed Y
    exacts [⟨Y, y, l.le⟩, ⟨1, .one, by simpa only [Surf.cls_one, Surf.cls_of_not y] using l.le⟩]
  choose Y y l using this
  have f (u) := ray_prod (u := u) (fun j => fixed_value (y j)) .univ
  refine ⟨_, (f 1).1, fun u pos top => ?_⟩
  have z (j : Fin n) := smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (l j) zero_le_two) (steady_pullback (j := j) pos top ((A.S j).nef_rulings zero_le_one)).nef.nonneg
  rw [(f u).2, ← sum_pullback_one pos, Finset.smul_sum]
  constructor <;> refine Finset.sum_le_sum fun j _ => ?_ <;> rw [ray, ← pullback_cls pos (y j)]
  · have := pullback_le pos top (nef j) (Surf.nef_cls (Y j))
    rw [map_smul] at this
    class_combination this + z j
  · have := pullback_le pos top (Surf.nef_cls (Y j)) (nef j)
    rw [map_smul, norm_sub_rev] at this
    class_combination this + z j

variable (pos : ∀ i, 0 < u i)
include pos

theorem degree_ray (x : A.Fixed X) (i) : NS.degree i (ray A u X) = (A.var n).family.deg (fun _ => X) i := by
  rw [ray, NS.degree_mk, degree_cls (rational_line x u), deg_line x pos]

theorem vol_ray (x : A.Fixed X) (y : A.Fixed Y) (r : ℝ) :
    (ray A u X + r • ray A u Y).vol = (NS.cls (A.var n).family (fun _ => X) + r • NS.cls (A.var n).family fun _ => Y).vol := by
  simp only [ray, NS.cls, ← map_smul, ← map_add, NS.vol_mk, Varieties.vol]
  congr 1
  simpa using inter_line (V := A.var n) (X := fun b => cond b X Y) (fun | true => x | false => y) pos ((.X (.inl true) + r • .X (.inl false)) ^ Fintype.card (Fin n × Fin 2))

theorem Under.vol_le (h : Under A u X ξ) (x : ξ.Nef) (y : Steady η) : (ray A u X + η).vol ≤ (ξ + η).vol := by
  obtain ⟨f, Y, g, l, m⟩ := h
  obtain ⟨Z, r, z, r0, t⟩ := y.exists_tendsto
  have lim (X) := NS.tendsto_vol (.of_forall fun m => (nef_ray X).add ((nef_ray (Z m)).smul (r0 m))) (t.const_add (ray A u X))
  refine (le_of_tendsto_of_tendsto' (lim X) (lim Y) fun m => ?_).trans (((nef_ray Y).add y.nef).vol_mono (x.add y.nef) (add_le_add m le_rfl))
  have k := (NS.nef_cls (𝓕 := (A.var n).family) fun _ => Z m).smul (r0 m)
  rw [vol_ray pos f (z m), vol_ray pos g (z m)]
  exact ((NS.nef_cls _).add k).vol_mono ((NS.nef_cls _).add k) (add_le_add l le_rfl)

theorem Under.deg_le (h : Under A u X ξ) (i) : (A.var n).family.deg (fun _ => X) i ≤ NS.degree i ξ := by
  obtain ⟨f, Y, g, l, m⟩ := h
  grw [← NS.degree_mono i m, degree_ray pos g, ← degree_cls f, ← degree_cls g]
  simpa using NS.degree_mono i l

theorem eventually_near (top : Tendsto u (hyperfilter ℕ) atTop) (y : Steady η) (e : 0 < ε) : ∃ δ > (0 : ℝ), ∀ ⦃v Z⦄, (∀ i, 0 < v i) → Tendsto v (hyperfilter ℕ) atTop →
    (A.scaled v n).Rational Z → (η + NS.H _).vol ≤ (NS.cls (A.scaled v n) Z + NS.H _).vol →
      (∀ᶠ i in hyperfilter ℕ, Under A u (Z i) ((v i : ℝ) • (η + δ • NS.H _))) → ∀ᶠ i in hyperfilter ℕ, ‖(v i : ℝ)⁻¹ • ray A u (Z i) - η‖ ≤ ε := by
  have s := y.add pos (steady_H pos)
  obtain ⟨γ, g0, near⟩ := exists_near s.nef (one_pos.trans_le (NS.vol_H.ge.trans (NS.nef_H.vol_mono s.nef (le_add_of_nonneg_left y.nef.nonneg)))) e
  obtain ⟨t, ⟨t1, small⟩⟩ : ∃ t > (0 : ℝ), (1 + t) ^ Fintype.card (Fin n × Fin 2) * ((η + NS.H _).vol - γ) < (η + NS.H _).vol :=
    Eventually.exists_gt (ContinuousAt.eventually_lt (g := fun _ => (η + NS.H _).vol) (by fun_prop) continuousAt_const (by simpa))
  obtain ⟨F, f, ample⟩ := exists_ample A n t1
  refine ⟨γ, g0, fun v Z v0 high z lo under => ?_⟩
  have p (i) : (0 : ℝ) < v i := mod_cast v0 i
  have pow (m : ℕ) : A.Fixed (F ^ m) ∧ ray A u (F ^ m) = (m : ℝ) • ray A u F := by simpa [Nat.cast_smul_eq_nsmul] using ray_prod (u := u) (fun _ : ℕ => f) (.range m)
  suffices ∀ᶠ i in hyperfilter ℕ, (η + NS.H _).vol - γ ≤ ((v i : ℝ)⁻¹ • ray A u (Z i) + NS.H _).vol by
    filter_upwards [this, under] with i l h
    have := p i
    refine le_of_eq_of_le (by simp) (near _ (((nef_ray _).smul (by positivity)).add NS.nef_H) (fun r r0 => ?_) l)
    refine le_of_mul_le_mul_left ?_ (pow_pos this (Fintype.card (Fin n × Fin 2)))
    rw [← NS.vol_smul, ← NS.vol_smul]
    convert h.vol_le pos ((y.nef.add (NS.nef_H.smul g0.le)).smul this.le) (((steady_H pos).add pos (s.smul r0)).smul this.le) using 2 <;> match_scalars <;> field_simp
    ring
  by_contra no
  have r := rational_line f v
  refine small.not_ge (lo.trans ((((NS.nef_cls _).add NS.nef_H).vol_mono (NS.nef_cls _) ((add_le_add le_rfl (ample v v0 high).1).trans (NS.cls_mul z r).ge)).trans ?_))
  rw [NS.vol_mk]
  obtain ⟨C, c⟩ := Finite.exists_le fun i => NS.degree i (η + γ • NS.H _ + ray A u F)
  refine vol_le_of_terms (C := C) (z.mul r) ?_
  filter_upwards [Ultrafilter.eventually_not.2 no, under] with i l h
  have k := h.mul (.of_le (pow (v i)).1 (pow _).2.le)
  have := p i
  rw [show (A.scaled v n).unit i = v i by simp [unit_scale _ v0, -scale_unit]]
  refine ⟨k.1, fun j => (k.deg_le pos j).trans (by grw [← smul_add, map_smul, smul_eq_mul, c j, mul_comm]), ?_⟩
  have e := vol_ray pos k.1 f 0
  simp only [zero_smul, add_zero, NS.vol_mk] at e
  have x := (nef_ray (u := u) (Z i)).smul (inv_nonneg.2 this.le)
  refine e.ge.trans ?_
  grw [← le_of_not_ge l, mul_comm _ ((v i : ℝ) ^ _), ← NS.vol_smul, ← NS.vol_smul]
  refine (nef_ray _).vol_mono (((x.add NS.nef_H).smul (by positivity)).smul this.le) ?_
  rw [(ray_mul h.1 (pow _).1).2, (pow _).2, smul_comm, smul_add, smul_inv_smul₀ this.ne']
  class_combination smul_le_smul_of_nonneg_left (ample u pos top).2 this.le + ((nef_ray (u := u) (Z i)).smul t1.le).nonneg

end RankTwoForms.Hybrid.Count
