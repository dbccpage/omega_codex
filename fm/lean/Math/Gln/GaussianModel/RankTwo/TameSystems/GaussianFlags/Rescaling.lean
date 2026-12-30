import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.SubsheafHeights
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Varieties

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Y : ℕ → Sys Ω} {N : Sys Ω} {G : Ω.Sub Unit} {u : ℕ → ℕ} {C ε : ℝ}

omit [Complete Ω] in
theorem unit_eq {n} (p : 0 < u n) : (V.family.scale u).unit n = u n := by simp [Nat.succ_le_of_lt p]

theorem converges_of_tail (t : ∀ᶠ n in V.family.𝒰, 0 < u n ∧ V.family.Rational (fun _ => X n) ∧ ∀ i, V.family.deg (fun _ => X n) i ≤ C * u n)
    (h : ∀ i, ∀ ε > 0, ∃ τ : ℕ, ∀ᶠ n in V.family.𝒰, V.family.deg (fun _ => X n) i ≤ V.family.tilt (fun _ => X n) i (τ * u n) + ε * u n) :
    (V.family.scale u).Converges X := by
  have o : (V.family.scale u).Over X := t.mono fun n h => h.2.1.over.exists.choose_spec
  have r := (o.rational_of_terms (a := fun _ => C) (t.mono fun _ h => h.2.1) fun i c l => t.mono fun n h =>
    (h.2.2 i).trans (by grw [unit_eq h.1, l])).1
  refine ⟨r, t.mono fun _ h => h.2.1, fun i => tendsto_order.2 ⟨fun _ => o.eventually_lt_term_deg (t.mono fun _ h => h.2.1), fun c l => ?_⟩⟩
  obtain ⟨ε, e, l⟩ := Degree.exists_small ((V.family.scale u).deg X i + ·) (b := c) (by simpa)
  obtain ⟨τ, h⟩ := h i ε e
  filter_upwards [t, h, ((o.tendsto_term_tilt i τ.cast_nonneg).add_const ε).eventually_lt_const (by grw [r.tilt_le]; exact l)] with n t h l
  refine lt_of_le_of_lt ?_ l
  rw [unit_eq t.1, div_add' _ _ _ (Nat.cast_ne_zero.2 t.1.ne')]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem converges_pows (x : V.family.Rational fun _ => N) (p : ∀ᶠ n in V.family.𝒰, 0 < u n) : (V.family.scale u).Converges fun n => N ^ u n := by
  obtain h | ⟨m, h⟩ := (V.family.𝒰.map u).le_cofinite_or_eq_pure
  · exact (x.converges_pow (t := 1) (Nat.cofinite_eq_atTop ▸ h) (tendsto_const_nhds.congr' (p.mono fun n p => by simp [p.ne']))).2
  have h : ∀ᶠ n in V.family.𝒰, u n = m := show {m} ∈ V.family.𝒰.map u by rw [h]; rfl
  refine converges_of_tail (C := ∑ i, V.family.deg (fun _ => N ^ m) i) ((p.and h).mono fun n ⟨p, h⟩ => ⟨p, x.pow _, fun i => ?_⟩) fun i ε e => ?_
  · subst h
    exact (Finset.single_le_sum (fun i _ => deg_nonneg _ i) (Finset.mem_univ i)).trans
      (le_mul_of_one_le_right (Finset.sum_nonneg fun i _ => deg_nonneg _ i) (mod_cast p))
  obtain ⟨T, l⟩ := eventually_atTop.1 ((((x.pow m).tendsto_deg i).add_const ε).eventually_const_le (lt_add_of_pos_right _ e))
  refine ⟨⌈T⌉₊, (p.and h).mono fun n ⟨p, h⟩ => ?_⟩
  subst h
  exact (l _ ((Nat.le_ceil T).trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 p)))).trans
    (add_le_add le_rfl (le_mul_of_one_le_right e.le (mod_cast p)))

theorem length_le {a : ℕ → ℝ} {c w : ℝ} (x : (V.family.scale u).Converges X) (r : V.family.Rational fun _ => N) (t : Tendsto a V.family.𝒰 (𝓝 c))
    (h : ∀ᶠ n in V.family.𝒰, 0 < u n ∧ ‖(a n / u n) • V.family.cls (fun _ => X n) - w • V.family.cls fun _ => N‖ ≤ ε) :
    ‖c • (V.family.scale u).cls X - w • (V.family.scale u).cls fun n => N ^ u n‖ ≤ ε := by
  have y := converges_pows r (h.mono fun _ h => h.1)
  have key {X Y} (x : (V.family.scale u).Converges X) (y : (V.family.scale u).Converges Y) :
      Tendsto (fun n => inner ℝ (V.family.cls fun _ => X n) (V.family.cls fun _ => Y n) / u n ^ 2) V.family.𝒰
        (𝓝 (inner ℝ ((V.family.scale u).cls X) ((V.family.scale u).cls Y))) := by
    rw [inner_eq_dot, dot_rulings_cls x.rational, dot_rulings_cls y.rational]
    refine ((((x.tendsto 0).add (x.tendsto 1)).mul ((y.tendsto 0).add (y.tendsto 1))).sub (x.tendsto_dot y)).congr' ?_
    filter_upwards [h, x.term, y.term] with n h x y
    rw [inner_eq_dot, dot_rulings_cls (𝓕 := V.family) x, dot_rulings_cls (𝓕 := V.family) y, unit_eq h.1, ← add_div, ← add_div, div_mul_div_comm, ← sq, ← sub_div]
    rfl
  refine le_of_sq_le_sq ?_ ((norm_nonneg _).trans h.exists.choose_spec.2)
  rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
  simp only [real_inner_smul_left, real_inner_smul_right]
  refine le_of_tendsto (((t.mul (t.mul (key x x))).sub (((t.mul (key x y)).const_mul w).const_mul 2)).add (((key y y).const_mul w).const_mul w)) ?_
  filter_upwards [h] with n ⟨p, h⟩
  refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, show V.family.cls (fun _ => N ^ u n) = _ from cls_pow r (u n)]
  simp only [real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem exists_chern_eq (x : V.family.Rational fun _ => N) : ∃ Y, V.Subsheaf Y ∧ V.family.chern (fun _ => Y) = N.rank • V.family.cls fun _ => N := by
  obtain ⟨N, A, rfl⟩ := N.exists_rep
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (show (sys N A).Over V.const V.field from x.over.exists.choose_spec)
  obtain ⟨Z, z, c⟩ := V.rich.exists_isCompl (le_baseConstantPart n)
  have s {N A : Ω.Sub Unit} (n : V.const N) (a : V.field A) := Printed.Sheaves.isSubspace (𝓕 := V.family) (u := 1) (W := fun _ => N) (Y := fun _ => A)
    (w := exc N A) (by simp) (fun _ => n) (fun _ => a) (by simp)
  have h : Printed.Sheaves.HasClass V.family 1 (fun _ => N) (fun _ => A) _ := ⟨(s n a).1, fun _ => x, rfl⟩
  replace h := (h.congr (Y' := fun _ => N ⊓ A) (fun _ => V.field.inf (V.le n) a) (by ext1; simp)).directSum ((s z (V.le z)).1.hasClass_zero fun _ => z)
    (fun _ => inf_le_left) le_rfl fun _ => c.disjoint
  rw [show (fun _ : ℕ => N) ⊔ (fun _ => Z) = ⊤ from funext fun _ => c.sup_eq_top, (s n a).2, add_zero] at h
  exact ⟨N ⊓ A ⊔ Z, subsheaf_family_iff.1 h.subsheaf.1, Sys.rank_sys N A ▸ h.subsheaf.2⟩

theorem tilt_fixed (g : V.field G) (i) {τ : ℝ} (t : 0 ≤ τ) : tiltHt τ ((V.height i).emb G) = (1 - rk G) * V.family.tilt (fun _ => sys ⊤ G) i τ := by
  have := tendsto_tiltHt_quot (𝓕 := V.family) (Y := fun _ => G) (.of_forall fun _ => g) i t
  simp only [Variety.family_unit, mul_one, div_one, corank_fixed] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

theorem ht_fixed (g : V.Subsheaf G) (i) : ht ((V.height i).emb G) = (1 - rk G) * V.family.deg (fun _ => sys ⊤ G) i := by
  rw [← (family g).degree_family, (family g).degree_chern, corank_fixed]

end Maass.Gauss
