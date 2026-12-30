import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.EqualMass
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Transfer

noncomputable section
namespace SteinbergForms.Filling.Cells
open Filter Set Topology SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le one_lt_p sum_le add_le)
variable [SteinbergRankThree.Datum] {n m a : ℕ} {ι : Type} [Fintype ι] {s : Leaf.Stage} {A B P V : Set (Pt n)} {Z : ι → Pt n → Cl} {u : ι → ℝ} {δ : ℝ}

theorem Split.stableAt (X : Split s P Z m) (p : 0 ≤ u) (sub : P ⊆ A) : StableAt s A (depths P Z u) := by
  classical
  obtain ⟨κ, c, κ₀⟩ := ((exists_cauchy (n := n) X.C p).and (eventually_ge_atTop 0)).exists
  have bdd {f} (m : f ∈ s.polys n) : f ∈ s.bdd n := ⟨s.polynomials_le_functions m, by simpa using (Stage.Analytic.of_polys (Y := univ) m).exists_le⟩
  refine ⟨_, mul_pos p_pos (p_rpow_pos κ), fun q Q ν _ g v h t l => ?_⟩
  have an (k) := (h k).2.subset sub
  have lev (k) := mem_ofLevel.2 ⟨_, an k⟩
  have e := p_rpow_pos (κ + -t)
  have e' (k) : 0 < (ℓ : ℝ) ^ (κ + -t) / (‖v k‖ + 1) := by positivity
  obtain ⟨F, H⟩ := (eventually_cofinite.1 (eventually_all.2 fun k => eventually_all.2 fun a =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (X.split.tendsto (lev k) a)).eventually_le_const (e' k))).exists_finset
  have E (k) := Q.sum (α := (.univ ×ˢ F : Finset X.JetIndex₂)) (fun x => bdd (X.mon_mem x)) fun x => X.rational (an k) x.1.1 x.1.2
  simp only [fun f => (Finset.sum_coe_sort _ _).trans (X.trunc_apply F f).symm] at E
  have this (k) := Q.add _ (sub_mem (h k).1 (E k).1) _ (E k).1
  simp only [sub_add_cancel, (E _).2] at this
  simp only [this, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm, mul_assoc, ← Real.rpow_add p_pos]
  refine add_le (sum_le (by positivity) fun k _ => ?_) (sum_le (by positivity) fun x _ => ?_)
  · grw [norm_mul, Q.norm_le (sub_mem (h k).1 (E k).1) (e' k) fun z i => ?_, mul_left_comm, mul_div_left_comm, div_le_one_of_le₀ (by simp) (by positivity), mul_one]
    simpa [trunc_apply, Finset.sum_product, mon, power] using X.split.rest F (lev k) (e' k).le z i.1 fun a J m =>
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => by positivity) fun j _ => pow_le_one₀ (norm_nonneg _) (X.split.Z_le j z i.1))).trans
        (not_not.1 (mt (H J).2 m) k a)
  replace c := c X.split (sum_mem fun k _ => Subalgebra.smul_mem _ (lev k) _) l x.1.1 x.1.2
  simp only [map_sum, map_smul, smul_eq_mul] at c
  simp only [← mul_assoc, ← Finset.sum_mul]
  grw [norm_mul, c, Q.norm_le (bdd (X.mon_mem x)) (p_rpow_pos (-wt u x.1.2)) fun z i => by grw [norm_mon, power_le i, X.split.β_le _ z i.1, mul_one], mul_left_comm,
    ← Real.rpow_add p_pos]
  exact le_of_eq (by ring_nf)

theorem Stable.mono (h : Stable A V) (l : A ⊆ B) : Stable B V :=
  ⟨h.subset.trans l, h.fixed, h.out.mono fun _ => .imp fun _ => .imp_right fun k q Q ν _ g v a => k q Q ν g v fun j => ⟨(a j).1, (a j).2.subset l⟩⟩

variable [NeZero n]

theorem piece_subset {M : ℕ} {y ρ η} {z : Pt n} : piece a M y ρ z ⊆ Shape.tubeAt ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩ y z 0 ((ℓ : ℝ) ^ (-M : ℝ)) :=
  fun _ m => ⟨by simpa using m.1, mul_pow_le_one.1 (m.2 none)⟩

theorem eventually_stable (h : Bounded B) (Θ : ℝ) (p : 0 < δ) : ∀ᶠ S in thin, ∀ z ∈ B, ∀ y, ‖z.base - y‖ ≤ S.wide → ∀ r ∈ Ioc 0 S.wide, ∀ t ∈ Icc 0 Θ,
    ∃ U, S.tubeAt y z (t + δ) r ⊆ U ∧ U ⊆ S.tubeAt y z t r ∧ Stable (S.tubeAt y z 0 S.wide) U := by
  obtain ⟨𝒜, f, -, cov, k⟩ := exists_atlas h
  have := f.to_subtype
  rw [thin_iff]; filter_upwards [eventually_all.2 fun j : 𝒜 => (k j j.2).2.2] with a C
  filter_upwards [eventually_all.2 fun j => (C j).some.eventually_depths Θ p, self_mem_nhdsWithin] with η H q
  filter_upwards [eventually_all.2 H, eventually_all.2 fun j => eventually_ge_atTop (C j).some.M] with M H l z m y d r o t b
  obtain ⟨j, i, u⟩ := cov z m
  replace u := subset_of_around (k j i).1 u
  obtain ⟨ε, H, e⟩ := ((H ⟨j, i⟩ r o.1).and self_mem_nhdsWithin).exists
  obtain ⟨Z, ag, X⟩ := ((C ⟨j, i⟩).some.pieces (Z := (univ : Set Unit)) (v := Empty.elim) (z := fun _ => z) (l _)
    ⟨⟨nofun, fun _ _ _ => ⟨∅, by simp⟩⟩, fun _ _ => .const _, h.tame.mono (by simpa)⟩ (fun _ _ => u) (.const y)
    fun _ _ => d.trans (p_rpow_le.2 (by simpa using l ⟨j, i⟩))).exists_charts e one_pos
  replace H := H z u y _ d (fun i w k => ag () trivial i w (.inl k)) t b.2 r ⟨le_rfl, o.2⟩
  replace X := X.mono fun k ⟨X, _⟩ => let _ := X.fintype; (X.split () trivial).eventually.mono fun 𝕜 ⟨Y⟩ =>
    And.intro (Y.fixes_depths (Shape.expo ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩ t r)) (Y.stableAt (Shape.equationValuation_nonneg (S := ⟨a, η, _⟩) q b.1 o.1 o.2) (piece_subset (η := η)))
  refine ⟨_, H.2 b.1, H.1, fun _ m => piece_subset m.1, (eventually_ge_atTop _).mono fun _ => X.exists.choose_spec.exists.choose_spec.1.mono, frequently_atTop.2 fun s => ?_⟩
  obtain ⟨k, X, l⟩ := (X.and (eventually_ge_atTop s.2)).exists
  obtain ⟨𝕜, X, m⟩ := (X.and (eventually_ge_atTop s.1)).exists
  exact ⟨(𝕜, k), ⟨m, l⟩, X.2⟩

def IsSup (V : Set (Pt n)) (T : Pt n → Set (Pt n)) (F : Pt n → Pt n → Cl) (N : ℝ) (c σ : Pt n → ℝ) : Prop :=
  ∀ z ∈ V, ∀ b, σ z ≤ b ↔ c z ≤ b ∧ ∀ w ∈ T z, ‖F z w‖ ≤ (ℓ : ℝ) ^ (b * N)

omit [NeZero n] in
theorem exists_isSup {T : Pt n → Set (Pt n)} {F : Pt n → Pt n → Cl} {N : ℝ} (p : 0 < N) (h : ∀ z ∈ V, ∃ b : ℝ, ∀ w ∈ T z, ‖F z w‖ ≤ (ℓ : ℝ) ^ (b * N)) (c) :
    ∃ σ, IsSup V T F N c σ := by
  let U (z) := Ici (c z) ∩ ⋂ w ∈ T z, {b | ‖F z w‖ ≤ (ℓ : ℝ) ^ (b * N)}
  have M {x} {a b : ℝ} (l : a ≤ b) (h : x ≤ (ℓ : ℝ) ^ (a * N)) : x ≤ (ℓ : ℝ) ^ (b * N) := h.trans (p_rpow_le.2 (by gcongr))
  refine ⟨(sInf <| U ·), fun z m b => ⟨fun l => ?_, fun k => csInf_le bddBelow_Ici.inter_of_left (by simpa [U] using k)⟩⟩
  obtain ⟨d, k⟩ := h z m
  obtain ⟨i, j⟩ := IsClosed.csInf_mem (s := U z) (isClosed_Ici.inter (isClosed_biInter fun _ _ => isClosed_le continuous_const
    ((Real.continuous_const_rpow p_pos.ne').comp (by fun_prop)))) ⟨max (c z) d, le_max_left (c z) d, mem_iInter₂.2 fun w m => M (le_max_right ..) (k w m)⟩ bddBelow_Ici.inter_of_left
  exact ⟨le_trans i l, fun w m => M l (mem_iInter₂.1 j w m)⟩

theorem Charts.rough {P T : Pt n → Set (Pt n)} {Z : ι → _} {k} (X : Charts V (integral V) P Z k) {u₀ u₁ u₂ : ι → ℝ} {F σ lo} {N R E e : ℝ}
    (p₀ : 0 ≤ u₀) (p₂ : 0 ≤ u₂) (p : 0 < N) (q : 0 < E) (e₀ : 0 ≤ e) (l : 4 * e * R ≤ E) (w : ∀ J, wt u₂ J - wt u₁ J ≤ e * (wt u₁ J - wt u₀ J))
    (r : Function.uncurry F ∈ Cells.regular (total V P) (coords n (integral V) k)) (lev : ∀ y ∈ V, F y ∈ ofLevel k (P y)) (h : IsSup V T F N lo σ)
    (a : ∀ y ∈ V, T y ∈ Icc (depths (P y) (Z · <| Prod.mk y ·) u₂) (depths (P y) (Z · <| Prod.mk y ·) u₁))
    (b : ∀ y ∈ V, ∀ z ∈ depths (P y) (Z · <| Prod.mk y ·) u₀, ‖F y z‖ ≤ (ℓ : ℝ) ^ ((lo y + R) * N)) (floor : Rough V lo (E / 2)) :
    Rough V σ E := fun x m I _ U c H => by
  let _ := X.fintype
  have lt {s t : ℝ} := Real.rpow_lt_rpow_left_iff (y := s) (z := t) one_lt_p
  obtain o | o := le_or_gt (σ x - E / 2) (lo x)
  · exact (floor x m I U c fun i => ⟨(H i).1, (H i).2.1, fun z o => ((h z ((H i).2.1 o) _).1 ((H i).2.2 z o)).1⟩).imp fun f ⟨a, k, p, b, c⟩ =>
      ⟨a, k, p, le_trans (negPower_anti (by nlinarith)) b, fun i z m => (c i z m).trans (negPower_anti (by nlinarith))⟩
  simp only [← le_rpow_iff, ← rpow_le_iff]
  replace H (i z) (o : z ∈ U i) := And.intro ((H i).2.1 o) ((h z ((H i).2.1 o) _).1 ((H i).2.2 z o))
  obtain ⟨z, i, big⟩ : ∃ z ∈ T x, (ℓ : ℝ) ^ ((σ x - E / 2) * N) < ‖F x z‖ := by by_contra! k; linarith [(h x m _).2 ⟨by linarith, k⟩]
  obtain ⟨κ, c₀, c₂⟩ := ((exists_cauchy (n := n) X.C p₀).and (exists_cauchy (n := n) X.C p₂)).exists
  obtain ⟨j, ⟨j₁, j₂⟩, j₀⟩ := ((((tendsto_natCast_atTop_atTop.const_mul_atTop p).const_mul_atTop q).eventually
    ((eventually_ge_atTop (1 + κ)).and (eventually_ge_atTop (4 * e * κ)))).and (eventually_ne_atTop 0)).exists
  have pow {Y y} {t : ℝ} (k : ∀ z ∈ Y, ‖F y z‖ ≤ (ℓ : ℝ) ^ (t * N)) : Val Y (-(t * N * j)) (F y ^ j) := fun z m => by
    grw [neg_neg, Real.rpow_mul_natCast p_pos.le, ← k z m]; simp
  obtain ⟨ν, J, large⟩ : ∃ ν J, (ℓ : ℝ) ^ (wt u₁ J + (σ x - E / 2) * N * j) < ‖X.c x ν J (F x ^ j)‖ := by
    by_contra! k
    replace i := (a x m).2 i
    refine (pow_lt_pow_left₀ big (p_rpow_pos _).le j₀).not_ge ?_
    simpa [Real.rpow_mul_natCast p_pos.le] using (X.split x m).rest ∅ (pow_mem (lev x m) j) (p_rpow_pos ((σ x - E / 2) * N * j)).le z i.1 fun ν J _ => by
      grw [power_le i, k, ← Real.rpow_add p_pos]; simp
  have := mul_le_mul_of_nonneg_left (lt.1 (large.trans_le (c₀ (X.split x m) (pow_mem (lev x m) j) (pow (b x m)) ν J))).le e₀
  obtain ⟨d, d₀, d₁⟩ := Local.exists_norm_btwn Cl (p_rpow_pos (-wt u₂ J)) (lt.2 (lt_add_one _))
  refine ⟨fun y => d * X.c y ν J (F y ^ j), (analytic V).smul_mem ((regular_integral V).le (X.regular (pow_mem r j) ν J)) d, N * j, by positivity, ?_, fun i y m => ?_⟩
  · grw [norm_mul, ← d₀, ← large, ← Real.rpow_add p_pos, p_rpow_le]
    linarith [w J, mul_le_mul_of_nonneg_right (show 4 * e * (lo x + R - (σ x - E / 2)) ≤ E by grw [← l]; gcongr; linarith) (show 0 ≤ N * j by positivity)]
  obtain ⟨m, -, k⟩ := H i y m
  grw [norm_mul, d₁, c₂ (X.split y m) (pow_mem (lev y m) j) (pow fun z i => k z ((a y m).1 i)), ← Real.rpow_add p_pos, p_rpow_le]; linarith

theorem exists_rough (h : Bounded B) : ∃ 𝒱 ∈ fine B, ∀ Θ R : ℝ, ∀ t₀ > 0, ∀ E > 0, ∀ᶠ S in thin, ∀ V ∈ 𝒱, Affinoid V → ∀ y : Pt n → Roots ℂ_[ℓ],
    (y = (·.base) ∨ ∃ c, y = fun _ => c) → (∀ z ∈ V, ‖z.base - y z‖ ≤ S.wide) → ∀ r ∈ Ioc 0 S.wide, ∀ t ∈ Icc t₀ Θ,
    ∀ A F, Affinoid A → IsSum V A F → (∀ z ∈ V, S.tubeAt (y z) z 0 S.wide ⊆ A) → ∀ N > 0, ∀ c σ, IsSup V (fun z => S.tubeAt (y z) z t r) F N c σ →
      (∀ z ∈ V, ∀ w ∈ S.tubeAt (y z) z 0 r, ‖F z w‖ ≤ (ℓ : ℝ) ^ ((c z + R) * N)) → Rough V c (E / 2) → Rough V σ E := by
  obtain ⟨𝒜, f, -, cov, k⟩ := exists_atlas h
  have := f.to_subtype
  refine ⟨{V | ∃ j : 𝒜, V ⊆ j.1.2}, (fine_of (R := fun p => ∀ j ∈ 𝒜, p.1 ∈ j.1 → p.2 ∈ j.2) (f.eventually_all.2 fun j m =>
    (eventually_inf_principal (s := Prod.fst ⁻¹' j.1)).1 (le_close (mem_inf_of_right (mem_principal_self _)) (fun _ _ m _ _ l => mem_inf_of_left (close_poly m l))
      (k j m).1))).mono fun _ ⟨x, m, h⟩ => let ⟨j, i, e⟩ := cov x m; ⟨⟨j, i⟩, (h · · j i e)⟩, fun Θ R t₀ p E q => ?_⟩
  obtain ⟨e, e₁, e₀, e₂⟩ := (((((by fun_prop : Continuous fun e : ℝ => 4 * e * R).tendsto' 0 0 (by simp)).eventually_le_const q).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have δ₀ : 0 < e * t₀ / 2 := by positivity
  rw [thin_iff]; filter_upwards [eventually_all.2 fun j : 𝒜 => (k j j.2).2.2] with a C
  filter_upwards [eventually_all.2 fun j => (C j).some.eventually_depths Θ δ₀, self_mem_nhdsWithin] with η H (η₀ : 0 < η)
  filter_upwards [eventually_all.2 H, eventually_all.2 fun j => eventually_ge_atTop (C j).some.M]
    with M H l V ⟨j, sub⟩ v y centre d r o t ⟨t₁, t₂⟩ A F aff ⟨ν, _, f, g, an, eq⟩ big N N₀ c σ sup bdd
  have pc := (C j).some.pieces (y := y) (l j) (moving_integral v) sub
    (by obtain rfl | ⟨c, rfl⟩ := centre; exacts [Shtuka.family_base (moving_integral v).family, .const c]) fun z m => (d z m).trans (p_rpow_le.2 (by simpa using l j))
  obtain ⟨ε, H, ε₀⟩ := ((H j r o.1).and self_mem_nhdsWithin).exists
  obtain ⟨Z, ag, X⟩ := pc.exists_charts ε₀ one_pos
  replace H (z) (m : z ∈ V) (t) (i : t ≤ Θ) := H z (sub m) (y z) _ (d z m) (fun i w k => ag z m i w (.inl k)) t i r ⟨le_rfl, o.2⟩
  choose s as using (an · |>.2)
  obtain ⟨k, ⟨X, -⟩, snd, high⟩ := (X.and ((pc.regular_snd aff fun z m => piece_subset.trans (big z m)).and
    (eventually_all.2 fun i => eventually_ge_atTop (s i).2))).exists
  have lev (i) {U} (l : U ⊆ A) : g i ∈ ofLevel k U := mem_ofLevel.2 ⟨(s i).1, ((as i).subset l).mono ⟨le_rfl, high i⟩⟩
  have pos {t} (p : 0 ≤ t) := Shape.equationValuation_nonneg (n := n) (S := ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩) η₀ p o.1 o.2
  refine X.rough (u₁ := Shape.expo ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩ (t - e * t₀ / 2) r) (R := R) (pos le_rfl) (pos (p.le.trans t₁)) N₀ q e₀.le e₁ (fun J => ?_) ?_
    (fun z m => ?_) sup (fun z m => ⟨(H z m t t₂).1, by simpa using (H z m (t - e * t₀ / 2) (by linarith)).2 (by nlinarith)⟩)
    fun z m w i => bdd z m w ((H z m 0 (by linarith)).1 i)
  · simp only [Shape.weight_equationValuation]
    linarith [mul_le_mul_of_nonneg_right (show t₀ / 2 ≤ t - e * t₀ / 2 by nlinarith) (show 0 ≤ e * ((∑ i, (J (some i) : ℝ)) / η) by positivity)]
  · convert sum_mem (t := .univ) fun i _ => mul_mem (regular_fst ((regular_integral V).ge (an i).1) _ k)
      (snd _ (lev i .rfl)) using 1
    ext p; simp [Function.uncurry, eq]
  rw [show F z = ∑ i, f i z • g i by ext; simp [eq]]
  exact sum_mem fun i _ => Subalgebra.smul_mem _ (lev i (piece_subset.trans (big z m))) _

end SteinbergForms.Filling.Cells
