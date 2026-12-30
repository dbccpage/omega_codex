import Gln.GaussianModel.SteinbergForms.Local.UniformLimits

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {S α ι κ : Type} [Fintype ι] [Fintype κ] {Y : Set S} {u : α → S → Cl} {R C : ℝ} {ρ : S × Pt ι → ℝ} {n : ℕ}

variable (ι) in
def balls (Y : Set S) (R : ℝ) : Set (S × Pt ι) := {p | p.1 ∈ Y ∧ ‖p.2‖ ≤ R}

theorem Saturated.gen_mem (h : Saturated Y u) (a) : (fun p => toC (u a p.1)) ∈ limits (mixed ι u) (balls ι Y R) :=
  limits.of_mem (g := fun p : S × Pt ι => toC (u a p.1)) (Algebra.subset_adjoin (.inl ⟨a, rfl⟩)) fun p m => (norm_toC _).trans_le (h.le a _ m.1)

variable (ι R) in
theorem Saturated.fst (h : Saturated Y u) : IsMap (ring u) (mixed ι u) Y (balls ι Y R) Prod.fst := .adjoin (fun _ m => m.1) (forall_mem_range.2 h.gen_mem)

theorem family_of_levels {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {A : Subalgebra K (S → K)} {x : S → Roots ℂ_[ℓ]} (l : R < 1)
    (b : ∀ s ∈ Y, ‖x s‖ ≤ R) {k : ℕ} (h : (fun s => x s ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) ∈ limits A Y) {a : ℚ_[ℓ]} (o : ‖a‖ ≤ (ℓ : ℝ) ^ k) : (x · a) ∈ limits A Y :=
  limits.of_near fun ε p => by
    obtain ⟨δ, q, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_value ℂ_[ℓ] 1).eventually_le_const p)
    obtain ⟨j, J⟩ := (eventually_smul_le ℂ_[ℓ] l q).exists
    have := p_pos
    obtain ⟨d, e⟩ := (PadicInt.denseRange_natCast (p := ℓ)).exists_dist_lt ⟨ℓ ^ k * a, by simpa using inv_mul_le_one_of_le₀ o (by positivity)⟩
      (show 0 < (ℓ : ℝ)⁻¹ ^ k * (ℓ : ℝ)⁻¹ ^ j by positivity)
    refine ⟨_, pow_mem h d, fun s m => ?_⟩
    rw [Pi.pow_apply, ← apply_nat_mul, norm_sub_rev, ← sub_add_cancel a (d * (ℓ : ℚ_[ℓ])⁻¹ ^ k), apply_add, ← sub_one_mul, norm_mul, norm_apply, mul_one]
    refine (apply_le _ (b := ℓ ^ j * 1) ?_).trans (H (mem_closedBall_zero_iff.2 (J _ (b s m))))
    replace e : ‖ℓ ^ k * a - d‖ ≤ _ := e.le
    grw [show a - d * (ℓ : ℚ_[ℓ])⁻¹ ^ k = (ℓ : ℚ_[ℓ])⁻¹ ^ k * (ℓ ^ k * a - d) by rw [inv_pow]; have := p_ne; field_simp, norm_mul, e]
    simp [this.ne']

theorem family_snd (l : R < 1) (i : ι) : Family (mixed ι u) (balls ι Y R) (·.2 i) := by
  have b (p) (m : p ∈ balls ι Y R) : ‖p.2 i‖ ≤ R := (norm_le_pi_norm _ i).trans m.2
  refine ⟨⟨R, l, b⟩, fun a => ?_⟩
  obtain ⟨k, o⟩ := pow_unbounded_of_one_lt ‖a‖ one_lt_p
  refine (family_of_levels l b (limits.congr (add_mem (limits.of_mem (A := mixed ι u) (Algebra.subset_adjoin (.inr ⟨(k, i), rfl⟩))
    fun p _ => ((p.2 i).norm_apply_sub_one_lt _).le) (one_mem _)) (by simp [coordAt])) o.le).2

variable (Y u ρ) in
def IsGauge : Prop := ∀ R < 1, IsAbs (mixed ι u) (balls ι Y R) ρ

theorem IsGauge.comp (h : IsGauge Y u ρ) (s : Saturated Y u) {φ : S × Pt κ → Pt ι} (k : ∀ R < 1, ∀ i, Family (mixed κ u) (balls κ Y R) (φ · i)) :
    IsGauge Y u fun p => ρ (p.1, φ p) := fun R l => by
  choose Q o b using fun i => (k R l i).bdd
  obtain ⟨M, a, m⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsLT (o i)).and (Ioo_mem_nhdsLT one_pos)).exists
  refine IsMap.abs (φ := fun p : S × Pt κ => (p.1, φ p)) (.adjoin (fun p i => ?_) ?_) (h M m.2)
  · exact ⟨i.1, (pi_norm_le_iff_of_nonneg m.1.le).2 fun j => (b j p i).trans (a j).1.le⟩
  · rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    exacts [s.gen_mem a, limits.sub (limits.apply (k R l j.2) _) (limits.const 1)]

variable (Y u) in
def IsCut (U : S → ℝ → Set (Pt ι)) (C : ℝ) : Prop :=
  ∃ (ρ : ι → S × Pt ι → ℝ) (e : ι → ℝ) (J : Type) (_ : Fintype J) (φ : J → S × Pt ι → ℝ), (∀ j, IsGauge Y u (ρ j) ∧ 0 < e j) ∧ (∀ j, IsGauge Y u (φ j)) ∧
    ∃ R < 1, ∀ y ∈ Y, ∀ s ≥ C, ∀ x, (x ∈ U y (s + C) → (∀ j, φ j (y, x) ≤ 1) ∧ ∀ j, ρ j (y, x) ≤ (ℓ : ℝ) ^ (-(e j * s))) ∧
      ((∀ j, φ j (y, x) ≤ 1) → (∀ j, ρ j (y, x) ≤ (ℓ : ℝ) ^ (-(e j * s))) → x ∈ U y (s - C) ∧ ‖x‖ ≤ R ∧ ∀ j, φ j (y, x) < 1)

theorem IsCut.presented {U : S → ℝ → Set (Pt ι)} (h : IsCut Y u U C) (p : 0 ≤ C) (an : ∀ y ∈ Y, Antitone (U y)) : Presented Y u U (2 * C + 1) := fun K => by
  classical
  obtain ⟨ρ, e, J, _, φ, a, b, R, l, H⟩ := h
  obtain ⟨r, lr, r1⟩ := exists_between (max_lt l one_pos)
  choose c c1 c2 using fun j => exists_norm_btwn ℂ_[ℓ] (p_rpow_pos (-(e j * (C + 1))))
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_p (z := -(e j * C)) (by linarith [(a j).2]))
  have c0 (j) : 0 < ‖c j‖ := (p_rpow_pos _).trans (c1 j)
  choose g gm ge using fun j => ((a j).1 r r1).exists_mem (mul_pos (p_rpow_pos (-(e j * max K 0))) (c0 j))
  choose f fm fe using fun j => (b j r r1).exists_mem one_half_pos
  refine ⟨fun j => (c j)⁻¹ • g j, .image f .univ, e, r, max R 0, fun j => ⟨Subalgebra.smul_mem _ (gm j) _, (a j).2⟩, by simpa, by simp, lr, r1, fun y m => ?_⟩
  intro V
  have F (x) (o : ‖x‖ ≤ r) (j) : (‖f j (y, x)‖ ≤ 1 ↔ φ j (y, x) ≤ 1) ∧ (φ j (y, x) < 1 → ‖f j (y, x)‖ < 1) := by
    have := fe j (y, x) ⟨m, o⟩; clear * - this; grind
  have E (s) (k : s ≤ max K 0) (x) : x ∈ V s ↔ ‖x‖ ≤ r ∧ (∀ j, φ j (y, x) ≤ 1) ∧ ∀ j, ρ j (y, x) ≤ (ℓ : ℝ) ^ (-(e j * s)) * ‖c j‖ := by
    refine and_congr_right fun o => and_congr (by simp [(F x o _).1]) (forall_congr' fun j => ?_)
    have : (ℓ : ℝ) ^ (-(e j * max K 0)) * ‖c j‖ ≤ (ℓ : ℝ) ^ (-(e j * s)) * ‖c j‖ := by gcongr; exacts [one_lt_p.le, (a j).2.le]
    dsimp only; rw [Pi.smul_apply, _root_.norm_smul, norm_inv, inv_mul_le_iff₀' (c0 j)]
    simpa only [max_le_iff, this, and_true, eq_iff_iff] using congr($(ge j (y, x) ⟨m, o⟩) ≤ (ℓ : ℝ) ^ (-(e j * s)) * ‖c j‖)
  have I (s) (o : 0 ≤ s) (k x) (i : x ∈ V s) := (H y m (s + C) (by linarith) x).2 ((E s k x).1 i).2.1 fun j => by
    grw [((E s k x).1 i).2.2 j, (c2 j).le, ← Real.rpow_add p_pos, p_rpow_le]; linarith
  refine ⟨fun x i => ?_, fun s ⟨o, k⟩ => ⟨fun x i => ?_, fun x i => an y m (by linarith) (I s o (by simp [k]) x i).1⟩⟩
  · obtain ⟨-, a, b⟩ := I 0 le_rfl (by simp) x i
    exact ⟨le_max_of_le_left a, by simpa using fun j => (F x i.1 j).2 (b j)⟩
  · obtain ⟨A, B⟩ := H y m (s + (C + 1)) (by linarith) x
    obtain ⟨a, b⟩ := A (an y m (by linarith) i)
    refine (E s (by simp [k]) x).2 ⟨by grw [(B a b).2.1, ← lr.le, ← le_max_left], a, fun j => ?_⟩
    grw [b j, ← (c1 j).le, ← Real.rpow_add p_pos, p_rpow_le]; linarith

theorem antitone_columns {U : ℝ → Set (Pt (Fin n))} (h : Antitone U) (E : Type) : Antitone (columns E U) :=
  fun _ _ l _ m => ⟨fun j => h l (m.1 j), fun j => (m.2 j).trans (by simpa)⟩

protected theorem IsCut.columns {U : S → ℝ → Set (Pt (Fin n))} (h : IsCut Y u U C) (s : Saturated Y u) (p : 1 ≤ C) (E : Type) [Fintype E] :
    IsCut Y u (fun y => columns E (U y)) C := by
  obtain ⟨ρ, e, J, _, φ, a, b, R, l, H⟩ := h
  refine ⟨Sum.elim (fun j p => ρ j.2 (p.1, fun i => p.2 (.inl (j.1, i)))) fun j p => ‖p.2 (.inr j) 1 - 1‖, Sum.elim (e ·.2) 1, Fin n × J, inferInstance,
    fun j p => φ j.2 (p.1, fun i => p.2 (.inl (j.1, i))), ?_, fun j => (b j.2).comp s fun _ l _ => family_snd l _, _, max_lt l inv_p_lt, fun y m t o x => ?_⟩
  · rintro (j | j)
    exacts [⟨(a j.2).1.comp s fun _ l _ => family_snd l _, (a _).2⟩, ⟨fun _ l => isAbs_norm (limits.sub (limits.apply (family_snd l _) 1) (limits.const 1)), one_pos⟩]
  simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_mul]
  refine ⟨fun i => ⟨fun j => ((H y m t o _).1 (i.1 j)).1, fun j => ((H y m t o _).1 (i.1 j)).2, fun j => (i.2 j).trans (p_rpow_le.2 (by linarith))⟩, fun a ⟨b, c⟩ => ?_⟩
  have k (j) := (H y m t o _).2 (a j) (b j)
  refine ⟨⟨fun j => (k j).1, fun j => (c j).trans (p_rpow_le.2 (by linarith))⟩, (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_, fun j => (k j).2.2⟩
  rintro (j | j)
  · exact le_max_of_le_left ((norm_le_pi_norm (fun i => x (.inl (j.1, i))) j.2).trans (k j.1).2.1)
  · refine le_max_of_le_right ?_
    simpa using (apply_le_iff le_rfl).1 ((c j).trans (by rw [← Real.rpow_neg_one, p_rpow_le]; linarith))

@[simp] theorem act_inv_act (b : GL (Fin n) ℚ_[ℓ]) (x) : act b⁻¹.1 (act b.1 x) = x := by rw [← act_mul, b.inv_mul, act_one]
@[simp] theorem act_act_inv (b : GL (Fin n) ℚ_[ℓ]) (x) : act b.1 (act b⁻¹.1 x) = x := by rw [← act_mul, b.mul_inv, act_one]

theorem image_act (b : GL (Fin n) ℚ_[ℓ]) (U) : act b.1 '' U = act b⁻¹.1 ⁻¹' U := congrFun (image_eq_preimage_of_inverse (act_inv_act b) (act_act_inv b)) U

theorem IsCut.image {U : S → ℝ → Set (Pt (Fin n))} (h : IsCut Y u U C) (s : Saturated Y u) (B : GL (Fin n) ℚ_[ℓ]) :
    IsCut Y u (fun y s => act B.1 '' U y s) C := by
  obtain ⟨ρ, e, J, _, φ, a, c, R, l, H⟩ := h
  obtain ⟨Q, q, L⟩ := exists_act_bdd B.1 l
  simp only [image_act]
  let b := B⁻¹.1
  have k (R) (l : R < 1) (i) : Family (mixed (Fin n) u) (balls _ Y R) fun p => act b p.2 i := by
    simp only [act_apply]; exact family_sum fun j => (family_snd l j).smul _
  exact ⟨fun j p => ρ j (p.1, act b p.2), e, J, ‹_›, fun j p => φ j (p.1, act b p.2), fun j => ⟨(a j).1.comp s k, (a j).2⟩, fun j => (c j).comp s k,
    Q, q, fun y m t o x => (H y m t o (act b x)).imp_right fun h i j => (h i j).imp_right (.imp_left fun h => act_act_inv B x ▸ L _ h)⟩

theorem Presented.eventually {U : S → ℝ → Set (Pt ι)} (h : Presented Y u U C) (s : Saturated Y u) {l : Filter (S × S)} (m : ∀ᶠ p in l, p.1 ∈ Y ∧ p.2 ∈ Y)
    (t : ∀ a, Tendsto (fun p => u a p.1 - u a p.2) l (𝓝 0)) (K : ℝ) : ∀ᶠ p in l, ∀ s ∈ Icc 0 K, U p.1 (s + C) ⊆ U p.2 (s - C) := by
  have k (f) (i : f ∈ mixed ι u) : (∃ M > 0, ∀ y ∈ Y, ∀ x, ‖f (y, x)‖ ≤ M) ∧ ∀ ε > 0, ∀ᶠ p in l, ∀ x, ‖f (p.1, x) - f (p.2, x)‖ ≤ ε := by
    induction i using Algebra.adjoin_induction with
    | mem f i =>
      obtain ⟨a, rfl⟩ | ⟨j, rfl⟩ := i
      · refine ⟨⟨1, one_pos, fun y m _ => (norm_toC (u a y)).trans_le (s.le a y m)⟩, fun ε p => ?_⟩
        filter_upwards [t a (Metric.closedBall_mem_nhds _ p)] with p h x
        rwa [← toC_eq, ← toC_eq, ← map_sub, norm_toC, ← mem_closedBall_zero_iff]
      · exact ⟨⟨1, one_pos, fun _ _ x => ((x _).norm_apply_sub_one_lt _).le⟩, fun ε p => by simp [p.le]⟩
    | algebraMap c => exact ⟨⟨‖c‖ + 1, by positivity, by simp⟩, fun ε p => by simp [p.le]⟩
    | add f g _ _ a b =>
      obtain ⟨⟨⟨M, _, a⟩, h⟩, ⟨N, _, b⟩, k⟩ := And.intro a b
      refine ⟨⟨M + N, by positivity, fun y m x => norm_add_le_of_le (a y m x) (b y m x)⟩, fun ε p => ?_⟩
      filter_upwards [h ε p, k ε p] with p h k x; simpa [add_sub_add_comm] using add_le (h x) (k x)
    | mul f g _ _ a b =>
      obtain ⟨⟨⟨M, p, a⟩, h⟩, ⟨N, q, b⟩, k⟩ := And.intro a b
      refine ⟨⟨M * N, by positivity, fun y m x => norm_mul_le_of_le (a y m x) (b y m x)⟩, fun ε _ => ?_⟩
      filter_upwards [h (ε / N) (by positivity), k (ε / M) (by positivity), m] with y h k m x
      rw [show (f * g) (y.1, x) - (f * g) (y.2, x) = (f (y.1, x) - f (y.2, x)) * g (y.1, x) + (g (y.1, x) - g (y.2, x)) * f (y.2, x) by simp; ring]
      exact add_le (by grw [norm_mul, h x, b _ m.1, div_mul_cancel₀ _ q.ne']) (by grw [norm_mul, k x, a _ m.2, div_mul_cancel₀ _ p.ne'])
  obtain ⟨Z, F, e, r, r', a, b, -, -, -, H⟩ := h K
  filter_upwards [m, eventually_all.2 fun j => (k _ (a j).1).2 _ (p_rpow_pos (-(e j * K))), F.eventually_all.2 fun f m => (k f (b f m)).2 1 one_pos]
    with p m A B s o x i
  obtain ⟨i, j, k⟩ := ((H _ m.1).2 s o).1 i
  refine ((H _ m.2).2 s o).2 ⟨i, fun f m => by simpa using sub_le (j f m) (B f m x), fun j => ?_⟩
  simpa using sub_le (k j) ((A j x).trans (p_rpow_le.2 (by nlinarith [(a j).2, o.2])))

end SteinbergForms.Local
