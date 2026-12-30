import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.DigitSet
import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.Main
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Defs

noncomputable section

open Real NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Boxes
open scoped NNReal

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_dvd_gen_pow {x : B.Adic} (ne : x ≠ 0) : ∃ e : ℕ, x ∣ B.gen ^ e := by
  obtain ⟨_, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B.Adic
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne hπ
  exact ⟨e, he.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ B.not_isUnit_gen)) e)⟩

theorem exists_classes {Γ : Type} {f : Γ → Matrix ι ι B.Adic} {e : ℕ}
    (span : ∀ X : Matrix ι ι B.Adic, B.gen ^ e • X ∈ Submodule.span B.Adic (Set.range f)) :
    ∃ (b : ι × ι → Γ) (e : ℕ), (∀ X : Matrix ι ι B.Adic, ∃ c : ι × ι → B.Adic, ∑ j, c j • f (b j) = B.gen ^ e • X) ∧
      ∀ j l, (f (b j)).map (Ideal.Quotient.mk (.span {B.gen ^ (e + 1)})) = (f (b l)).map (Ideal.Quotient.mk _) → j = l := by
  classical
  choose c hc using fun j : ι × ι => Finsupp.mem_span_range_iff_exists_finsupp.1 (span (.single j.1 j.2 1))
  obtain ⟨b, ne⟩ : ∃ b : ι × ι → Γ, (Matrix.of fun j p => f (b j) p.1 p.2).det ≠ 0 := by
    by_contra! zero
    have h := (Matrix.detRowAlternating (n := ι × ι) (R := B.Adic)).toMultilinearMap.map_sum_finset
      (fun j g => c j g • fun p : ι × ι => f g p.1 p.2) fun j => (c j).support
    have eq : (fun j => ∑ g ∈ (c j).support, c j g • fun p : ι × ι => f g p.1 p.2) = Matrix.diagonal fun _ => B.gen ^ e := by
      funext j p
      simpa [Finsupp.sum, Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply, Prod.ext_iff] using congrFun₂ (hc j) p.1 p.2
    have h' := h.trans (Finset.sum_eq_zero fun b _ => (MultilinearMap.map_smul_univ ..).trans (smul_eq_zero_of_right _ (zero b)))
    have : (Matrix.diagonal fun _ : ι × ι => B.gen ^ e).det = 0 := eq ▸ h'
    simp [B.gen_ne_zero] at this
  set A : Matrix (ι × ι) (ι × ι) B.Adic := .of fun j p => f (b j) p.1 p.2
  obtain ⟨e, u, hu⟩ := exists_dvd_gen_pow ne
  refine ⟨b, e, fun X => ⟨Matrix.vecMul (fun p => u * X p.1 p.2) A.adjugate, ?_⟩, fun j l eq => by_contra fun ne => ?_⟩
  · ext j l
    have := congrFun (Matrix.vecMul_vecMul (fun p => u * X p.1 p.2) A.adjugate A) (j, l)
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at this
    rw [Matrix.sum_apply]
    exact this.trans (by simp [hu, mul_assoc])
  · have : Ideal.Quotient.mk (.span {B.gen ^ (e + 1)}) A.det = 0 :=
      (RingHom.map_det ..).trans (Matrix.det_zero_of_row_eq ne (funext fun p => congrFun₂ eq p.1 p.2))
    have := (pow_dvd_pow_iff B.gen_ne_zero B.not_isUnit_gen).1 (((Ideal.Quotient.eq_zero_iff_dvd ..).1 this).trans ⟨u, hu⟩)
    omega

variable (T B ι) in
structure Rep where
  sub : Subgroup Gal(Ω/ℚ)
  adic : Gal(Ω/ℚ) → Matrix ι ι B.Adic
  adic_one : adic 1 = 1
  adic_mul : ∀ {a b}, a ∈ sub → b ∈ sub → adic (a * b) = adic a * adic b
  span : ∃ e : ℕ, ∀ X : Matrix ι ι B.Adic, B.gen ^ e • X ∈ Submodule.span B.Adic (Set.range fun g : sub => adic g)
  level : ℕ → Level Ω
  antitone : Antitone level
  of_mem : ∀ {n g}, g ∈ level n → g ∈ sub ∧ ∀ j l, B.gen ^ n ∣ (adic g - 1) j l
  β : ℝ
  real : K → Matrix ι ι ℂ
  real_one : real 1 = 1
  real_mul : ∀ {a b}, T.gal a ∈ sub → T.gal b ∈ sub → real (a * b) = real a * real b
  norm_le : ∀ {a}, T.gal a ∈ sub → ∀ j l, ‖real a j l‖ ≤ 1
  lipschitz : ∃ C, ∀ a j l, ‖(real a - 1) j l‖ ≤ C * T.lieDist a 1

theorem mat_ext {R : Type} {a b : Mat ι R} (h : a.map Prod.fst = b.map Prod.fst) (k : a.map Prod.snd = b.map Prod.snd) : a = b :=
  Matrix.ext fun j l => Prod.ext (congrFun₂ h j l) (congrFun₂ k j l)

namespace Rep

variable (V : Rep T B ι) (n : ℕ) {g g' : Pt K}

def matrix (g : Pt K) : Mat ι (Res B n) :=
  .of fun j l => (Ideal.Quotient.mk _ (V.adic (T.gal g.sheet) j l), (exp (V.β * g.u) : ℝ) * V.real g.sheet j l)

theorem matrix_fst (g) : (V.matrix n g).map Prod.fst = (V.adic (T.gal g.sheet)).map (Ideal.Quotient.mk _) := rfl

theorem matrix_snd (g) : (V.matrix n g).map Prod.snd = ((exp (V.β * g.u) : ℝ) : ℂ) • V.real g.sheet := rfl

@[simp] theorem matrix_one : V.matrix n 1 = 1 := mat_ext (by simp [matrix_fst, V.adic_one]) (by simp [matrix_snd, V.real_one])

theorem matrix_mul (h : T.gal g.sheet ∈ V.sub) (k : T.gal g'.sheet ∈ V.sub) : V.matrix n (g * g') = V.matrix n g * V.matrix n g' :=
  mat_ext (by simp [map_fst_mul, matrix_fst, V.adic_mul h k])
    (by simp [map_snd_mul, matrix_snd, V.real_mul h k, mul_add, exp_add, smul_smul, mul_comm])

theorem trace_matrix (g) : (V.matrix n g).trace =
    (Ideal.Quotient.mk _ (V.adic (T.gal g.sheet)).trace, (exp (V.β * g.u) : ℝ) * (V.real g.sheet).trace) := by
  ext <;> simp [Matrix.trace, matrix, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]

variable {n}

theorem map_eq_one {γ} (h : γ ∈ V.level n) : (V.adic γ).map (Ideal.Quotient.mk (.span {B.gen ^ n})) = 1 :=
  (Matrix.ext fun j l => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((V.of_mem h).2 j l))).trans
    (Ideal.Quotient.mk (.span {B.gen ^ n})).mapMatrix.map_one

theorem _root_.FontaineMazurTheory.Local.Lattice.of_len_lt {N : Level Ω} {M : ℝ≥0} (h : (T.gauge N M).len g < 1) :
    T.gal g.sheet ∈ N ∧ (1 + M) * |g.u| ≤ 1 ∧ M * T.lieDist g.sheet 1 ≤ 1 := by
  have a : 0 ≤ (1 + M) * |g.u| := by positivity
  have b := mul_nonneg M.coe_nonneg (T.lieDist_nonneg g.sheet 1)
  rw [Tower.gauge_len] at h
  split_ifs at h with mem
  · exact ⟨mem, by linarith, by linarith⟩
  · linarith

theorem exists_near : ∃ C : ℝ, ∀ {n} {g : Pt K} {M : ℝ≥0}, T.gal g.sheet ∈ V.sub → (1 + M) * |g.u| ≤ 1 →
    M * T.lieDist g.sheet 1 ≤ 1 → ∀ j l, (1 + M) * ‖((V.matrix n g - 1) j l).2‖ ≤ C := by
  obtain ⟨C, hC⟩ := V.lipschitz
  refine ⟨|V.β| * exp |V.β| + (2 + |C|), fun {n g M} mem hu hd j l => ?_⟩
  have one : |g.u| ≤ 1 := by nlinarith [abs_nonneg g.u, M.coe_nonneg]
  have a : ‖Complex.exp (V.β * g.u) - 1‖ ≤ |V.β| * |g.u| * exp (|V.β| * |g.u|) := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (V.β * g.u) 1
  have b : ‖(V.real g.sheet - 1) j l‖ ≤ 1 + 1 :=
    norm_sub_le_of_le (V.norm_le mem j l) (show ‖(1 : Matrix ι ι ℂ) j l‖ ≤ 1 by rw [Matrix.one_apply]; split_ifs <;> simp)
  have pos := T.lieDist_nonneg g.sheet 1
  have c : M * ‖(V.real g.sheet - 1) j l‖ ≤ |C| := by
    grw [(hC ..).trans (mul_le_mul_of_nonneg_right (le_abs_self C) pos), mul_left_comm, hd, mul_one]
  have d : (1 + M) * (|V.β| * |g.u| * exp (|V.β| * |g.u|)) ≤ |V.β| * exp |V.β| := by
    grw [mul_comm |V.β|, ← mul_assoc, ← mul_assoc, hu, one]; simp
  rw [show ((V.matrix n g - 1) j l).2 = (Complex.exp (V.β * g.u) - 1) * V.real g.sheet j l + (V.real g.sheet - 1) j l by
    by_cases h : j = l <;> simp [matrix, h, sub_mul]]
  grw [norm_add_le, norm_mul, V.norm_le mem, a]
  linarith

variable [Registers G]

theorem exists_setting [Nonempty ι] : ∃ (Q : Classes K ι) (e C C' : ℕ), (∀ k, k ∈ Q.sub ↔ T.gal k ∈ V.sub) ∧
    ∀ (n M : ℕ) [NeZero M] {N : Level Ω} {M' : ℝ≥0}, N ≤ V.level (n + e) → (M : ℝ) ≤ 1 + M' →
    ∀ {𝒞 : T.Curves G (T.gauge N M')} {L : ℝ}, 𝒞.BoundedBy L → log (Nat.card (Reg ι (Res B n) M)) ≤ L →
    ∀ bad, 𝒞.bad ⊆ bad → (∀ p ∈ bad, (p : ℝ) ≤ L) → ∀ far ≥ C * log L + C',
    ∃ X : Setting T.toSites G Q (Res B n) M, X.ρ = V.matrix n ∧ X.gauge = T.gauge N M' ∧ X.bad = bad ∧ X.far = far ∧
      ∀ kind κ y, ∀ L' ≥ L, T.IsRegular (T.gauge N M') L'⁻¹ (L' ^ C) fun x => Registers.Point.filt (X.eta kind κ x y) := by
  obtain ⟨_, span⟩ := V.span
  obtain ⟨b, e, spans, distinct⟩ := exists_classes span
  choose base hb using fun j => T.surjective_gal (b j)
  let Q : Classes K ι :=
    { sub := V.sub.comap T.gal, coarse := (V.level (e + 1)).toSubgroup.comap T.gal, base, exponent := ⌈|V.β|⌉₊
      le _ h := (V.of_mem h).1
      conj_mem k h g _ := Subgroup.Normal.conj_mem' inferInstance k h g
      base_mem j := by simp [hb] }
  obtain ⟨C, hC⟩ := exists_scheme T Q (N := V.level (e + 1)) (fun _ => Iff.rfl) fun j l h => distinct j l <| by
    have h : (b j : Gal(Ω/ℚ))⁻¹ * b l ∈ V.level (e + 1) := by rw [← hb, ← hb, ← map_inv, ← map_mul]; exact h
    rw [← mul_inv_cancel_left (b j : Gal(Ω/ℚ)) (b l), V.adic_mul (b j).2 (V.of_mem h).1, Matrix.map_mul, V.map_eq_one h, mul_one]
  obtain ⟨C₁, near⟩ := V.exists_near
  obtain ⟨C', hC'⟩ := exists_nat_ge (max C₁ (e * B.unit))
  refine ⟨Q, e + 1, C, C', fun _ => Iff.rfl, fun n M _ N M' le hM 𝒞 L bounded card bad sub small far hf => ?_⟩
  have pos : 0 ≤ C * log L := mul_nonneg C.cast_nonneg (log_nonneg (by linarith [bounded.two_le]))
  have pos' := C'.cast_nonneg (α := ℝ)
  rw [max_le_iff] at hC'
  obtain ⟨X, gauge, rfl, rfl, regular⟩ := hC bounded (fun x h => V.antitone (Nat.le_add_left ..) (le (of_len_lt h).1)) _ card bad sub small
    far (by linarith)
  refine ⟨{
    toScheme := X, ρ := V.matrix n, map_one := V.matrix_one n, map_mul := V.matrix_mul n
    ϖ := Ideal.Quotient.mk _ B.gen, nil := ⟨n, by rw [← map_pow, Ideal.Quotient.mk_singleton_self]⟩, d := Ideal.Quotient.mk _ (B.gen ^ e)
    norm_le := fun {g} h j l => ?_, near_one := fun {g} h => ?_, index_le := ?_, spans := fun m => ?_, coarse_eq := fun {g} h => ?_ },
    rfl, gauge, rfl, rfl, regular⟩
  · refine (norm_mul_le_of_le (Complex.norm_of_nonneg (exp_pos _).le).le (V.norm_le h j l)).trans ?_
    have : V.β * g.u ≤ ⌈|V.β|⌉₊ * |g.u| := by grw [← Nat.le_ceil, ← abs_mul, ← le_abs_self]
    rw [mul_one, exp_le_exp]
    exact this.trans (le_add_of_nonneg_left (by linarith))
  · obtain ⟨mem, hu, hd⟩ := of_len_lt (gauge ▸ h)
    have mem := V.antitone (Nat.le_add_right ..) (le mem)
    refine ⟨(V.of_mem mem).1, fun j l => ⟨sub_eq_zero.2 ((congrFun₂ (V.map_eq_one mem) j l).trans (apply_ite Prod.fst (j = l) (1 : Res B n × ℂ) 0).symm), ?_⟩⟩
    grw [hM, near (V.of_mem mem).1 hu hd, ← add_one_le_exp]
    linarith
  · refine le_trans ?_ (show e * B.unit ≤ _ by linarith)
    rw [← log_card_res, ← power_eq]
    exact Scale.log_natCast_mono (Nat.card_le_card_of_surjective _
      (Ideal.quotientMap_surjective (H := Ideal.le_comap_map) Ideal.Quotient.mk_surjective))
  · choose Y hY using fun j l => Ideal.Quotient.mk_surjective (m j l)
    obtain ⟨c, hc⟩ := spans (.of Y)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => Ideal.Quotient.mk _ (c j), Matrix.ext fun j l => ?_⟩
    simpa [Matrix.sum_apply, matrix_fst, Q, hb, hY] using congrArg (Ideal.Quotient.mk (.span {B.gen ^ n})) (congrFun₂ hc j l)
  · choose Y hY using (V.of_mem h).2
    refine ⟨.of fun j l => Ideal.Quotient.mk _ (Y j l), Matrix.ext fun j l => ?_⟩
    have := congrArg (Ideal.Quotient.mk (.span {B.gen ^ n})) (eq_add_of_sub_eq' (hY j l))
    simpa [matrix, pow_succ', Matrix.one_apply, apply_ite (Ideal.Quotient.mk _)] using this

def HasTraces (σ : InfinitePlace B.E) (bad : Finset ℕ) (b : ℕ) (real : Prop) : Prop :=
  ∃ C : ℝ, ∀ v, (T.prime v).Prime → T.prime v ∉ bad → ∀ κ : K, T.gal (κ⁻¹ * T.sheet v * κ) ∈ V.sub → ∃ a : 𝓞 B.E,
    (V.adic (T.gal (κ⁻¹ * T.sheet v * κ))).trace * T.prime v ^ b = algebraMap _ _ a ∧
    ‖B.emb a‖ ≤ C * exp ((V.β + b) * log (T.prime v)) ∧
    (real → (exp (V.β * log (T.prime v)) : ℝ) * (V.real (κ⁻¹ * T.sheet v * κ)).trace * T.prime v ^ b = B.emb a σ)

variable {V} in
theorem HasTraces.tracesMap {σ bad b real} (h : V.HasTraces σ bad b real) {I : Type} {S : Scale I} {Q : Classes K ι} {n M : I → ℕ}
    [∀ i, NeZero (M i)] {X : ∀ i, Setting T.toSites G Q (Res B (n i)) (M i)} (hQ : ∀ k ∈ Q.sub, T.gal k ∈ V.sub)
    (hρ : ∀ i, (X i).ρ = V.matrix (n i)) (sub : ∀ i, bad ⊆ (X i).bad) {q : I → ℝ} {r r' : I → InfinitePlace B.E → ℝ}
    (hq : S.Small fun i => b * q i) (hr : ∀ w, S.Small fun i => r i w + V.β * q i - r' i w)
    (exact : ∀ i, M i ≠ 1 → real ∧ r' i σ = r i σ + V.β * q i) :
    TracesMap S X q (fun i => digitSet B σ (n i) (M i) (r i)) fun i => digitSet B σ (n i) (M i) (r' i) := by
  intro J S' p hp v x g good eq mem small
  obtain ⟨C, h⟩ := h
  have hu j : log (T.prime (v j)) = (g j).u + q (p j) := by simp [eq, Sites.frob]; ring
  have hs j : (x j).sheet⁻¹ * T.sheet (v j) * (x j).sheet = (g j).sheet := by simp [eq, Sites.frob]
  choose a adic le re using fun j => h (v j) (good j).1 (fun m => (good j).2 (sub _ m)) (x j).sheet (hs j ▸ hQ _ (mem j))
  simp only [hs, hu] at adic le re
  have any (c : ℝ) : S'.Small fun j => c * (g j).u := (small.const_mul |c|).mono fun j => by grw [← abs_mul, ← le_abs_self]
  choose e he pos le' using fun w => (hp (hr w)).exists_nonneg
  refine maps_digitSet σ (a := a) (d := fun j => T.prime (v j) ^ b) (fun j => pow_pos (good j).1.pos _)
    ⟨_, (any b).add (hp hq), fun j => ?_⟩ (sized_of_small ((((S'.small_const C).add (any (V.β + b))).add (hp hq)).add
      (Scale.small_sum (s := .univ) fun w _ => he w)) fun j _ w => ?_) (fun j => ?_) fun j ne => ?_
  · simp only [← mul_add, ← hu, exp_nat_mul, exp_log (Nat.cast_pos.2 (good j).1.pos), Nat.cast_pow, le_refl]
  · refine ((norm_le_pi_norm _ w).trans (le j)).trans ((mul_le_mul_of_nonneg_right (show C ≤ exp C by linarith [add_one_le_exp C]) (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    linarith [le' w j, Finset.single_le_sum (fun w _ => pos w j) (Finset.mem_univ w)]
  · rw [hρ, trace_matrix, residue, RingHom.comp_apply, ← adic]; simp
  · rw [hρ, trace_matrix, ← re j (exact _ ne).1, (exact _ ne).2]
    simp [mul_add, exp_add, exp_neg]; field_simp

end Rep

end FontaineMazurTheory.Local.Lattice
