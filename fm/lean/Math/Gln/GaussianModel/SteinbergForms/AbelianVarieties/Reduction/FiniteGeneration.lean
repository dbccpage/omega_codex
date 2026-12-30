import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.BasePointFree

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open Filter IsLocalRing Submodule
open scoped Pointwise

instance isAlgClosed_residue {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun p m i => by
  obtain ⟨P, rfl, d, k⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective (residue O) residue_surjective p) m
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K P (d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨P, k, e⟩ : IsIntegral O x)
  rw [Polynomial.aeval_algebraMap_eq_zero_iff, Polynomial.coe_aeval_eq_eval] at e
  exact ⟨residue O y, by simp [e]⟩

theorem rel_pow {C M N : Type*} [AddMonoid C] [Monoid M] [Monoid N] {R : C → M → N → Prop} (one : R 0 1 1)
    (mul : ∀ {a b c x y z}, R a b c → R x y z → R (a + x) (b * y) (c * z)) {a b c} (h : R a b c) (n : ℕ) : R (n • a) (b ^ n) (c ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [succ_nsmul, pow_succ] using mul ih h

theorem rel_prod {C M N ρ : Type*} [AddCommMonoid C] [CommMonoid M] [CommMonoid N] {R : C → M → N → Prop} (one : R 0 1 1)
    (mul : ∀ {a b c x y z}, R a b c → R x y z → R (a + x) (b * y) (c * z)) {a b c : ρ → _} (h : ∀ i, R (a i) (b i) (c i)) (k : ρ → ℕ) (s : Finset ρ) :
    R (∑ i ∈ s, k i • a i) (∏ i ∈ s, b i ^ k i) (∏ i ∈ s, c i ^ k i) := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih => simpa using mul (rel_pow one mul (h i) (k i)) ih

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V} {f g θ : Fn ι} {q : ℕ}
  {O : ValuationSubring ℂ}

theorem ample_sum {ρ : Type} [Fintype ρ] {H : ρ → Matrix ι ι ℂ} (h : ∀ i, A.Ample Λ (H i)) {k : ρ → ℕ} {j} (p : k j ≠ 0) : A.Ample Λ (∑ i, k i • H i) := by
  rw [← Finset.sum_filter_of_ne (p := (k · ≠ 0)) fun i _ n e => n (by rw [e, zero_nsmul])]
  exact Finset.sum_induction_nonempty _ _ (fun _ _ => .add) ⟨j, by simpa⟩ fun i m => (h i).nsmul (Nat.pos_of_ne_zero (by simpa using m))

open Classical in
variable (O) in
def res (x : ℂ) : ResidueField O := if h : x ∈ O then residue O ⟨x, h⟩ else 0

@[simp] theorem res_coe (x : O) : res O x = residue O x := by simp [res]
@[simp] theorem res_zero : res O 0 = 0 := (res_coe 0).trans (map_zero _)
@[simp] theorem res_one : res O 1 = 1 := (res_coe 1).trans (map_one _)
theorem res_add {x y} (a : x ∈ O) (b : y ∈ O) : res O (x + y) = res O x + res O y := by simp only [res, a, b, add_mem a b, ↓reduceDIte, ← map_add]; rfl
theorem res_mul {x y} (a : x ∈ O) (b : y ∈ O) : res O (x * y) = res O x * res O y := by simp only [res, a, b, mul_mem a b, ↓reduceDIte, ← map_mul]; rfl

theorem res_ne_zero {x} : res O x ≠ 0 ↔ O.valuation x = 1 := by
  by_cases h : x ∈ O
  · simp [res, h, O.valuation_eq_one_iff]
  · simpa [res, h] using fun e => h (O.mem_of_valuation_le_one _ e.le)

variable (A H O) in
@[irreducible] def red (f : Fn ι) (a : V) : ResidueField O := res O (val A H f a)

theorem red_apply (a) : red A H O f a = res O (val A H f a) := by rw [red]
@[simp] theorem red_zero : red A H O 0 = 0 := by ext; simp [red]
@[simp] theorem red_one : red A 0 O 1 = 1 := by ext; simp [red]
theorem red_add (a : f ∈ bdd A H O) (b : g ∈ bdd A H O) : red A H O (f + g) = red A H O f + red A H O g := by ext x; simp [red, res_add (a x) (b x)]
theorem red_mul (a : f ∈ bdd A H O) (b : g ∈ bdd A H' O) : red A (H + H') O (f * g) = red A H O f * red A H' O g := by
  ext x; simp [red, val_mul, res_mul (a x) (b x)]
theorem red_smul' {c : ℂ} (m : c ∈ O) (a : f ∈ bdd A H O) : red A H O (c • f) = res O c • red A H O f := by ext x; simp [red, res_mul m (a x)]
theorem red_smul (c : O) (a : f ∈ bdd A H O) : red A H O (c • f) = residue O c • red A H O f := res_coe c ▸ red_smul' c.2 a

theorem red_pow (a : f ∈ bdd A H O) (n : ℕ) : f ^ n ∈ bdd A (n • H) O ∧ red A (n • H) O (f ^ n) = red A H O f ^ n :=
  rel_pow (R := fun H f u => f ∈ bdd A H O ∧ red A H O f = u) ⟨fun _ => by simp, red_one⟩
    (fun a b => ⟨mul_mem_bdd a.1 b.1, by rw [red_mul a.1 b.1, a.2, b.2]⟩) ⟨a, rfl⟩ n

variable {Ω : Type} [Field Ω] [Algebra (ResidueField O) Ω] {π : (V → ResidueField O) →ₐ[ResidueField O] Ω} {U U' : Submodule O (Fn ι)}
  {S S' : Submodule (ResidueField O) Ω}

theorem red_mem {s : Set (Fn ι)} (b : s ⊆ bdd A H O) (h : ∀ f ∈ s, π (red A H O f) ∈ S) (m : f ∈ span O s) : π (red A H O f) ∈ S := by
  induction m using span_induction with
  | mem _ m => exact h _ m
  | zero => simp
  | add _ _ i j x y => rw [red_add (span_le.2 b i) (span_le.2 b j), map_add]; exact add_mem x y
  | smul c _ i x => rw [red_smul c (span_le.2 b i), map_smul]; exact S.smul_mem _ x

variable (A H π U S) in
structure Red : Prop where
  le : U ≤ bdd A H O
  eq : S = span _ ((fun f => π (red A H O f)) '' U)

namespace Red

theorem of_span {s : Set (Fn ι)} (b : s ⊆ bdd A H O) : Red A H π (span O s) (span _ ((fun f => π (red A H O f)) '' s)) :=
  ⟨span_le.2 b, (span_mono (Set.image_mono subset_span)).antisymm (span_le.2 (Set.image_subset_iff.2 fun _ => red_mem b fun f m => subset_span ⟨f, m, rfl⟩))⟩

theorem mem (r : Red A H π U S) (m : f ∈ U) : π (red A H O f) ∈ S := r.2.ge (subset_span ⟨f, m, rfl⟩)

theorem lift (r : Red A H π U S) {x} (m : x ∈ S) : ∃ f ∈ U, π (red A H O f) = x := by
  replace m := r.2.le m
  induction m using span_induction with
  | mem _ m => exact m
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ x y => exact let ⟨f, i, x⟩ := x; let ⟨g, j, y⟩ := y; ⟨_, add_mem i j, by rw [red_add (r.1 i) (r.1 j), map_add, x, y]⟩
  | smul c _ _ x =>
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact let ⟨f, i, x⟩ := x; ⟨_, U.smul_mem c i, by rw [red_smul c (r.1 i), map_smul, x]⟩

theorem single (b : f ∈ bdd A H O) : Red A H π (O ∙ f) (ResidueField O ∙ π (red A H O f)) := by simpa using of_span (π := π) (Set.singleton_subset_iff.2 b)

theorem one : Red A 0 π 1 1 := by simpa [one_eq_span] using single (A := A) (π := π) (H := 0) (f := 1) fun _ => by simp

theorem mul (a : Red A H π U S) (b : Red A H' π U' S') : Red A (H + H') π (U * U') (S * S') := by
  rw [a.2, b.2, span_mul_span, mul_eq_span_mul_set]
  convert of_span (π := π) (s := (U : Set (Fn ι)) * (U' : Set (Fn ι))) (Set.mul_subset_iff.2 fun _ i _ j => mul_mem_bdd (a.1 i) (b.1 j)) using 2
  rw [← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left, Set.image2_image_right]
  exact Set.image2_congr fun f i g j => by rw [red_mul (a.1 i) (b.1 j), map_mul]

theorem sup (a : Red A H π U S) (b : Red A H π U' S') : Red A H π (U ⊔ U') (S ⊔ S') := by
  simpa [Set.image_union, span_union, ← a.2, ← b.2] using of_span (π := π) (Set.union_subset a.1 b.1)

theorem depends (a : Red A H π U S) (b : f ∈ bdd A H O) (d : Depends U f) : Depends S (π (red A H O f)) := d.imp fun n m => by
  have := (a.mul (rel_pow (R := fun H => Red A H π) one mul (a.sup (single b)) n)).mem m
  rwa [← succ_nsmul', (red_pow b _).2, map_pow] at this

end Red

variable (A q π) in
def IsGeneric : Prop := ∀ u, (∀ᶠ a in generic A q O, u a ≠ 0) → π u ≠ 0

namespace Good
variable (G : Good A q O)
include G

theorem exists_isGeneric : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (ResidueField O) Ω) (π : (V → ResidueField O) →ₐ[ResidueField O] Ω), IsGeneric A q π := by
  have := G.neBot
  obtain ⟨I, _, l⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (Filter.Germ.coeRingHom (R := ResidueField O) (generic A q O)))
  let := Ideal.Quotient.field I
  refine ⟨_ ⧸ I, this, inferInstance, Ideal.Quotient.mkₐ _ I, fun u h => left_ne_zero_of_mul_eq_one (b := Ideal.Quotient.mk I u⁻¹) ?_⟩
  exact Ideal.Quotient.eq.2 (l (Filter.Germ.coe_eq.2 (h.mono fun a n => by simp [n])))

theorem exists_norm_one (s : Sec A H f) (n : f ≠ 0) : ∃ c : ℂ, nrm A q O H (c • f) = 1 := by
  obtain ⟨c, e⟩ := O.valuation_surjective (nrm A q O H f)⁻¹
  exact ⟨c, by rw [G.nrm_smul s, e, inv_mul_cancel₀ (G.nrm_ne_zero s n)]⟩

theorem exists_integralSection_norm_eq_one [Λ.IsLattice ℚ] (p : Pos A H) (d : A.Divisible Λ H 2) : ∃ f ∈ integralSections A H Λ O, nrm A q O H f = 1 := by
  obtain ⟨f, m, n⟩ := Torus.exists_theta_ne p.1 d 0
  have s : Sec A H f := ⟨p, Λ, ‹_›, m⟩
  obtain ⟨c, e⟩ := G.exists_norm_one s fun e => n (congrFun e 0)
  exact ⟨_, ⟨(A.theta Λ H).smul_mem c m, (G.nrm_le_one (s.smul c)).1 e.le⟩, e⟩

theorem mem_smul_span_integralSections [Λ.IsLattice ℚ] (am : A.Ample Λ H) : ∃ t : Finset (Fn ι), ↑t ⊆ (integralSections A H Λ O : Set (Fn ι)) ∧
    ∀ (I : Ideal O) f (m : f ∈ integralSections A H Λ O), (∀ a, ⟨_, m.2 a⟩ ∈ I) → f ∈ I • Submodule.span O (t : Set (Fn ι)) := by
  classical
  obtain ⟨r, b, a, e, int⟩ := G.exists_basis am
  refine ⟨.image (fun i => (b i).1) .univ, by simpa [Set.range_subset_iff] using int, fun I f m h => ?_⟩
  rw [eq_sum e m.1]
  exact sum_mem fun i _ => smul_mem_smul (h (a i)) (subset_span (by simp))

theorem fg_integralSections [Λ.IsLattice ℚ] (am : A.Ample Λ H) : (integralSections A H Λ O).FG :=
  let ⟨t, l, h⟩ := G.mem_smul_span_integralSections am; ⟨t, (span_le.2 l).antisymm fun f m => by simpa using h ⊤ f m⟩

theorem exists_field (π : (V → ResidueField O) →ₐ[ResidueField O] Ω) (p : Pos A H) (l : Λ.IsLattice ℚ) :
    ∃ E : IntermediateField (ResidueField O) Ω, E.FG ∧ ∀ f ∈ integralSections A H Λ O, π (red A H O f) ∈ E := by
  obtain ⟨L, le, _, am⟩ := p.2.exists_lattice p.1 Λ
  obtain ⟨t, e⟩ := G.fg_integralSections am
  exact ⟨.adjoin _ ((fun f => π (red A H O f)) '' t), IntermediateField.fg_adjoin_of_finite (Set.toFinite _), fun f m =>
    red_mem (S := (IntermediateField.adjoin _ _).toSubmodule) (s := t) (fun g i => (e.le (subset_span i)).2)
      (fun g i => IntermediateField.subset_adjoin _ _ ⟨g, i, rfl⟩) (e.ge ⟨Torus.theta_mono le m.1, m.2⟩)⟩

omit G in
theorem _root_.SteinbergForms.Abelian.Reduction.IsGeneric.ne_zero (gen : IsGeneric A q π) (s : Sec A H f) (e : nrm A q O H f = 1) : π (red A H O f) ≠ 0 :=
  gen _ (s.eventually.mono fun a h => by rw [red_apply, res_ne_zero, h, e])

theorem exists_isPrincipalTheta_norm_eq_one (P : IsPrincipalTheta A H Λ θ) : ∃ θ, IsPrincipalTheta A H Λ θ ∧ nrm A q O H θ = 1 := by
  obtain ⟨c, one⟩ := G.exists_norm_one P.sec P.ne_zero
  exact ⟨_, ⟨P.sec.smul c, smul_ne_zero (fun e => by rw [G.nrm_smul P.sec] at one; simp [e] at one) P.ne_zero, P.lattice, P.mem_iff,
    fun l i => (P.signs l i).imp fun d h => ⟨h.1, by rw [map_smul, h.2, smul_comm]⟩⟩, one⟩

theorem mem_orbit_of_le (P : IsPrincipalTheta A H Λ θ) {k : ℕ} (u : O.valuation k = 1) (s : Sec A (k ^ 2 • H) f) (t : Sec A (k ^ 2 • H) g) (a : Signs A (k ^ 2 • H) Λ f)
    (b : Signs A (k ^ 2 • H) Λ g) (l : nrm A q O (k ^ 2 • H) f ≤ nrm A q O (k ^ 2 • H) g) : f ∈ orbit A (k ^ 2 • H) (divide Λ (k ^ 2 * 2 : ℕ)) O g := by
  have z : (k : ℚ) ≠ 0 := fun z => by simp [Nat.cast_eq_zero.1 z] at u
  have Q := sq_smul k H ▸ P.sec.dilate z
  obtain ⟨c, x, hx, x₁, x₂⟩ := P.exists_dilate u s a
  obtain ⟨d, y, hy, y₁, y₂⟩ := P.exists_dilate u t b
  have le := (G.nrm_orbit s ((Q.tr x).smul c) x₂).trans (l.trans (G.nrm_orbit ((Q.tr y).smul d) t y₁))
  simp only [G.nrm_smul (Q.tr _), G.nrm_tr Q] at le
  replace le := le_of_mul_le_mul_right le (zero_lt_iff.2 (G.nrm_ne_zero Q (dilate_ne_zero z P.ne_zero)))
  have mem {z} {n : ℕ} : z ∈ divide Λ n ↔ n • z ∈ Λ := by rw [mem_divide, Nat.cast_smul_eq_nsmul]
  have big : divide Λ (k ^ 2 : ℕ) ≤ divide Λ (k ^ 2 * 2 : ℕ) := fun z h => mem.2 (by rw [mul_nsmul]; exact nsmul_mem (mem.1 h) 2)
  exact s.1.orbit_le (orbit_mono big y₂) (s.1.orbit_le (s.1.smul_tr_mem (sub_mem (mem.2 hx) (mem.2 hy)) le) (orbit_mono big x₁))

theorem exists_fg_field_containing_reductions (gen : IsGeneric A q π) (P : IsPrincipalTheta A H Λ θ) (one : nrm A q O H θ = 1) : ∃ E : IntermediateField (ResidueField O) Ω, E.FG ∧
    ∀ (j : ℕ) K f, K = (q ^ j) ^ 2 • H → Sec A K f → Signs A K Λ f → f ∈ bdd A K O → π (red A K O f) ∈ E := by
  have p := P.sec.1
  have l := isLattice_divide P.lattice (r := 2⁻¹) (by simp)
  obtain ⟨E, fg, a⟩ := G.exists_field π p l
  obtain ⟨E', fg', b⟩ := G.exists_field π ((p.add p).add p) l
  have m := P.signs.mem P.sec
  have i := p.tr_mem_bdd ((G.nrm_le_one P.sec).1 one.le)
  let e (x) := π (red A H O (tr A H x θ))
  have ne (x) : e x ≠ 0 := gen.ne_zero (P.sec.tr x) ((G.nrm_tr P.sec x).trans one)
  have three (x y) : e x * e y * e (-(x + y)) ∈ E ⊔ E' := le_sup_right (a := E) <| by
    have := b _ ⟨cube_mem p m m m x y, mul_mem_bdd (mul_mem_bdd (i _) (i _)) (i _)⟩
    rwa [red_mul (mul_mem_bdd (i _) (i _)) (i _), red_mul (i _) (i _), map_mul, map_mul] at this
  have half {x} (h : 2 • x ∈ Λ) : e x ∈ E ⊔ E' := le_sup_left (b := E') <| a _ ⟨Torus.shift_mem_theta p.2.1 m fun y k => by
    simpa [form_nsmul, form_smul'] using (P.mem_iff _).1 h _ (mem_divide.1 k), i x⟩
  have pow (x) (n : ℕ) : e x ^ n * e (-(n • x)) ∈ E ⊔ E' := by
    induction n with
    | zero => simpa using half (x := 0) (by simp)
    | succ n ih =>
      convert div_mem (mul_mem (mul_mem ih (three (n • x) x)) (half (x := 0) (by simp))) (three (n • x) 0) using 1
      rw [succ_nsmul, add_zero, eq_div_iff (by simp [ne])]; ring
  refine ⟨_, IntermediateField.fg_sup fg fg', ?_⟩
  rintro j _ f rfl s sg int
  have u : O.valuation (q ^ j : ℕ) = 1 := by simp [G.valuation_eq]
  have pos : 0 < q ^ j := pow_pos G.prime.pos j
  generalize q ^ j = k at *
  have mem {z} {n : ℕ} : z ∈ divide Λ n ↔ n • z ∈ Λ := by rw [mem_divide, Nat.cast_smul_eq_nsmul]
  refine red_mem (S := (E ⊔ E').toSubmodule) (Set.image_subset_iff.2 fun z _ => ?_) (Set.forall_mem_image.2 fun z h => ?_)
    (G.mem_orbit_of_le P u s (P.sec.pow (pow_pos pos 2)) sg (P.signs.pow _) (by rwa [G.nrm_pow P.sec (pow_pos pos 2), one, one_pow, G.nrm_le_one s]))
  · rw [Set.mem_preimage, tr_pow]; exact (red_pow (i z) _).1
  rw [tr_pow, (red_pow (i z) _).2, map_pow]
  exact (mul_div_cancel_right₀ (e z ^ k ^ 2) (ne _) ▸ div_mem (pow z (k ^ 2)) (half (x := -(k ^ 2 • z)) (by simpa [mul_nsmul] using mem.1 h)) : e z ^ k ^ 2 ∈ E ⊔ E')

variable [Λ.IsLattice ℚ]

theorem ratio_field (gen : IsGeneric A q π) (am : A.Ample Λ H') : ∃ E : IntermediateField (ResidueField O) Ω, E.FG ∧
    ∀ H, A.Ample Λ H → ∀ f ∈ integralSections A H Λ O, ∀ g ∈ integralSections A H Λ O, π (red A H O f) / π (red A H O g) ∈ E := by
  obtain ⟨n, K, L, θ, rfl, le, P⟩ := (Pos.of am).exists_smul_isPrincipalTheta Λ
  obtain ⟨θ, P, one⟩ := G.exists_isPrincipalTheta_norm_eq_one P
  have ne := gen.ne_zero P.sec one
  refine (G.exists_fg_field_containing_reductions gen P one).imp fun E h => ⟨h.1, fun H a f i g i' => ?_⟩
  obtain ⟨r, b⟩ := (am.eventually_sub a.1.1 a.2).exists
  obtain ⟨u, m, e⟩ := G.exists_integralSection_norm_eq_one (.of b) b.even
  obtain ⟨j, k, p, sum⟩ := G.exists_square (r * n)
  obtain ⟨t, pow⟩ := red_pow ((G.nrm_le_one P.sec).1 one.le) k
  have key {f} (i : f ∈ integralSections A H Λ O) : π (red A H O f) * (π (red A (r • n • K - H) O u) * π (red A K O θ) ^ k) ∈ E := by
    have x := mul_mem_integralSections i m
    have := h.2 j _ _ (by rw [← sum, add_sub_cancel, add_nsmul, mul_nsmul']) ((Sec.of (a.add b) x.1).mul (P.sec.pow p))
      ((Signs.of (Torus.theta_mono le x.1)).mul (P.signs.pow k)) (mul_mem_bdd x.2 t)
    rwa [red_mul x.2 t, red_mul i.2 m.2, pow, map_mul, map_mul, map_pow, mul_assoc] at this
  rw [← mul_div_mul_right _ _ (mul_ne_zero (gen.ne_zero (.of b m.1) e) (pow_ne_zero k ne))]
  exact div_mem (key i) (key i')

theorem integralSections_le_nakayama (gen : IsGeneric A q π) (am : A.Ample Λ H) (l : U ≤ integralSections A H Λ O) (r : Red A H π U S) (h : ∀ f ∈ integralSections A H Λ O, π (red A H O f) ∈ S) :
    integralSections A H Λ O ≤ U := by
  refine le_of_le_smul_of_le_jacobson_bot (G.fg_integralSections am) (maximalIdeal_le_jacobson _) fun f m => ?_
  obtain ⟨g, i, e⟩ := r.lift (h f m)
  obtain ⟨t, le, k⟩ := G.mem_smul_span_integralSections am
  have d := sub_mem m (l i)
  rw [← add_sub_cancel g f] at e ⊢
  rw [red_add (l i).2 d.2, map_add, left_eq_add] at e
  refine add_mem_sup i (smul_mono_right _ (span_le.2 le) (k _ _ d fun a => (O.valuation_lt_one_iff _).2 ((G.le_nrm (.of am d.1) a).trans_lt ?_)))
  exact ((G.nrm_le_one (.of am d.1)).2 d.2).lt_of_ne fun z => gen.ne_zero (.of am d.1) z e

theorem le_mul {ρ : Type} [Fintype ρ] {H : ρ → Matrix ι ι ℂ} (am : ∀ i, A.Ample Λ (H i)) {U : ρ → Submodule O (Fn ι)} (le : ∀ i, U i ≤ integralSections A (H i) Λ O)
    (free : ∀ i, Free A (H i) (U i)) : ∃ c : ℕ, ∀ k : ρ → ℕ, ∀ j, c ≤ k j → integralSections A (∑ i, k i • H i + H j) Λ O ≤ integralSections A (∑ i, k i • H i) Λ O * U j := by
  classical
  obtain _ | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty ρ
  · simp
  obtain ⟨Ω, _, _, π, gen⟩ := G.exists_isGeneric
  obtain ⟨E, fg, ratio⟩ := G.ratio_field gen (am j₀)
  choose g mg one using fun i => G.exists_integralSection_norm_eq_one (.of (am i)) (am i).even
  let E' := E ⊔ .adjoin _ (Set.range fun i => π (red A (H i) O (g i)))
  let R (K) (g : Fn ι) (x : Ω) := g ∈ integralSections A K Λ O ∧ π (red A K O g) = x ∧ x ≠ 0 ∧ x ∈ E'
  have base (i) : R (H i) (g i) _ := ⟨mg i, rfl, gen.ne_zero (.of (am i) (mg i).1) (one i), le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have all (k : ρ → ℕ) := rel_prod (R := R) ⟨⟨⟨differentiable_const _, fun a _ => tr_one a⟩, fun _ => by simp⟩, by simp⟩ (fun a b =>
    ⟨mul_mem_integralSections a.1 b.1, by rw [red_mul a.1.2 b.1.2, map_mul, a.2.1, b.2.1], mul_ne_zero a.2.2.1 b.2.2.1, mul_mem a.2.2.2 b.2.2.2⟩) base k .univ
  have field {K g x U S} (a : A.Ample Λ K) (h : R K g x) (l : U ≤ integralSections A K Λ O) (r : Red A K π U S) : ∀ y ∈ S, y ∈ E' := fun y m => by
    obtain ⟨f, i, rfl⟩ := r.lift m
    simpa [h.2.1, h.2.2.1] using E'.mul_mem (le_sup_left (a := E) (ratio K a f (l i) g h.1)) h.2.2.2
  have ex {K U} (l : U ≤ integralSections A K Λ O) : ∃ S, Red A K π U S := ⟨_, l.trans inf_le_right, rfl⟩
  choose S rS using fun i => ex (le i)
  choose N rN using fun K => ex (K := K) le_rfl
  have amp {d : ρ →₀ ℕ} (n : d ≠ 0) : A.Ample Λ (∑ i, d i • H i) := ample_sum am (Finsupp.ne_iff.1 n).choose_spec
  have add (d : ρ →₀ ℕ) (j) : ∑ i, (d + .single j 1 : ρ →₀ ℕ) i • H i = ∑ i, d i • H i + H j := by
    simp [add_nsmul, Finset.sum_add_distrib, Finsupp.single_apply, -nsmul_eq_mul]
  have mul (K j) : integralSections A K Λ O * U j ≤ integralSections A (K + H j) Λ O := mul_le.2 fun _ a _ b => mul_mem_integralSections a (le j b)
  obtain ⟨c, h⟩ := exists_graded_le (E := E') (IntermediateField.fg_sup fg (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))) S
    (fun i => by
      obtain ⟨t, e⟩ := G.fg_integralSections (am i)
      refine (fg_span (t.finite_toSet.image fun f => π (red A (H i) O f))).of_le fun y m => ?_
      obtain ⟨f, k, rfl⟩ := (rS i).lift m
      exact (Red.of_span fun g m => (e.le (subset_span m)).2).mem (e.ge (le i k)))
    (fun d => if d = 0 then ⊥ else N (∑ i, d i • H i)) (fun i => field (am i) (base i) (le i) (rS i))
    (fun d => by split_ifs with n; exacts [by simp, field (amp n) (all d) le_rfl (rN _)])
    (fun d j => by
      rw [ite_eq_right (c := d + _ = 0) (by simp), add]
      split_ifs; · simp
      intro y m
      obtain ⟨f, k, rfl⟩ := ((rN _).mul (rS j)).lift m
      exact (rN _).mem (mul _ j k))
    fun d y m => by
      split_ifs at m with n; · exact ⟨0, by simp [(mem_bot _).1 m]⟩
      obtain ⟨f, k, rfl⟩ := (rN _).lift m
      exact (rel_prod (R := fun H => Red A H π) .one .mul rS d _).depends k.2
        (G.depends (rel_prod (R := fun H U (_ : ℕ) => Free A H U) (c := 1) .one .mul free d _) (.of (amp n) k.1) k.2)
  refine ⟨c + 1, fun k j l => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ρ →₀ ℕ, d = k := Finsupp.equivFunOnFinite.surjective k
  have n : d ≠ 0 := by rintro rfl; simp at l
  replace h := h d j (by omega)
  rw [ite_eq_right (by simp), ite_eq_right n, add] at h
  exact G.integralSections_le_nakayama gen ((amp n).add (am j)) (mul _ j) ((rN _).mul (rS j)) fun f m => h ((rN _).mem m)

theorem succ_le (am : A.Ample Λ H) (le : U ≤ integralSections A H Λ O) (free : Free A H U) : ∃ c : ℕ, ∀ k ≥ c, integralSections A ((k + 1) • H) Λ O ≤ integralSections A (k • H) Λ O * U :=
  (G.le_mul (ρ := Unit) (fun _ => am) (fun _ => le) fun _ => free).imp fun c h k l => by simpa only [succ_nsmul, Fintype.sum_unique] using h (fun _ => k) () l

theorem exists_pow (am : A.Ample Λ H) : ∃ c : ℕ, 0 < c ∧ ∀ k ≥ c, ∀ n > 0, integralSections A (n • k • H) Λ O ≤ integralSections A (k • H) Λ O ^ n := by
  obtain ⟨c, h⟩ := G.succ_le am le_rfl (G.basePointFree_integralSections am)
  have add {k} (l : c ≤ k) {j} (p : 0 < j) : integralSections A ((k + j) • H) Λ O ≤ integralSections A (k • H) Λ O * integralSections A (j • H) Λ O := by
    induction j, p using Nat.le_induction with
    | base => simpa only [Nat.succ_eq_add_one, zero_add, one_nsmul] using h k l
    | succ j _ ih =>
      grw [← add_assoc, h _ (by omega), ih, mul_assoc, succ_nsmul]
      exact mul_le_mul' le_rfl (mul_le.2 fun _ a _ => mul_mem_integralSections a)
  refine ⟨c + 1, by omega, fun k l n p => ?_⟩
  induction n, p using Nat.le_induction with
  | base => simp
  | succ n p ih => grw [← mul_nsmul', add_one_mul, add (by nlinarith) (by omega), mul_nsmul', ih, pow_succ]

end Good
end SteinbergForms.Abelian.Reduction
