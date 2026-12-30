import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.TameSectionSpaces
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Twists
set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {U U' : Subsheaf K ν ι} {f : Bool} {s : ν → ℤ} {x : Point ν} {n n' : ℤ} {c c' : ℂ} {φ : ℂ → ι → K.M}

theorem isSpace_sections : IsSpace (sections V U f s x n c) := isSpace_lineSections

theorem le_sections_iff {B : FunctionSpace K ℂ ι} (h : IsSpace B) : B ≤ sections V U f s x n c ↔
    B ≤ allSections K (τ f) (fun i => (V i).deg f s + n) (fun i => (V i).par f s x + c) ∧ ∀ᶠ y in generic ℂ, B ≤ through y (U.at (x + ray f s y)) :=
  lineSections.le_iff h

theorem automorphic_of_mem (h : φ ∈ sections V U f s x n c) (i) : Automorphic (τ f) ((V i).deg f s + n) ((V i).par f s x + c) (φ · i) :=
  allSections.automorphic (lineSections.le_all h) i

theorem mul_mem_sections {g : ℂ → ℂ} (k : g ∈ Sec (τ f) n' c') (h : φ ∈ sections V U f s x n c) :
    (fun y => g y • φ y) ∈ sections V U f s x (n + n') (c + c') := by simpa [sections, add_assoc] using lineSections.mul_mem k h

theorem exists_div_of_mem {a : ℂ} (h : φ ∈ sections V U f s x n c) (z : φ a = 0) :
    ∃ ψ ∈ sections V U f s x (n - 1) (c + a), φ = fun y => Isogeny.sigma (τ f) (y - a) • ψ y := by
  simpa [sections, add_assoc, add_sub_assoc] using lineSections.exists_div h (y := fun _ : Unit => a) Subsingleton.pairwise fun _ => z

theorem shift_mem_sections (h : φ ∈ sections V U f s x n c) (a : ℂ) : (fun y => φ (y + a)) ∈ sections V U f s (x + ray f s a) n (c + n * a) := by
  rw [sections]; convert lineSections.shift_mem h a using 3
  · rw [Twist.par_shift]; push_cast; ring
  · rw [ray_add, add_right_comm, add_assoc]

theorem scale_mem_sections (h : φ ∈ sections V U f s x n c) {k : ℤ} (z : k ≠ 0) :
    (fun y => φ (k * y)) ∈ sections V U f (k • s) x (k ^ 2 * n) (k * c) := by
  simpa only [sections, Twist.deg_smul_right, Twist.par_smul_right, ray_smul_left, mul_add] using lineSections.scale_mem h z

theorem sections_twist (T : Twist τ ν) : sections (V · + T) U f s x n c = sections V U f s x (n + T.deg f s) (c + T.par f s x) := by
  simp [sections, add_assoc, add_comm n, add_comm c]

variable (V U U')

theorem dim_sections_pole (f s x n c a) :
    dim (sections V U f s x n c) = dim (sections V U f s x (n - 1) (c + a)) + rk (value (sections V U f s x n c) a) := by
  rw [sections, lineSections.dim_pole (a := a)]; simp [sections, add_assoc, add_sub_assoc]

theorem sections_top : ∀ᶠ x in generic (Point ν), ∀ f s n c,
    sections V (⊤ : Subsheaf K ν ι) f s x n c = allSections K (τ f) (fun i => (V i).deg f s + n) fun i => (V i).par f s x + c :=
  (generic_ray at_top).mono fun _ h f s _ _ => (lineSections.congr (h f s)).trans lineSections.top

theorem sections_inf : ∀ᶠ x in generic (Point ν), ∀ f s n c, sections V (U ⊓ U') f s x n c = sections V U f s x n c ⊓ sections V U' f s x n c :=
  (generic_ray (at_inf U U')).mono fun _ h f s _ _ => (lineSections.congr (h f s)).trans lineSections.inf

noncomputable def roughSections (f : Bool) (s : ν → ℤ) (x : Point ν) (n : ℤ) (c : ℂ) (y : α → ℂ) : FunctionSpace K ℂ ι :=
  allSections K (τ f) (fun i => (V i).deg f s + n) (fun i => (V i).par f s x + c) ⊓ ⨅ j, through (y j) (U.at (x + ray f s (y j)))

theorem exists_dim_roughSections (f s n) : ∃ r ρ, Tendsto r atTop (nhds ρ) ∧ (∀ᶠ x in generic (Point ν), dim (sections V U f s x n 0) = ρ) ∧
    ∀ m, ∀ᶠ z in generic (Point ν × (Fin m → ℂ)), dim (roughSections V U f s z.1 n 0 z.2) = r m := by
  have (m : ℕ) : ∃ r, ∀ᶠ z in generic (Point ν × (Fin m → ℂ)), dim (roughSections V U f s z.1 n 0 z.2) = r := by
    unfold roughSections
    refine IsTameFunctionFamily.exists_dim (.inf_through (.all ?_) ?_ fun j => ?_) fun _ => ⟨_, inf_le_left⟩
    · fun_prop
    · fun_prop
    · exact Tame.comp (φ := fun z : Point ν × (Fin m → ℂ) => z.1 + ray f s (z.2 j)) (tame_at U) (by fun_prop) fun x => ⟨(x, 0), by simp⟩
  choose r h using this
  have k : ∀ᶠ x in generic (Point ν), Tendsto r atTop (nhds (dim (sections V U f s x n 0))) := by
    filter_upwards [eventually_countable_forall.2 fun m => generic_curry (h m)] with x h
    exact lineSections.tendsto_dim h
  obtain ⟨x, t⟩ := k.exists
  exact ⟨r, _, t, k.mono fun _ k => tendsto_nhds_unique k t, h⟩

theorem sections_le_through_pair (f s n) :
    ∀ᶠ z in generic (Point ν × ℂ), sections V U f s z.1 n 0 ≤ through z.2 (U.at (z.1 + ray f s z.2)) := by
  obtain ⟨r, ρ, t, -, h⟩ := exists_dim_roughSections V U f s n
  have a (m) := generic_curry <| (tendsto_generic (φ := fun p : (Point ν × ℂ) × (Fin m → ℂ) => (p.1.1, Matrix.vecCons p.1.2 p.2))
    (.prodMk (by fun_prop) (.finCons (by fun_prop) (by fun_prop))) fun p => ⟨((p.1, Matrix.vecHead p.2), Matrix.vecTail p.2), by simp⟩).eventually (h _)
  have b (m) := (tendsto_generic (Q := Point ν × ℂ) differentiable_fst Prod.fst_surjective).eventually (generic_curry (h m))
  filter_upwards [eventually_countable_forall.2 a, eventually_countable_forall.2 b] with z a b
  refine isSpace_sections.le_through_of_tendsto t fun m => ?_
  obtain ⟨y, a, b, l⟩ := ((a m).and ((b m).and (eventually_all.2 fun j =>
    (tendsto_generic (differentiable_apply j) (Function.surjective_eval j)).eventually
      ((le_sections_iff isSpace_sections).1 (le_refl (sections V U f s z.1 n 0))).2))).exists
  refine ⟨_, isSpace_allSections.inf_through _ _, le_inf lineSections.le_all (le_iInf l), b, .trans (congrArg dim ?_) a⟩
  ext; simp [roughSections, Fin.forall_fin_succ]; tauto

theorem sections_le_through : ∀ᶠ z in generic (Point ν), ∀ f s x y n c, x + ray f s y = z → sections V U f s x n c ≤ through y (U.at z) := by
  refine eventually_countable_forall.2 fun f => eventually_countable_forall.2 fun s => ?_
  have k := tendsto_generic (φ := fun p : Point ν × ℂ => (p.1 - ray f s p.2, p.2)) (by fun_prop) fun p => ⟨(p.1 + ray f s p.2, p.2), by simp⟩
  filter_upwards [generic_curry (k.eventually (eventually_countable_forall.2 (sections_le_through_pair V U f s)))]
  rintro _ h x y n c rfl φ m
  obtain ⟨t, h⟩ := h.exists
  obtain ⟨g, k, z⟩ := Sec.exists_avoid (τ f) le_rfl (-(c + n * (y - t))) (Set.countable_singleton t)
  have m := mul_mem_sections k (shift_mem_sections m (y - t))
  rw [add_neg_cancel, ray_sub, ← add_sub_assoc] at m
  simpa [smul_mem_iff _ (z t rfl)] using h _ m

theorem dim_through_le (f s n) {ε : ℝ} (p : 0 < ε) : ∃ m, ∀ᶠ z in generic (Point ν × (Fin m → ℂ)), ∀ c,
    dim (sections V (⊤ : Subsheaf K ν ι) f s z.1 n c ⊓ ⨅ j, through (z.2 j) (U.at (z.1 + ray f s (z.2 j)))) ≤ dim (sections V U f s z.1 n c) + ε := by
  obtain ⟨r, ρ, t, k, h⟩ := exists_dim_roughSections V U f s (n + 2)
  refine (t.eventually_le_const (lt_add_of_pos_right ρ p)).exists.imp fun m l => ?_
  have g (j) := (tendsto_generic (φ := fun z : Point ν × (Fin m → ℂ) => z.1 + ray f s (z.2 j)) (by fun_prop) fun x => ⟨(x, 0), by simp⟩).eventually
    (sections_le_through V U)
  filter_upwards [h m, (tendsto_generic differentiable_fst Prod.fst_surjective).eventually (k.and (sections_top (K := K) V)), eventually_all.2 g]
    with z h k u c
  obtain ⟨g, a, b⟩ := Sec.exists_avoid (τ f) le_rfl (-c) (Set.countable_singleton 0)
  have S {n c} : IsSpace (roughSections V U f s z.1 n c z.2) := isSpace_allSections.inf_through _ _
  have R := isSpace_sections (V := V) (U := U) (f := f) (s := s) (x := z.1) (n := n + 2) (c := 0)
  have d := (@S n c).dim_sub_le (.mulFun g) R S (le_inf lineSections.le_all (le_iInf fun j => u j _ _ _ _ _ _ rfl)) fun φ m =>
    ⟨by simpa [add_assoc] using allSections.mul_mem a m.1,
      (Submodule.mem_iInf _).2 fun j => SMulMemClass.smul_mem (S := K.Sub ι) _ ((Submodule.mem_iInf _).1 m.2 j)⟩
  have e := ((@S n c).inf_comap (.mulFun g) R).dim_mono (S' := sections V U f s z.1 n c) isSpace_sections fun φ m =>
    lineSections.mem_of_mul a.1 (Function.ne_iff.2 ⟨0, b 0 rfl⟩) m.1.1 m.2
  rw [k.2, ← roughSections]; linarith [k.1]

theorem dim_sections_le : ∀ᶠ x in generic (Point ν), ∀ f s (n n' : ℤ) c c', n + 2 ≤ n' →
    dim (sections V U f s x n' c') ≤ dim (sections V U f s x n c) + (n' - n) * rk U := by
  filter_upwards [generic_ray (rk_at U)] with x h f s n n' c c' l
  simpa [sections] using lineSections.dim_twist_le (τ f) (fun i => (V i).deg f s + n) (fun i => (V i).par f s x + c) _
    ((h f s).mono fun _ => Eq.le) (le_sub_iff_add_le'.2 l) (c' - c)

theorem isTameFunctionFamily_sections {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] (f s n) {x : P → Point ν} {c : P → ℂ}
    (hx : Differentiable ℂ x) (onto : x.Surjective) (hc : Differentiable ℂ c) : IsTameFunctionFamily fun p => sections V U f s (x p) n (c p) := by
  refine ⟨fun _ => isSpace_sections, fun hy => Tame.of_approx fun ε p => ?_⟩
  obtain ⟨m, h⟩ := dim_through_le V U f s n p
  obtain ⟨w, h⟩ := (generic_curry ((tendsto_generic (differentiable_snd.prodMk differentiable_fst) Prod.swap_surjective).eventually h)).exists
  have d (j) := hx.add_const (ray f s (w j))
  have o (j) := (add_right_surjective (ray f s (w j))).comp onto
  have t : IsTameFunctionFamily fun p => roughSections V U f s (x p) n (c p) w :=
    (IsTameFunctionFamily.all (by fun_prop)).inf_through (by fun_prop) fun j => Tame.comp (tame_at U) (d j) (o j)
  refine ⟨_, t.tame hy, ?_⟩
  filter_upwards [(tendsto_generic hx onto).eventually (h.and (sections_top (K := K) V)),
    eventually_all.2 fun j => (tendsto_generic (d j) (o j)).eventually (sections_le_through V U)] with p h u
  refine (isSpace_sections.dist_values_le (t.isSpace p) (le_inf lineSections.le_all (le_iInf fun j => u j _ _ _ _ _ _ rfl)) _).trans ?_
  rw [sub_le_iff_le_add', roughSections, ← h.2]; exact h.1 _

theorem exists_dim_sections (f s n) {c : Point ν → ℂ} (hc : Differentiable ℂ c) :
    ∃ r, ∀ᶠ x in generic (Point ν), dim (sections V U f s x n (c x)) = r :=
  (isTameFunctionFamily_sections V U f s n differentiable_id Function.surjective_id hc).exists_dim fun _ => ⟨_, lineSections.le_all⟩

theorem tame_values {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] (f s n) {x : P → Point ν} {c : P → ℂ} {y : α → P → ℂ}
    (hx : Differentiable ℂ x) (onto : x.Surjective) (hc : Differentiable ℂ c) (hy : ∀ a, Differentiable ℂ (y a)) :
    Tame K P fun p => values (sections V U f s (x p) n (c p)) (y · p) :=
  (isTameFunctionFamily_sections V U f s n hx onto hc).tame hy

variable {V U}

theorem bddAbove_degrees (f s) : BddAbove {δ | DegreeGe V U f s δ} :=
  (exists_dim_sections V U f s 0 (differentiable_const 0)).imp fun r h δ k => let ⟨_, h, k⟩ := (h.and k).exists; by simpa [h] using k 0 0

private theorem degreeGe_degree (h : Algebraic V U) (f s) : DegreeGe V U f s (degree V U f s) := by
  obtain ⟨u, -, t, k⟩ := exists_seq_tendsto_sSup (h f s) (bddAbove_degrees (V := V) (U := U) f s)
  exact (eventually_countable_forall.2 k).mono fun x k n c => le_of_tendsto' (t.const_add _) (k · n c)

theorem Algebraic.le_dim (h : Algebraic V U) :
    ∀ᶠ x in generic (Point ν), ∀ f s (n : ℤ) c, n * rk U + degree V U f s ≤ dim (sections V U f s x n c) :=
  eventually_countable_forall.2 fun f => eventually_countable_forall.2 (degreeGe_degree h f)

theorem Algebraic.dim_le (h : Algebraic V U) (f s) {ε : ℝ} (p : 0 < ε) :
    ∃ n₀ : ℤ, ∀ᶠ x in generic (Point ν), ∀ n ≥ n₀, ∀ c, dim (sections V U f s x n c) ≤ n * rk U + degree V U f s + ε := by
  choose r e using fun n => exists_dim_sections V U f s n (differentiable_const 0)
  have g := (eventually_countable_forall.2 e).and (dim_sections_le V U)
  by_cases! k : ∃ n : ℤ, r n ≤ n * rk U + degree V U f s + ε
  · obtain ⟨m, k⟩ := k
    exact ⟨m + 2, g.mono fun x g n l c => by linarith [g.1 m, g.2 f s m n 0 c l]⟩
  refine ((lt_add_of_pos_right (degree V U f s) p).not_ge (le_csSup (bddAbove_degrees f s) (g.mono fun x g n c => ?_))).elim
  have a := g.2 f s n _ c 0 le_rfl
  have b := k (n + 2)
  linarith [g.1 (n + 2)]

theorem Algebraic.generated (h : Algebraic V U) (f s) : ∀ᶠ x in generic (Point ν), ∀ X, (∀ n, sections V U f s x n 0 ≤ through 0 X) → U.at x ≤ X := by
  choose n k using fun m : ℕ => h.dim_le f s (Nat.one_div_pos_of_nat (n := m))
  filter_upwards [eventually_countable_forall.2 k, h.le_dim, rk_at U, sections_le_through V U] with x k l r u X t
  refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_forall_pos_le_add fun ε p => ?_))
  obtain ⟨m, p⟩ := exists_nat_one_div_lt p
  have a := rk_mono (isSpace_sections.le_through_iff.1 ((le_inf (u f s x 0 _ _ (by simp)) (t (n m + 1))).trans (through_inf ..).ge))
  have b := dim_sections_pole V U f s x (n m + 1) 0 0
  have c := l f s (n m + 1) 0
  rw [add_sub_cancel_right] at b; push_cast at c
  linarith [(k m (n m) le_rfl (0 + 0)).trans (add_le_add le_rfl p.le)]

open Classical in
theorem Algebraic.periodic (h : Algebraic V U) : ∀ᶠ x in generic (Point ν), ∀ f s p, U.at (x + ray f s (period (τ f) p)) =
    mapC (.diagonal fun i => multiplier (τ f) ((V i).deg f s) ((V i).par f s x) p 0) (U.at x) := by
  simp only [eventually_countable_forall]
  intro f s p
  have g := (rk_at U).and (sections_le_through V U)
  filter_upwards [g, (tendsto_generic (by fun_prop) (add_right_surjective (ray f s (period (τ f) p)))).eventually g, h.generated f s] with x a b k
  refine (eq_of_le_of_rk_le ((mapC_le_iff).2 (k _ fun n φ m => (mem_comapC _).2 ?_)) ?_).symm
  · rw [← smul_mem_iff _ (multiplier_ne_zero (τ := τ f) (d := n) (c := 0) p 0)]
    convert mem_through.1 (b.2 f s x _ n 0 rfl m)
    ext i; simpa [multiplier_add, smul_smul, mul_comm, -add_zero] using (automorphic_of_mem m i p 0).symm
  · rw [rk_mapC_eq (by simp [funext_iff, -matAct_apply]), a.1, b.1]
