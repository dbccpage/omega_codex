import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.GreenForms

namespace FormsAsCovers.Near.Arch

open Tests Filter Topology Infinity Infinity.Norm Setup
open MvPolynomial (X)
open scoped ContDiff

noncomputable section

variable {P : Type} {Y : Space P} {n m : ℕ} {F : Setup Y} (A : Norm.Atlas n F.toFibre) {x : Point n} {U : Ultrafilter P} {Θ : Poly P}
  {v w : ExteriorFockSpace (Idx n)}

def times (x : Point n) (h : Fn n) (w : ExteriorFockSpace (Idx n)) : Jet n := (h.1 x • w, by₁ (derivLinearMap x false h) w, by₁ (derivLinearMap x true h) w, by₂ (hessianLinearMap x h) w)

@[simp] theorem times_zero (h : Fn n) : times x h 0 = 0 := by simp [times, by₁, by₂]
@[simp] theorem zero_times : times x 0 w = 0 := by simp [times, by₁, by₂]
theorem times_add (h : Fn n) : times x h (v + w) = times x h v + times x h w := by simp [times, by₁, by₂, Finset.sum_add_distrib]
theorem one_times : times x 1 w = (w, 0) := by
  simp [times, by₁_apply, by₂, derivLinearMap, hessianLinearMap, curl, show cx (1 : Fn n) = fun _ => 1 from rfl]

def Around (x : Point n) (Q : P → Point n → Prop) : Prop := ∀ᶠ y in 𝓝 x, ∀ p, A.At p y → Q p y

inductive HasForm (x : Point n) (m : ℕ) : Poly P → ExteriorFockSpace (Idx n) → Prop
  | zero : HasForm x m 0 0
  | term (c : ℂ) (u : Fin m → F.Tame) (k : Fin m → Fn n) : (∀ i, A.Reads x (u i) (k i)) → HasForm x m (c.re • ∏ i, X (u i).1) (c • hessProd k x)
  | add {Θ Θ' v w} : HasForm x m Θ v → HasForm x m Θ' w → HasForm x m (Θ + Θ') (v + w)

structure Sized (g : F.coords) (R : ℝ) : Prop where
  pos : 0 < R
  le (p) : |g.1 p| ≤ R
  one : F.Dom R (F.z * g.1)
  two : F.Dom (R ^ 2) (F.z * g.1 ^ 2)

def value (U : Ultrafilter P) (f : F.coords) : ℝ := limUnder U f.1

theorem tendsto_value (U) (f : F.coords) : Tendsto f.1 (F.near F.z U.1) (𝓝 (value U f)) :=
  let ⟨B, _, b⟩ := f.2.bdd
  let ⟨t, _, k⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds' (U.map f.1) (U.1.univ_mem' fun p => abs_le.1 (b p))
  tendsto_near (tame_div f.2.one) (tendsto_nhds_limUnder ⟨t, k⟩)

theorem le_near (h : ∀ᶠ p in U, 0 < F.z p) : U ≤ F.near F.z U := fun _ ⟨_, _, l, s⟩ => (h.and l).mono fun p ⟨a, b⟩ => s p a a (a.trans_le b)

theorem cls_congr {l} {u v : P → ℝ} (e : u =ᶠ[l] v) (h : u ∈ F.Tame) (k : v ∈ F.Tame) : F.cls l (X u) = F.cls l (X v) :=
  (flat_zero e.sub_eq).cls_eq h k

variable {A}

theorem Around.near {Q : P → Prop} (h : Around A x fun p _ => Q p) (conv : A.Converges U x) (mem : x ∈ A.Ω) : ∀ᶠ p in F.near F.z U, Q p :=
  let ⟨_, chart⟩ := conv.exists_chart mem F.z; (chart 0 _ h).mono fun p ⟨_, m, a, _⟩ => m p a

theorem exists_coord (mem : x ∈ A.Ω) (h : Fn n) : ∃ f : F.coords, Around A x fun p y => f.1 p = h.1 y := by
  obtain ⟨O, o, r⟩ := A.extend mem univ_mem
  obtain ⟨β, g, eq, -⟩ := r h
  obtain ⟨f, -, e⟩ := g.exists_coord
  exact ⟨f, mem_of_superset o fun y m p a => (e p y a).trans (eq m)⟩

theorem HasForm.mem (h : HasForm A x m Θ w) : Θ ∈ F.polys := by
  induction h with
  | zero => exact zero_mem _
  | term c u => exact F.polys.smul_mem (prod_mem fun i _ => X_mem (u i).2) _
  | add _ _ a b => exact add_mem a b

theorem by₂_cross (a b : Idx n → ℂ) : by₂ (cross a b) w = by₁ a (by₁ b w) :=
  (sum_wedge_wedge (fun i j => a i * b j) w).symm.trans (by rw [by₁_apply a]; simp only [by₁_apply, map_sum, map_smul, Finset.smul_sum, smul_smul])

theorem mem_span_of_size (mem : x ∈ A.Ω) {c} (h : Size (A.short x) (2 * m) w c) : w ∈ Submodule.span ℂ (.range fun k : Fin m → Fn n => hessProd k x) := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (Function.ne_iff.1 (A.ne mem).1) (Function.ne_iff.1 (A.ne mem).2.1)
  have hor {a} : a ∈ A.short x → a ∈ horizontal x := fun ⟨s, f, _, e⟩ => e ▸ der_mem (smooth f) (phase_invariant f) s
  induction h with
  | zero => exact zero_mem _
  | add _ _ _ a b => exact add_mem a b
  | prod c v len all =>
    refine Submodule.smul_mem _ _ ?_
    induction m generalizing v with
    | zero => rw [List.eq_nil_of_length_eq_zero len]; exact Submodule.subset_span ⟨0, hessProd_zero ..⟩
    | succ m ih =>
      obtain _ | ⟨a, _ | ⟨b, v⟩⟩ := v
      · simp at len
      · simp at len; omega
      simp only [List.forall_mem_cons] at all
      rw [List.foldr_cons, List.foldr_cons, ← by₂_cross]
      let B : (Idx n → Idx n → ℂ) →ₗ[ℂ] ExteriorFockSpace (Idx n) →ₗ[ℂ] ExteriorFockSpace (Idx n) := .mk₂ ℂ (by₂ · ·) (by simp [by₂, mul_add, add_smul, Finset.sum_add_distrib])
        (fun c _ _ => by simp only [by₂, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm c]) (by simp [by₂, Finset.sum_add_distrib])
        fun c _ _ => by simp only [by₂, map_smul, Finset.smul_sum, smul_comm _ c]
      have := Submodule.apply_mem_map₂ B (cross_mem hi hj (hor all.1) (hor all.2.1)) (ih v (by simp at len; omega) all.2.2)
      rw [Submodule.map₂_span_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨h, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      exact ⟨Fin.cons h k, hessProd_succ ..⟩

theorem exists_form (mem : x ∈ A.Ω) {c} (h : Size (A.short x) (2 * m) w c) : ∃ Θ, HasForm A x m Θ w := by
  obtain ⟨s, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_of_size mem h)
  refine Finset.sum_induction _ (∃ Θ, HasForm A x m Θ ·) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨_, .zero⟩ fun k _ => ?_
  obtain ⟨O, o, r⟩ := A.extend mem univ_mem
  choose β g eq _ using fun i => r (k i)
  choose f _ e using fun i => (g i).exists_coord
  have := (monomial_congr (h := 1) .rfl fun i => (eq i).eventuallyEq_of_mem o).self_of_nhds
  simp only [monomial, show cx (1 : Fn n) x = 1 from rfl, one_smul] at this
  refine ⟨_, (congrArg (s k • ·) this) ▸ HasForm.term (s k) (fun i => ⟨_, (f i).2.one⟩) β fun i ε pos => ?_⟩
  constructor <;> exact Atlas.over_zero pos.le fun p y a => by simp [e i p y a]

theorem exists_leaf (conv : A.Converges U x) (mem : x ∈ A.Ω) : ∃ pt, F.LeafAt (F.near F.z U) pt x ∧ A.short x ⊆ F.short (F.near F.z U) pt x ∧
    (∀ {u : F.Tame} {h}, A.Reads x u h → F.Reads (F.near F.z U) pt u h) ∧
    ∀ {f : P → ℝ} (h : Fn n), (Around A x fun p y => f p = h.1 y) → f =ᶠ[F.near F.z U] h.1 ∘ pt := by
  obtain ⟨pt, chart⟩ := conv.exists_chart mem F.z
  have above {c} (h : Fn n) (φ : P → ℝ → ℝ) (o : F.Over A.At x c fun p y => φ p (h.1 y)) : F.Above (F.near F.z U) c fun p => φ p (h.1 (pt p)) := by
    obtain ⟨N, n, s, cov, k⟩ := o
    obtain ⟨E, m, le⟩ := (U.eventually_exists_mem_iff s.finite_toSet).1 ((conv N n).mono fun p ⟨y, a, b⟩ => cov p y a b)
    obtain ⟨d, v, c, e⟩ := k E m
    exact ⟨_, (chart h N n).and (q := (0 < E ·)) ⟨E, d, le, fun _ _ _ => id⟩, v, c, fun p ⟨⟨y, m, a, f⟩, z⟩ => by simp [e p y m a z, f]⟩
  have equal {f : P → ℝ} (h : Fn n) (e : Around A x fun p y => f p = h.1 y) : f =ᶠ[F.near F.z U] h.1 ∘ pt :=
    (chart h _ e).mono fun p ⟨y, m, a, e⟩ => (m p a).trans e.symm
  refine ⟨pt, ⟨(A.ne mem).1, (A.ne mem).2.1, fun h N n => (chart h _ (h.2.1.continuous.tendsto x n)).mono fun p ⟨y, m, _, e⟩ => Set.mem_of_eq_of_mem (s := N) e m,
    fun h => (exists_coord mem h).imp fun _ => equal h, fun h z => ⟨fun ε e => above h (F.z · * ·) (A.flat h mem z ε e), fun ε e => ?_⟩⟩,
    fun _ ⟨s, f, o, e⟩ => ⟨s, f, above f (fun p t => -(F.z p * (t - f.1 x) ^ 2)) o, e⟩, fun {u h} r =>
    ⟨u.2, fun ε e => above h (fun p t => u.1 p - F.z p * t) (r ε e).1, fun ε e => above h (fun p t => -(u.1 p - F.z p * t)) (r ε e).2⟩, equal⟩
  refine (above (-h) (F.z · * ·) (A.flat _ mem ?_ ε e)).congr (.of_forall (by simp)) le_rfl
  rw [hessian_eq (smooth _)] at z ⊢
  rw [show hessianMatrix (cx (-h)) x = -hessianMatrix (cx h) x from (hessianLinearMap x).map_neg h]
  simpa only [by₂, Pi.neg_apply, mul_neg, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] using z

theorem Sized.unit {g : F.coords} {R} (h : Sized g R) : Sized (R⁻¹ • g) 1 := by
  have p := h.pos
  refine ⟨one_pos, fun x => ?_, ?_, ?_⟩
  · simpa [abs_of_pos p, inv_mul_le_one₀ p] using h.le x
  · simpa [abs_of_pos p, p.ne'] using h.one.smul R⁻¹
  · simpa [smul_pow] using (h.two.smul (R ^ 2)⁻¹).mono (b := 1) (by rw [abs_of_pos (by positivity)]; exact inv_mul_le_one)

theorem sized_one : Sized (1 : F.coords) 1 := ⟨one_pos, by simp, by simpa using F.dom_z, by simpa using F.dom_z⟩

variable (F) in
def rate : ℝ := 2 * ((27 + 4) * F.K + 1)

theorem rate_pos : 0 < rate F := by have := F.K_pos; unfold rate; positivity

theorem Sized.nonempty_maps {g : F.coords} {pt} (h : Sized g 1) (u : ∀ᶠ p in U, 0 < F.z p) (leaf : F.LeafAt (F.near F.z U) pt x) :
    Nonempty (F.Maps (F.near F.z U) pt x g (rate F)) := by
  have lim := tendsto_value U g
  generalize value U g = t at lim
  have ht := le_of_tendsto' (lim.mono_left (le_near u)).abs h.le
  exact leaf.nonempty_maps (G := 4) lim ht (by positivity) ⟨_, univ_mem, on_congr (on_of_mem
    (((h.two.add (h.one.smul (-2 * t))).add (F.dom_z.smul (t ^ 2))).mono (b := 4) (by rw [abs_mul, abs_pow]; grw [ht]; norm_num)).2) fun p _ => by simp; ring⟩

variable (conv : A.Converges U x) (mem : x ∈ A.Ω) (u : ∀ᶠ p in U, 0 < F.z p)
include conv mem u

theorem HasForm.norm_le (h : HasForm A x m Θ w) {c} (s : Size (A.short x) (2 * m) w c) : ‖F.cls (F.near F.z U) Θ‖ ≤ c * rate F ^ m := by
  obtain ⟨pt, leaf, sub, reads, -⟩ := exists_leaf conv mem
  obtain ⟨M⟩ := sized_one.nonempty_maps u leaf
  refine (congrArg _ ?_).trans_le (M.even_le (s.mono sub))
  clear s
  induction h with
  | zero => simp
  | term c u k r => rw [M.even c fun i => reads (r i), map_smul]
  | add _ _ a b => rw [map_add, map_add, a, b]

theorem norm_frozen {G : List (Term F m)} {w c} (h : A.Presents x G w) (s : Size (A.short x) (2 * m) (w x) c) :
    ‖F.cls (F.near F.z U) (G.map fun a => value U a.f • ∏ i, X (a.u i).1).sum‖ ≤ c * rate F ^ m := by
  obtain ⟨pt, leaf, -, -, equal⟩ := exists_leaf conv mem
  have val {f : F.coords} (h : Fn n) (e : Around A x fun p y => f.1 p = h.1 y) : value U f = h.1 x :=
    tendsto_nhds_unique (((tendsto_value U f).congr' (equal h e)).mono_left (le_near u)) ((leaf.tendsto h).mono_left (le_near u))
  refine HasForm.norm_le conv mem u ?_ s
  clear s
  induction h with
  | zero h => rw [List.sum_eq_zero (List.forall_mem_map.2 fun a m => by simp [val 0 (h a m)])]; exact .zero
  | @term a c h k e r => simpa [val (c.re • h) e, monomial, cx, ← smul_smul] using HasForm.term (c * h.1 x) a.u k r
  | add _ _ a b => simpa using a.add b
  | congr _ e a => exact e.self_of_nhds ▸ a

theorem Sized.exists_linear {g : F.coords} {R} (size : Sized g R) (m : ℕ) : ∃ Λ : Jet n →ₗ[ℝ] F.Local (F.near F.z U),
    (∀ w c, A.JetLE x (m + 1) w c → ‖Λ w‖ ≤ c * (R * (F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2)))) ∧
    (∀ {Θ w} {f : F.coords} {h : Fn n}, HasForm A x (m + 1) Θ w → (Around A x fun p y => f.1 p = h.1 y) →
      Λ (times x h w) = F.co (F.near F.z U) (g * f) * F.cls (F.near F.z U) Θ) ∧
    ∀ {G : List (Term F (m + 1))} {w}, A.Presents x G w → F.cls (F.near F.z U) (poly g G) = Λ (jet w x) := by
  obtain ⟨pt, leaf, sub, reads, equal⟩ := exists_leaf conv mem
  obtain ⟨M⟩ := size.unit.nonempty_maps u leaf
  have pos := size.pos
  obtain ⟨Λ, eΛ⟩ : ∃ Λ : Jet n →ₗ[ℝ] _, ∀ w, Λ w = R • (F.co (F.near F.z U) (R⁻¹ • g) * M.Φ w.1 + M.Ψ w.2) :=
    ⟨R • (LinearMap.mulLeft ℝ (F.co (F.near F.z U) (R⁻¹ • g)) ∘ₗ M.Φ).coprod M.Ψ, fun _ => rfl⟩
  have prod {Θ w} {f : F.coords} {h : Fn n} (form : HasForm A x (m + 1) Θ w) (e : Around A x fun p y => f.1 p = h.1 y) :
      Λ (times x h w) = F.co (F.near F.z U) (g * f) * F.cls (F.near F.z U) Θ := by
    induction form with
    | zero => simp
    | add _ _ a b => rw [times_add, map_add, map_add, a, b, mul_add]
    | term c u k r =>
      rw [show times x h (c • hessProd k x) = c • jet (monomial h k) x by
        simp only [jet_monomial, times, Prod.smul_mk, by₁, by₂, map_smul, smul_comm _ c, Finset.smul_sum],
        eΛ, M.odd c (fun i => reads (r i)) (equal h e), smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_comm R, smul_inv_smul₀ pos.ne', mul_smul_comm]
  refine ⟨Λ, fun w c h => ?_, prod, fun {G w} h => ?_⟩
  · have d := size.unit.one
    grw [eΛ, norm_smul, norm_add_le_of_le (norm_mul_le_of_le (a₁ := F.co _ (R⁻¹ • g))
      (norm_X_le (R⁻¹ • g).2.one one_pos ⟨_, univ_mem, on_of_mem d.1⟩ ⟨_, univ_mem, on_of_mem d.2⟩) (M.even_le (h.val.mono sub)))
      (M.odd_le (m := m) (w := w.2) (h.one.mono sub) (h.two.mono sub) (h.both.mono sub)), Real.norm_of_nonneg pos.le]
    apply le_of_eq; ring
  suffices ∃ v, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 x] w ∧ F.cls (F.near F.z U) (poly g G) = Λ (jet v x) from let ⟨v, _, e, k⟩ := this; jet_congr e ▸ k
  rw [cls_poly]
  induction h with
  | zero h =>
    refine ⟨0, contDiff_const, .rfl, (List.sum_eq_zero (List.forall_mem_map.2 fun a m => ?_)).trans (by simp)⟩
    rw [co_congr (g := 0) ((equal 0 (h a m)).mono fun p e => by simp [e]), map_zero, zero_mul]
  | @term a c h k e r =>
    have s : ContDiff ℝ ∞ (monomial h k) := (smooth h).smul (closed_hessProd k).1
    obtain ⟨f, eq⟩ := exists_coord mem h
    refine ⟨c • monomial h k, s.const_smul c, .rfl, ?_⟩
    rw [jet_smul s, ← show times x h (c • hessProd k x) = c • jet (monomial h k) x by
        simp only [jet_monomial, times, Prod.smul_mk, by₁, by₂, map_smul, smul_comm _ c, Finset.smul_sum],
      prod (.term c a.u k r) eq, List.map_singleton, List.sum_singleton, map_smul, mul_smul_comm, ← smul_mul_assoc, ← map_smul, co_congr (g := c.re • (g * f))]
    filter_upwards [equal (c.re • h) e, equal h eq] with p a b
    simp [a, b, mul_left_comm]
  | add _ _ p q =>
    obtain ⟨⟨v, s, e, p⟩, w, t, f, q⟩ := And.intro p q
    exact ⟨v + w, s.add t, e.add f, by rw [List.map_append, List.sum_append, p, q, jet_add s t, map_add]⟩
  | congr _ e p => exact p.imp fun _ => .imp_right (.imp_left (·.trans e))

end
end FormsAsCovers.Near.Arch
