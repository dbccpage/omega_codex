import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace ZariskiClosure

variable {n : Type} [Fintype n] [DecidableEq n]

theorem entry_mem (i j : n) : (fun g : GL n ℂ => g.val i j) ∈ regularFunctionsGL n := Algebra.subset_adjoin (Or.inl ⟨i, j, rfl⟩)

theorem entry_inv_mem (i j : n) : (fun g : GL n ℂ => g⁻¹.val i j) ∈ regularFunctionsGL n := Algebra.subset_adjoin (Or.inr ⟨i, j, rfl⟩)

theorem const_mem (c : ℂ) : (fun _ : GL n ℂ => c) ∈ regularFunctionsGL n := (regularFunctionsGL n).algebraMap_mem c

theorem add_mem' {f f' : GL n ℂ → ℂ} (h : f ∈ regularFunctionsGL n) (h' : f' ∈ regularFunctionsGL n) : (fun g => f g + f' g) ∈ regularFunctionsGL n := add_mem h h'

theorem mul_mem' {f f' : GL n ℂ → ℂ} (h : f ∈ regularFunctionsGL n) (h' : f' ∈ regularFunctionsGL n) : (fun g => f g * f' g) ∈ regularFunctionsGL n := mul_mem h h'

theorem sum_mem' {ι : Type} [Fintype ι] {f : ι → GL n ℂ → ℂ} (h : ∀ i, f i ∈ regularFunctionsGL n) : (fun g => ∑ i, f i g) ∈ regularFunctionsGL n := by
  have e : (fun g => ∑ i, f i g) = ∑ i, f i := by funext g; simp
  rw [e]; exact sum_mem fun i _ => h i

theorem prod_mem' {ι : Type} [Fintype ι] {f : ι → GL n ℂ → ℂ} (h : ∀ i, f i ∈ regularFunctionsGL n) : (fun g => ∏ i, f i g) ∈ regularFunctionsGL n := by
  have e : (fun g => ∏ i, f i g) = ∏ i, f i := by funext g; simp
  rw [e]; exact prod_mem fun i _ => h i

theorem ind {P : (GL n ℂ → ℂ) → Prop} (h1 : ∀ i j, P fun g => g.val i j) (h2 : ∀ i j, P fun g => g⁻¹.val i j)
    (hc : ∀ c, P fun _ => c) (ha : ∀ f f', P f → P f' → P fun g => f g + f' g)
    (hm : ∀ f f', P f → P f' → P fun g => f g * f' g) : ∀ f ∈ regularFunctionsGL n, P f := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    exacts [h1 i j, h2 i j]
  | algebraMap c => exact hc c
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | mul x y _ _ hx hy => exact hm _ _ hx hy

theorem poly (p : MvPolynomial (n × n) ℂ) : (fun g : GL n ℂ => p.eval fun q => g.val q.1 q.2) ∈ regularFunctionsGL n := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using const_mem a
  | add p q hp hq => simpa only [map_add] using add_mem' hp hq
  | mul_X p q hp => simpa only [map_mul, MvPolynomial.eval_X] using mul_mem' hp (entry_mem q.1 q.2)

theorem eval_det (M : Matrix n n ℂ) : (MvPolynomial.eval fun q : n × n => M q.1 q.2) (mvPolynomialX n n ℂ).det = M.det := by
  rw [RingHom.map_det, mvPolynomialX_mapMatrix_eval]

theorem eval_adjugate (M : Matrix n n ℂ) (i j : n) :
    (MvPolynomial.eval fun q : n × n => M q.1 q.2) ((mvPolynomialX n n ℂ).adjugate i j) = M.adjugate i j := by
  have h := RingHom.map_adjugate (MvPolynomial.eval fun q : n × n => M q.1 q.2) (mvPolynomialX n n ℂ)
  rw [mvPolynomialX_mapMatrix_eval] at h
  exact congrFun (congrFun h i) j

theorem det_smul_inv (g : GL n ℂ) : g.val.det • g⁻¹.val = g.val.adjugate := by
  have h : g⁻¹.val * (g.val * g.val.adjugate) = g.val.adjugate := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [← h, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

theorem clear : ∀ f ∈ regularFunctionsGL n, ∃ (N : ℕ) (p : MvPolynomial (n × n) ℂ),
    ∀ g : GL n ℂ, g.val.det ^ N * f g = p.eval fun q => g.val q.1 q.2 := by
  refine ind (P := fun f => ∃ (N : ℕ) (p : MvPolynomial (n × n) ℂ),
    ∀ g : GL n ℂ, g.val.det ^ N * f g = p.eval fun q => g.val q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · exact fun i j => ⟨0, MvPolynomial.X (i, j), fun g => by simp⟩
  · refine fun i j => ⟨1, (mvPolynomialX n n ℂ).adjugate i j, fun g => ?_⟩
    rw [eval_adjugate, ← det_smul_inv, pow_one]; rfl
  · exact fun c => ⟨0, MvPolynomial.C c, fun g => by simp⟩
  · rintro f f' ⟨N, p, h⟩ ⟨N', p', h'⟩
    refine ⟨N + N', (mvPolynomialX n n ℂ).det ^ N' * p + (mvPolynomialX n n ℂ).det ^ N * p', fun g => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, eval_det, ← h, ← h']; ring
  · rintro f f' ⟨N, p, h⟩ ⟨N', p', h'⟩
    refine ⟨N + N', p * p', fun g => ?_⟩
    rw [map_mul, ← h, ← h']; ring

theorem vanish (D : Set (GL n ℂ)) : ∀ f ∈ regularFunctionsGL n, (∀ x ∈ D, f x = 0) → ∀ g ∈ zariskiClosureGL D, f g = 0 := by
  intro f hf h g hg
  obtain ⟨N, p, hp⟩ := clear f hf
  have h0 := hg p fun x hx => by rw [← hp, h x hx, mul_zero]
  rw [← hp] at h0
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hd)

theorem mem_zariskiClosureGL {D : Set (GL n ℂ)} {g : GL n ℂ} (h : ∀ f ∈ regularFunctionsGL n, (∀ x ∈ D, f x = 0) → f g = 0) : g ∈ zariskiClosureGL D :=
  fun p hp => h _ (poly p) hp

theorem span {m p : Type} [Fintype m] [Fintype p] (D : Set (GL n ℂ)) (T : GL n ℂ → Matrix m p ℂ)
    (hT : ∀ i j, (fun g => T g i j) ∈ regularFunctionsGL n) : ∀ g ∈ zariskiClosureGL D, T g ∈ Submodule.span ℂ (T '' D) := by
  classical
  intro g hg
  by_contra hn
  obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_notMem hn
  have e : (fun x => φ (T x)) = fun x => ∑ i, ∑ j, T x i j * φ (single i j 1) := by
    funext x
    conv_lhs => rw [matrix_eq_sum_single (T x)]
    simp only [map_sum, ← smul_eq_mul, ← map_smul, smul_single]
    simp
  have hr : (fun x => φ (T x)) ∈ regularFunctionsGL n := by
    rw [e]; exact sum_mem' fun i => sum_mem' fun j => mul_mem' (hT i j) (const_mem _)
  exact h0 (vanish D _ hr (fun x hx => hφ (Submodule.subset_span ⟨x, hx, rfl⟩)) g hg)

theorem comp (φ : GL n ℂ → GL n ℂ) (h1 : ∀ i j, (fun g => (φ g).val i j) ∈ regularFunctionsGL n) (h2 : ∀ i j, (fun g => (φ g)⁻¹.val i j) ∈ regularFunctionsGL n) :
    ∀ f ∈ regularFunctionsGL n, (fun g => f (φ g)) ∈ regularFunctionsGL n :=
  ind (P := fun f => (fun g => f (φ g)) ∈ regularFunctionsGL n) h1 h2 const_mem (fun _ _ => add_mem') fun _ _ => mul_mem'

theorem move (a b : GL n ℂ) : ∀ f ∈ regularFunctionsGL n, (fun g => f (a * g * b)) ∈ regularFunctionsGL n := by
  refine comp _ (fun i j => ?_) fun i j => ?_
  · simp only [Units.val_mul, Matrix.mul_apply]
    exact sum_mem' fun k => mul_mem' (sum_mem' fun l => mul_mem' (const_mem _) (entry_mem _ _)) (const_mem _)
  · simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact sum_mem' fun k => mul_mem' (const_mem _) (sum_mem' fun l => mul_mem' (entry_inv_mem _ _) (const_mem _))

theorem inv : ∀ f ∈ regularFunctionsGL n, (fun g => f g⁻¹) ∈ regularFunctionsGL n :=
  comp _ entry_inv_mem entry_mem

theorem continuous : ∀ f ∈ regularFunctionsGL n, Continuous f :=
  ind (fun i j => Units.continuous_val.matrix_elem i j) (fun i j => Units.continuous_coe_inv.matrix_elem i j)
    (fun _ => continuous_const) (fun _ _ => Continuous.add) fun _ _ => Continuous.mul

theorem group (D : Subgroup (GL n ℂ)) : ∃ G : Subgroup (GL n ℂ), (G : Set (GL n ℂ)) = zariskiClosureGL (D : Set (GL n ℂ)) := by
  refine ⟨⟨⟨⟨zariskiClosureGL (D : Set (GL n ℂ)), fun {x y} hx hy => ?_⟩, subset_zariskiClosureGL _ D.one_mem⟩, fun {x} hx => ?_⟩, rfl⟩
  · refine mem_zariskiClosureGL fun f hf h => ?_
    have h1 : ∀ d ∈ (D : Set (GL n ℂ)), f (x * d * 1) = 0 := fun d hd => by
      simpa using vanish _ _ (move 1 d f hf) (fun e he => h _ (D.mul_mem (D.mul_mem D.one_mem he) hd)) x hx
    simpa using vanish _ _ (move x 1 f hf) h1 y hy
  · exact mem_zariskiClosureGL fun f hf h => vanish _ _ (inv f hf) (fun e he => h _ (D.inv_mem he)) x hx

theorem isClosed (D : Set (GL n ℂ)) : IsClosed (zariskiClosureGL D) := by
  simp only [zariskiClosureGL, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (continuous _ (poly p)) continuous_const

theorem mem_conj (g : GL n ℂ) (K : Subgroup (GL n ℂ)) :
    ∀ x ∈ zariskiClosureGL (K : Set (GL n ℂ)), g * x * g⁻¹ ∈ zariskiClosureGL (conj g K : Set (GL n ℂ)) :=
  fun x hx => mem_zariskiClosureGL fun f hf h => vanish _ _ (move g g⁻¹ f hf) (fun e he => h _ ⟨e, he, rfl⟩) x hx

theorem alg_conj (g : GL n ℂ) (H : Subgroup (GL n ℂ)) (hH : IsAlg H) : IsAlg (conj g H) := by
  intro x hx
  refine ⟨g⁻¹ * x * g, hH (mem_zariskiClosureGL fun f hf h => vanish _ _ (move g⁻¹ g f hf) ?_ x hx), by simp [mul_assoc]⟩
  rintro _ ⟨e, he, rfl⟩
  simpa [mul_assoc] using h e he

theorem compact (D : Set (GL n ℂ)) (B : ℝ) (hD : IsClosed D)
    (hB : ∀ g ∈ D, ∀ i j, ‖g.val i j‖ ≤ B ∧ ‖g⁻¹.val i j‖ ≤ B) : IsCompact D := by
  have hS : IsCompact (X := Matrix n n ℂ) (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine ((Units.isClosedEmbedding_embedProduct (α := Matrix n n ℂ)).isCompact_preimage
    (hS.prod (hS.image MulOpposite.continuous_op))).of_isClosed_subset hD fun g hg => ⟨fun i _ j _ => ?_, g⁻¹.val, fun i _ j _ => ?_, rfl⟩
  · exact mem_closedBall_zero_iff.2 (hB g hg i j).1
  · exact mem_closedBall_zero_iff.2 (hB g hg i j).2

theorem exists_poly {σ : Type} (a b : σ → ℂ) (f : MvPolynomial σ ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, q.eval t = f.eval fun p => a p + t * b p := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', fun t => by simp [hp, hq]⟩
  | mul_X p s hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨p' * (Polynomial.C (a s) + Polynomial.X * Polynomial.C (b s)), fun t => by
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, hp,
        map_mul, MvPolynomial.eval_X]⟩

theorem one_add_pow (x : Matrix n n ℂ) (hx : x * x = 0) (k : ℕ) : (1 + x) ^ k = 1 + (k : ℂ) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hx, smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul,
      add_assoc]

theorem line (H : Subgroup (GL n ℂ)) (g g' : GL n ℂ) (t : ℂ) (hH : IsAlg H) (hg : g ∈ H)
    (hx : (g.val - 1) * (g.val - 1) = 0) (ht : g'.val - 1 = t • (g.val - 1)) : g' ∈ H := by
  refine hH fun f hf => ?_
  obtain ⟨q, hq⟩ := exists_poly (fun p : n × n => (1 : Matrix n n ℂ) p.1 p.2) (fun p => (g.val - 1) p.1 p.2) f
  have h0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_)
    rintro _ ⟨k, rfl⟩
    have h := hf _ (H.pow_mem hg k)
    have e := one_add_pow _ hx k
    rw [add_sub_cancel] at e
    rw [Units.val_pow_eq_pow_val, e] at h
    exact (hq k).trans h
  have e : g'.val = 1 + t • (g.val - 1) := by rw [← ht, add_sub_cancel]
  have h := hq t
  rw [h0, Polynomial.eval_zero] at h
  rw [e]
  exact h.symm

end ZariskiClosure

theorem zariskiClosureProperties_holds : St_Zar where
  clear := ZariskiClosure.clear
  poly := ZariskiClosure.poly
  vanish := ZariskiClosure.vanish
  span := ZariskiClosure.span
  move := ZariskiClosure.move
  inv := ZariskiClosure.inv
  continuous := ZariskiClosure.continuous
  group := ZariskiClosure.group
  isClosed := ZariskiClosure.isClosed
  mem_conj := ZariskiClosure.mem_conj
  alg_conj := ZariskiClosure.alg_conj
  compact := ZariskiClosure.compact
  line := ZariskiClosure.line

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
