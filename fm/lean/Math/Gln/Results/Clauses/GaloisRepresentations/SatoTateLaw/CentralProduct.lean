import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.CentralProduct

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem norm_le_one {G L : Subgroup (GL n ℂ)} {ν : GL n ℂ → ℂ} (N : G →* ℂ) (hN : ∀ g : G, N g = ν g) (hν : Continuous ν)
    (hL : IsCompact (L : Set (GL n ℂ))) (k : G) (hk : k.val ∈ L) : ‖N k‖ ≤ 1 := by
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hν.continuousOn
  by_contra h
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt B (not_le.1 h)
  have h1 := hB (k ^ a : G).val (by simpa using L.pow_mem hk a)
  rw [← hN, map_pow, norm_pow] at h1
  exact absurd ha (not_lt.2 h1)

theorem norm_eq_one {G L : Subgroup (GL n ℂ)} {ν : GL n ℂ → ℂ} (N : G →* ℂ) (hN : ∀ g : G, N g = ν g) (hν : Continuous ν)
    (hL : IsCompact (L : Set (GL n ℂ))) (k : G) (hk : k.val ∈ L) : ‖N k‖ = 1 := by
  have h1 := norm_le_one N hN hν hL k hk
  have h2 := norm_le_one N hN hν hL k⁻¹ (by simpa using hk)
  have h3 : ‖N k‖ * ‖N k⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [norm_nonneg (N k), norm_nonneg (N k⁻¹)]

def phase (y : ℝ) (α : ℂ) : ℂ := Complex.exp (((y * Real.log ‖α‖ : ℝ) : ℂ) * Complex.I)

theorem phase_mult (y : ℝ) : IsMult (phase y) := by
  refine ⟨by simp [phase], fun α hα β hβ => ?_⟩
  rw [phase, phase, phase, ← Complex.exp_add, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hβ)]
  congr 1
  push_cast
  ring

theorem norm_phase (y : ℝ) (α : ℂ) : ‖phase y α‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem exists_phase {t z : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ ≠ 1) (hz : ‖z‖ = 1) : ∃ y, phase y t = z := by
  have hl : Real.log ‖t‖ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.2 h0) h1
  refine ⟨Complex.arg z / Real.log ‖t‖, ?_⟩
  rw [phase, div_mul_cancel₀ _ hl]
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at this

theorem unit_mult : IsMult fun α : ℂ => α / ‖α‖ := by
  refine ⟨by simp, fun α _ β _ => ?_⟩
  simp only [norm_mul, Complex.ofReal_mul]
  rw [div_mul_div_comm]

theorem part_scalar (P : St_Part) {ψ : ℂ → ℂ} {M s : Matrix m m ℂ} {l : ℂ} (h : IsPart ψ M s) (hl : ∀ α ∈ M.charpoly.roots, ψ α = l) :
    s = l • 1 := by
  have h1 : IsPart (fun _ => l) M s := P.congr hl h
  have h2 : IsPart (fun _ => l) M (l • (1 : Matrix m m ℂ)) := fun α k v _ => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (P.existsUnique _ M).unique h1 h2

theorem part_mem (Jo : St_Jordan) {G : Subgroup (GL n ℂ)} (hG : IsAlg G) {ψ : ℂ → ℂ} (hψ : IsMult ψ) {g s : GL n ℂ} (hg : g ∈ G)
    (h : IsPart ψ g.val s.val) : s ∈ G := by
  refine hG (zariskiClosure_subset_of_subset ?_ (Jo.mem g s hψ h))
  rintro _ ⟨k, rfl⟩
  exact subset_zariskiClosureGL _ (G.pow_mem hg k)

theorem part_char (P : St_Part) (Jo : St_Jordan) {G : Subgroup (GL n ℂ)} {ν : GL n ℂ → ℂ} (N : G →* ℂ) (hN : ∀ g : G, N g = ν g)
    (hν : ν ∈ regularFunctionsGL n) {ψ : ℂ → ℂ} (hψ : IsMult ψ) (g s : G) (h : IsPart ψ g.val.val s.val.val) : N s = ψ (N g) := by
  let T : G →* Matrix Unit Unit ℂ := (Matrix.scalar Unit : ℂ →+* Matrix Unit Unit ℂ).toMonoidHom.comp N
  have hT : ∀ x, T x = diagonal fun _ => N x := fun _ => rfl
  have h1 := Jo.map T g s (fun i j => ⟨ν, hν, fun x => by rw [hT, ← hN]; exact diagonal_apply_eq _ _⟩) hψ h
  rw [hT, hT] at h1
  have h2 := (P.existsUnique _ _).unique h1 (P.diagonal ψ fun _ : Unit => N g)
  simpa using congrFun (congrFun h2 ()) ()

theorem isClosed_alg (Z : St_Zar) {G : Subgroup (GL n ℂ)} (hG : IsAlg G) : IsClosed (G : Set (GL n ℂ)) := by
  have : zariskiClosureGL (G : Set (GL n ℂ)) = G := Set.Subset.antisymm hG (subset_zariskiClosureGL _)
  rw [← this]
  exact Z.isClosed _

section Blocks

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {Q : ∀ i, Matrix (Fin (d i + 1)) m ℂ} {J : ∀ i, Matrix m (Fin (d i + 1)) ℂ}

theorem commute_of_scalar {S : Set (Matrix m m ℂ)} (B : IsBlocks S Q J) {x y : Matrix m m ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ i, ∃ l : ℂ, Q i * x * J i = l • 1) : x * y = y * x := by
  choose l hl using h
  have h1 : ∀ i, J i * Q i * x = l i • (J i * Q i) := fun i => by
    calc J i * Q i * x = J i * (Q i * J i) * Q i * x := by rw [B.same, Matrix.mul_one]
      _ = J i * Q i * (J i * Q i * x) := by simp only [Matrix.mul_assoc]
      _ = J i * (Q i * x * J i) * Q i := by rw [B.comm i x hx]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h2 : x = ∑ i, l i • (J i * Q i) := by
    rw [← Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, B.total, Matrix.one_mul]
  rw [h2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, B.comm i y hy]

theorem scalar_of_commute {p : Type} [Fintype p] [DecidableEq p] {S : Set (Matrix p p ℂ)} (hS : Submodule.span ℂ S = ⊤) {x : Matrix p p ℂ}
    (h : ∀ y ∈ S, y * x = x * y) : ∃ l : ℂ, x = l • 1 := by
  have h1 : ∀ y, y * x = x * y := fun y => by
    have hy : y ∈ Submodule.span ℂ S := hS ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
    | smul c y _ hy => rw [Matrix.smul_mul, Matrix.mul_smul, hy]
  obtain ⟨l, hl⟩ := Matrix.mem_range_scalar_of_commute_single (M := x) fun i j _ => h1 _
  exact ⟨l, by rw [← hl, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

variable {G L : Subgroup (GL n ℂ)} {R : GL n ℂ → Matrix m m ℂ} {T : ∀ i, G →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}

theorem span_range (hL : L ≤ G) (B : IsBlocks (R '' (L : Set (GL n ℂ))) Q J) (i : ι)
    (hT : ∀ k : G, k.val ∈ L → T i k = Q i * R k.val * J i) : Submodule.span ℂ (Set.range (T i)) = ⊤ := by
  refine top_le_iff.1 (B.full i ▸ Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact ⟨⟨l, hL hl⟩, hT _ hl⟩

theorem blocks_sub {K : Type} (j : K → GL n ℂ) (hL : L ≤ G) (B : IsBlocks (R '' (L : Set (GL n ℂ))) Q J)
    (hT : ∀ i, ∀ k : G, k.val ∈ L → T i k = Q i * R k.val * J i) (hj : ∀ k, j k ∈ L)
    (hd : ∀ l ∈ L, ∃ k, ∃ c ∈ L, l = j k * c ∧ ∀ u ∈ L, c * u = u * c) : IsBlocks (Set.range fun k => R (j k)) Q J := by
  refine ⟨B.same, B.other, B.total, fun i => ?_, fun i => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact B.comm i _ ⟨j k, hj k, rfl⟩
  · refine top_le_iff.1 (B.full i ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨k, c, hc, e, hz⟩ := hd l hl
    obtain ⟨t, ht⟩ := scalar_of_commute (B.full i) (x := T i ⟨c, hL hc⟩) (by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have h1 := hT i ⟨u, hL hu⟩ hu
      show Q i * R u * J i * _ = _ * (Q i * R u * J i)
      rw [← h1, ← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext (hz u hu).symm)
    have h2 : (⟨l, hL hl⟩ : G) = ⟨j k, hL (hj k)⟩ * ⟨c, hL hc⟩ := Subtype.ext e
    have h3 := hT i ⟨l, hL hl⟩ hl
    have h4 := hT i ⟨j k, hL (hj k)⟩ (hj k)
    have h5 : Q i * R l * J i = t • (Q i * R (j k) * J i) := by
      rw [← h3, ← h4, h2, map_mul, ht, Matrix.mul_smul, Matrix.mul_one]
    show Q i * R l * J i ∈ Submodule.span ℂ _
    rw [h5]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨k, rfl⟩, rfl⟩)

theorem central (Z : St_Zar) (P : St_Part) (Jo : St_Jordan) (hG : IsAlg G) (good : IsGood G L) {ν : GL n ℂ → ℂ} (N : G →* ℂ)
    (hN : ∀ g : G, N g = ν g) (hν : ν ∈ regularFunctionsGL n) (hR : ∀ g h, R (g * h) = R g * R h) (hR' : Function.Injective R)
    (B : IsBlocks (R '' (L : Set (GL n ℂ))) Q J) (hreg : ∀ i, IsReg (T i))
    (hT : ∀ i, ∀ k : G, k.val ∈ L → T i k = Q i * R k.val * J i) (f : G) (hf : ‖N f‖ ≠ 1)
    (pure : ∀ i, ∃ c : ℝ, ∀ α ∈ (T i f).charpoly.roots, ‖α‖ = c) (k : G) (hk : k.val ∈ L) :
    ∃ c : G, c.val ∈ L ∧ N c = N k ∧ ∀ u ∈ L, c.val * u = u * c.val := by
  have h0 : N f ≠ 0 := ((Group.isUnit f).map N).ne_zero
  obtain ⟨y, hy⟩ := exists_phase h0 hf (norm_eq_one N hN (Z.continuous ν hν) good.compact k hk)
  obtain ⟨s, hs⟩ := P.unit (ψ := phase y) f.val fun α _ => Complex.exp_ne_zero _
  have hsG : s ∈ G := part_mem Jo hG (phase_mult y) f.2 hs
  obtain ⟨h, hh, into⟩ := good.into (Subgroup.zpowers s).topologicalClosure
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem hsG) (isClosed_alg Z hG))
    (P.compact f.val s (fun α _ => norm_phase y α) hs)
  have hc := into s (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers s))
  let s' : G := ⟨s, hsG⟩
  let h' : G := ⟨h, hh⟩
  have hc' : (h' * s' * h'⁻¹).val ∈ L := hc
  refine ⟨h' * s' * h'⁻¹, hc', ?_, fun u hu => hR' ?_⟩
  · rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul,
      part_char P Jo N hN hν (phase_mult y) f s' hs, hy]
  · rw [hR, hR u]
    refine commute_of_scalar B ⟨_, hc', rfl⟩ ⟨u, hu, rfl⟩ fun i => ?_
    obtain ⟨c, hp⟩ := pure i
    have h1 := part_scalar P (Jo.map (T i) f s' (hreg i) (phase_mult y) hs)
      (l := Complex.exp (((y * Real.log c : ℝ) : ℂ) * Complex.I)) fun α hα => by rw [phase, hp α hα]
    refine ⟨Complex.exp (((y * Real.log c : ℝ) : ℂ) * Complex.I), ?_⟩
    rw [← hT i _ hc', map_mul, map_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← map_mul, mul_inv_cancel, map_one]

end Blocks

theorem char_unitary (P : St_Part) (Jo : St_Jordan) {G : Subgroup (GL n ℂ)} (T : G →* Matrix m m ℂ) (hT : IsReg T) (f g x : G) (c : ℝ)
    (h : IsPart (fun α : ℂ => α / ‖α‖) f.val.val (g * x * g⁻¹).val.val) (pure : ∀ α ∈ (T f).charpoly.roots, ‖α‖ = c) :
    (T f).trace / c = (T x).trace := by
  have h1 := P.trace (Jo.map T f _ hT unit_mult h)
  rw [map_mul, Matrix.trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul] at h1
  rw [h1, Matrix.trace_eq_sum_roots_charpoly, Multiset.map_congr rfl (g := fun α => α * (c : ℂ)⁻¹) fun α hα => by
    rw [pure α hα, div_eq_mul_inv], Multiset.sum_map_mul_right, Multiset.map_id', div_eq_mul_inv]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.CentralProduct
