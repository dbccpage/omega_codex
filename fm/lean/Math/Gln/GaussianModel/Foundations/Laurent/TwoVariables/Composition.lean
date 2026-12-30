import Gln.GaussianModel.Foundations.Laurent.TwoVariables.VariableExchange

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology Eval

variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {φ : F →ₒ F'} {s u : Scalar (Ser F')} {X : Ser (Ser F)} {x : F} {a b r : ℝ} {i j k l : ℤ}

theorem eval_C_smul {w : Scalar (Ser F)} (p : 0 < ord s) (q : 0 < ord u) (h : X ∈ plane F) :
    eval φ s u (C.scalar w • X) = (subst s).scalar ((map φ).scalar w) • eval φ s u X := by simp [Algebra.smul_def, eval_mul, p, q, h]

theorem eval_map_C_smul {w : Scalar (Ser F)} (p : 0 < ord s) (q : 0 < ord u) (h : X ∈ plane F) :
    eval φ s u ((map C).scalar w • X) = (subst u).scalar ((map φ).scalar w) • eval φ s u X := by simp [Algebra.smul_def, eval_mul, p, q, h]

theorem eval_zpow_smul (p : 0 < ord s) (q : 0 < ord u) (h : X ∈ plane F) : eval φ s u (t (Ser F) ^ k • X) = u ^ k • eval φ s u X := by
  simpa [q] using eval_map_C_smul (φ := φ) (w := t F ^ k) p q h

protected theorem Scales.eval {ψ : Ser F' →ₒ Ser F''} {χ : F →ₒ F''} (c : Scales ψ r) (e : ∀ x, ψ (C (φ x)) = C (χ x)) (h : X ∈ plane F) :
    ψ (eval φ s u X) = eval χ (ψ.scalar s) (ψ.scalar u) X := by
  have := c.adic
  have p (s) : place (ψ.scalar s) = ψ.scalar (place s) := by
    have : 0 < ord (ψ.scalar s) ↔ 0 < ord s := by rw [← Int.cast_pos (R := ℝ), c.ord]; simp [c.pos]
    simp [place, this, apply_ite ψ.scalar]
  exact ((adic₂_eval φ s u).comp ψ).eq (adic₂_eval ..) h (by simp [e, p])

theorem map_eval (ψ : F' →ₒ F'') (h : X ∈ plane F) : map ψ (eval φ s u X) = eval (ψ.comp φ) ((map ψ).scalar s) ((map ψ).scalar u) X :=
  (scales_map ψ).eval (by simp) h

theorem subst_eval (w) (h : X ∈ plane F) : subst w (eval φ s u X) = eval φ ((subst w).scalar s) ((subst w).scalar u) X := by
  by_cases p : 0 < ord w
  · exact (scales_subst p).eval (by simp) h
  · simp [subst_of_not_ord_pos p]

theorem eval_map {ψ : F' →ₒ F''} {s u} (h : X ∈ plane F) : eval ψ s u (map (map φ) X) = eval (ψ.comp φ) s u X := by
  simp [eval_eq_adicSum, h, plane_series, plane_coeff]

theorem exists_dominant (h : X ∈ plane F) (z : X ≠ 0) : ∃ (i j : ℤ) (N : ℕ), (∀ b, X ∈ Val b ↔ b ≤ j) ∧
    ∀ {F' : Type} [OpField F'] (φ : F →ₒ F') {s u}, 0 < ord s → N * ord s < ord u → ∀ c, eval φ s u X ∈ Val c ↔ c ≤ (i * ord s + j * ord u : ℤ) := by
  obtain ⟨j, y, v⟩ := exists_order (plane_series h) z
  obtain ⟨i, z, w⟩ := exists_order (plane_coeff h) y
  obtain ⟨m, k⟩ := exists_val₂ h
  obtain ⟨N, n⟩ := exists_nat_ge (i - m)
  refine ⟨i, j, N, v, fun φ s u p l c => ?_⟩
  have q : 0 < ord u := lt_of_le_of_lt (by positivity) l
  have A := Val.succ_of_lt (n := i * ord s + j * ord u) (Val₂.eval (φ := φ) (Val₂.sub_sum ⟨(v j).2 le_rfl, k.2⟩ (j + 1)) p q) (by norm_cast; nlinarith)
  have B := Val.succ_of_lt (n := i * ord s + j * ord u) (Val₂.eval (φ := φ) (Val₂.zpow_smul (n := j) (Val₂.C (Val.sub_sum ((w i).2 le_rfl) (i + 1)))) p q)
    (by norm_cast; linarith)
  have D := add_mem A B
  have I (n : ℤ) : Finset.Ico n (n + 1) = {n} := by grind
  rw [← map_add, I, I, Finset.sum_singleton, Finset.sum_singleton, map_sub C, smul_sub, sub_add_sub_cancel, ← monomial₂, map_sub] at D
  have M (c) : eval φ s u (monomial₂ i j (coeff i (coeff j X))) ∈ Val c ↔ c ≤ (i * ord s + j * ord u : ℤ) := by
    have e (c) : C (φ (coeff i (coeff j X))) ∈ Val c ↔ c ≤ 0 :=
      ⟨fun v => not_lt.1 fun l => z (φ.injective (by simpa using Val.coeff_eq_zero (n := 0) v (by simpa))), Val.mono Val.C⟩
    simp [p, q, e, zpow_ne_zero i (ne_zero_of_ord p), zpow_ne_zero j (ne_zero_of_ord q)]
  refine ⟨fun v => ?_, fun l => by simpa only [sub_add_cancel] using add_mem (Val.mono D (by linarith)) ((M c).2 l)⟩
  have := (M _).1 (sub_sub_cancel (eval φ s u X) _ ▸ Val.sub_min v D)
  exact (min_le_iff.1 this).resolve_right (by linarith)

theorem exists_eval_notMem (h : X ∈ plane F) (k : X ∉ Val b) : ∃ N : ℕ,
    ∀ {F' : Type} [OpField F'] (φ : F →ₒ F') {s u}, 0 < ord s → N * ord s < ord u → eval φ s u X ∉ Val (b * ord u) := by
  obtain ⟨i, j, N, v, e⟩ := exists_dominant h (by rintro rfl; simp at k)
  rw [v, not_le, ← sub_pos] at k
  obtain ⟨M, m⟩ := exists_nat_ge (max (N : ℝ) (i / (b - j)))
  rw [max_le_iff, div_le_iff₀ k, Nat.cast_le] at m
  refine ⟨M, fun φ s u p l => ?_⟩
  rw [e φ p (by grw [m.1]; exact l)]
  rify at p l ⊢; nlinarith [m.2]

theorem Val₂.monomial_smul {w : Scalar (Ser F)} (h : X ∈ Val₂ a b) : (C.scalar w * t (Ser F) ^ k) ^ i • X ∈ Val₂ (ord w * i + a) (k * i + b) := by
  rw [mul_zpow, mul_smul, ← map_zpow₀, ← zpow_mul]
  exact Val₂.mono (Val₂.C_smul (Val₂.zpow_smul h)) (by simp [mul_comm]) (by simp [add_comm])

theorem Val₂.eval_monomials (h : X ∈ Val₂ a b) (y : s ≠ 0) (z : u ≠ 0) (p : 0 ≤ ord s) (q : 0 ≤ ord u) (hk : 0 < k) (hl : 0 < l) :
    eval (C.comp φ) (C.scalar s * t _ ^ k) (C.scalar u * t _ ^ l) X ∈ Val₂ (ord s * a + ord u * b) (k * a + l * b) := by
  rw [eval_eq_adicSum (Val₂.plane h), place_eq (by simpa [y, zpow_ne_zero]), place_eq (by simpa [z, zpow_ne_zero])]
  refine Val₂.adicSum fun n => ?_
  by_cases! o : n.1 < a ∨ n.2 < b
  · simp [Val₂.coeff_eq_zero h o]
  rw [mul_smul]
  apply Val₂.mono (Val₂.monomial_smul (Val₂.monomial_smul (Val₂.C Val.C))) _ _ <;> grw [add_zero, o.1, o.2]

theorem eval_eval {ψ : F' →ₒ F''} {v w} (h : X ∈ plane F) (y : s ≠ 0) (z : u ≠ 0) (p : 0 ≤ ord s) (q : 0 ≤ ord u) (hk : 0 < k) (hl : 0 < l)
    (hv : 0 < ord v) (hw : 0 < ord w) : eval ψ v w (eval (C.comp φ) (C.scalar s * t _ ^ k) (C.scalar u * t _ ^ l) X) =
      eval (ψ.comp φ) ((subst v).scalar ((map ψ).scalar s) * w ^ k) ((subst v).scalar ((map ψ).scalar u) * w ^ l) X := by
  refine Adic₂.eq (f := fun X => eval ψ v w (eval (C.comp φ) _ _ X)) (.of_linear (p := ord v * ord s + ord w * k) (q := ord v * ord u + ord w * l) 0
    (by positivity) (by positivity) fun a b X m => Val.mono (Val₂.eval (Val₂.eval_monomials m y z p q hk hl) hv hw) (by linarith)) (adic₂_eval ..) h fun i j x => ?_
  have n := ne_zero_of_ord hw
  rw [eval_monomial₂, eval_monomial₂, place_eq, place_eq, place_eq, place_eq]
  · simp only [mul_zpow, mul_smul, ← map_zpow₀, ← zpow_mul, OpHom.comp_apply]
    simp (disch := first | assumption | in_plane) only [eval_C_smul, eval_zpow_smul, eval_C_C]
  all_goals simp [y, z, n, hv, zpow_ne_zero]; positivity

theorem Val₂.subst_monomial {w : Scalar (Ser F)} (h : X ∈ Val₂ a b) (z : w ≠ 0) (o : 0 ≤ ord w) (hk : 0 < k) :
    subst (C.scalar w * t _ ^ k) X ∈ Val₂ (ord w * b + a) (k * b) := by
  rw [subst_eq_adicSum (by simpa [z, zpow_ne_zero]) (Val.series h.1)]
  refine Val₂.adicSum fun n => ?_
  by_cases! l : n < b
  · simp [Val.coeff_eq_zero h.1 l]
  exact Val₂.mono (Val₂.monomial_smul (Val₂.C (h.2 n))) (by grw [l]) (by grw [l, add_zero])

theorem eval_subst {w : Scalar (Ser F)} (h : X ∈ plane F) (z : w ≠ 0) (o : 0 ≤ ord w) (hk : 0 < k) (p : 0 < ord s) (q : 0 < ord u) :
    eval φ s u (subst (C.scalar w * t _ ^ k) X) = eval φ s ((subst s).scalar ((map φ).scalar w) * u ^ k) X := by
  refine Adic₂.eq (f := fun X => eval φ s u (subst _ X)) (.of_linear (p := ord s) (q := ord s * ord w + ord u * k) 0
    (by positivity) (by positivity) fun a b X m => Val.mono (Val₂.eval (Val₂.subst_monomial m z o hk) p q) (by linarith)) (adic₂_eval ..) h fun i j x => ?_
  rw [eval_monomial₂, place_eq p, place_eq (by simp [z, p, ne_zero_of_ord q, zpow_ne_zero]; positivity), monomial₂, hom_smul, map_zpow₀,
    subst_t (by simpa [z, zpow_ne_zero]), subst_C, mul_zpow, mul_smul, ← map_zpow₀, ← zpow_mul, eval_C_smul p q (by in_plane), eval_zpow_smul p q (by in_plane),
    eval_C p (by is_series)]
  simp [p, smul_smul, mul_zpow, ← zpow_mul]; congr 1; ring

end GaussianFoundations.Laurent.Ser
