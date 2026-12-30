import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.WeilNumber

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Filter Scheme Scheme.Hom Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable {V ι M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Field M] {A : Torus V ι} {Λ L : Submodule ℤ V} [Λ.IsLattice ℚ] [L.IsLattice ℚ]
  {H G : Matrix ι ι ℂ} {P : QPlace} {p : ℕ}

theorem LeAt.exists_coprime (h : LeAt p Λ L) : ∃ k : ℕ, k.Coprime p ∧ ∀ a ∈ Λ, k • a ∈ L := by
  obtain ⟨r, g, top⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.IsLattice.fg (A := ℚ) (M := Λ))
  choose k c m using fun i => Tame.mem_iff.1 (h (g i) (top.le (Submodule.subset_span ⟨i, rfl⟩)))
  refine ⟨∏ i, k i, .prod_left fun i _ => c i, top.ge.trans (c := L.comap ((∏ i, k i) • LinearMap.id)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))⟩
  show (∏ i, k i) • g i ∈ L
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_nsmul]; exact nsmul_mem (m i) _

theorem Torus.covol_eq_det (A : Torus V ι) (u : V ≃ₗ[ℚ] V) (l : Λ ≤ L) (h : ∀ a, a ∈ L ↔ u a ∈ Λ) : A.covol Λ = |u.toLinearMap.det| * A.covol L := by
  obtain ⟨n, b, e, -⟩ := A.exists_basis (Λ := L)
  have f : Λ = .span ℤ (Set.range (b.map u)) := by
    rw [Basis.coe_map, Set.range_comp]
    refine .trans ?_ (Submodule.map_span (u.restrictScalars ℤ).toLinearMap _)
    ext x; obtain ⟨x, rfl⟩ := u.surjective x; simp [← e, h]
  rw [covol_of_le l, ← Rat.cast_natCast, AddSubgroup.relIndex_eq_abs_det _ _ l (b.map u) b (by rw [← Submodule.span_int_eq_addSubgroupClosure, ← f])
    (by rw [← Submodule.span_int_eq_addSubgroupClosure, ← e]), Basis.coe_map, ← u.coe_coe, b.det_comp, b.det_self, mul_one]

variable [A.Algebraic]

theorem Model.exists_frob_zero (X : Model A Λ P) (Y : Model A L P) (l : LeAt P.p Λ L) (g : LeAt P.p L Λ) :
    ∃ (k : ℕ) (φ : X.fibre.Hom Y.fibre), k.Coprime P.p ∧ φ.Is (k • ·) ∧ φ.Frob 0 := by
  obtain ⟨k, c, l⟩ := l.exists_coprime; obtain ⟨j, d, g⟩ := g.exists_coprime
  obtain ⟨φ, a⟩ := X.exists_is Y (.scalar A k) (by simpa [Nat.cast_smul_eq_nsmul])
  obtain ⟨ψ, b⟩ := Y.exists_is X (.scalar A j) (by simpa [Nat.cast_smul_eq_nsmul])
  exact ⟨k, φ, c, by simpa [Is, Nat.cast_smul_eq_nsmul] using a,
    .of_inverse (ψ := ψ) (c.mul_left d) (ext_tame (by simp [a.eq, b.eq, Nat.cast_smul_eq_nsmul]))⟩

open Classical in
theorem Model.isUnit_of_comp {X : Model A Λ P} {Y : Model A L P} {φ : X.Hom Y.toScheme} {ψ : Y.fibre.Hom X.fibre} {k : ℕ} (c : k.Coprime P.p)
    (e : ψ.comp (φ.map P.res) = k • .id _) : IsUnit (jacobian φ.germ) := by
  have u := X.fibre.law.isUnit_mul_nat c
  rw [← Germ.comp_id (Law.mul ..), ← id_germ X.fibre, ← nsmul_germ, ← e, comp_germ, Germ.jacobian_comp, map_germ, Germ.jacobian_map] at u
  exact (isUnit_iff_isUnit_det _).2 (.of_map P.res _ (by rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (isUnit_of_mul_isUnit_right u)))

theorem Model.exists_log_eq (X : Model A Λ P) (Y : Model A L P) (l : Λ ≤ L) (g : LeAt P.p L Λ) : ∃ Z : Model A L P, Z.log = X.log := by
  classical
  obtain ⟨j, c, g⟩ := g.exists_coprime
  obtain ⟨φ, a⟩ := X.exists_extends Y (.id A) l
  obtain ⟨ψ, b⟩ := Y.exists_is X (.scalar A j) (by simpa [Nat.cast_smul_eq_nsmul])
  obtain ⟨Z, e, -⟩ := Y.exists_change φ.germ (isUnit_of_comp (ψ := ψ) c (ext_tame (by simp [-map_addr, a.is.eq, b.eq, Nat.cast_smul_eq_nsmul]))) a.overNumberField
  exact ⟨Z, by rw [e, a.log]; simp⟩

theorem Model.norm_le_of_states {X : Model A Λ P} (α : A.Action M) {x : M} {φ : X.fibre.Hom X.fibre} (is : φ.Is (α.act x)) (a : A.Ample Λ H) (dg : H.IsDiag)
    {c : ℕ} (z : 0 < c) (h : ∀ d : X.fibre.State, (d.push φ).cls H ≤ c * d.cls H) (i) : ‖toC (α.type i x)‖ ^ 2 ≤ c := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w, diagonal w = H := ⟨_, dg.diagonal_diag⟩
  have l (j) (d : X.fibre.State) : (d.push (φ ^ j)).cls (diagonal w) ≤ c ^ j * d.cls (diagonal w) := by
    induction j with
    | zero => rw [pow_zero, ← d.sys_eq _ a, Hom.one_def, id_sys, d.Θ_eq a]; simp
    | succ j ih => rw [pow_succ', Hom.mul_def, d.push_comp, pow_succ', mul_assoc]; exact (h _).trans (by gcongr)
  by_contra! big
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt (2 ^ Fintype.card ι) ((one_lt_div (Nat.cast_pos.2 z)).2 big)
  obtain ⟨G, e⟩ : ∃ G, G = c ^ j • diagonal w + (α.toHom (x ^ j)).cls (diagonal w) := ⟨_, rfl⟩
  have b := a.nsmul (pow_pos z j)
  obtain ⟨k, y, v⟩ := (e ▸ b.rational.add (a.rational.pull (α.toHom (x ^ j)).emb_map) : A.Rational G).exists_divisible Λ 24 (by simp)
  have g : A.Ample Λ (k • G) := ⟨Nat.cast_smul_eq_nsmul ℝ k G ▸ .smul (e ▸ b.1.add_posSemidef (a.1.posSemidef.conjTranspose_mul_mul_same _)) (Nat.cast_pos.2 y), v⟩
  have deg := (isogeny_nsmul X.fibre one_pos).degree rfl
  have := (le_mul_of_one_le_left (Torus.vol_pos g.1).le (Nat.one_le_cast.2 deg.1)).trans <| deg.mul_vol_le rfl ((b.nsmul two_pos).nsmul y) g fun d => by
    have := l j d
    rw [Is.cls (u := α.toHom (x ^ j)) (by simpa using is.pow j) a.rational] at this
    rw [one_smul, id_sys, d.Θ_eq g, d.Θ_eq ((b.nsmul two_pos).nsmul y), e]
    simp only [map_nsmul, map_add]; gcongr; simp; linarith
  have f : G = diagonal (fun i => ((1 + (‖toC (α.type i x)‖ ^ 2 / c) ^ j : ℝ) : ℂ)) * (c ^ j • diagonal w) := by
    simp only [e, Torus.Hom.cls, Torus.Action.toHom_mat, diagonal_map (map_zero toC), diagonal_conjTranspose, ← diagonal_smul, diagonal_mul_diagonal, diagonal_add]
    have : (c : ℂ) ≠ 0 := by simp [z.ne']
    congr 1; ext i; simp [← Complex.mul_conj', div_pow]; field_simp; ring
  rw [Torus.vol_nsmul k, Torus.vol_nsmul k, Torus.vol_nsmul 2, mul_le_mul_iff_right₀ (by positivity), Torus.vol, f, det_mul, det_diagonal, ← Complex.ofReal_prod,
    Complex.re_ofReal_mul, mul_left_comm] at this
  have := (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {i}) (fun _ _ => by positivity) fun i _ _ => le_add_of_nonneg_right (by positivity)).trans
    (le_of_mul_le_mul_right this (Torus.vol_pos b.1))
  rw [Finset.prod_singleton] at this; linarith

end SteinbergForms.Abelian
