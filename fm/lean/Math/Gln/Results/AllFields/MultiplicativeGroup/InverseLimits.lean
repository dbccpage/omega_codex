import Gln.Results.AllFields.WeightFiltration.Defs
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.InverseLimitRetraction

set_option autoImplicit false

noncomputable section

open Function TensorProduct

namespace MainClauses.ArithmeticGeometry.Mixed.GmLimit

theorem subquotient {G K : Type} [Field K] {A B C : OperatorSpace G K} (φ : A.V →ₗ[K] B.V) (ψ : C.V →ₗ[K] B.V) (hφ : A.IsMap B φ) (hψ : C.IsMap B ψ)
    (i : Injective φ) (h : ∀ x, ∃ y, ψ y = φ x) : A.IsSubquotient C := by
  obtain ⟨r, hr⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have e (x) : r (φ x) = x := LinearMap.congr_fun hr x
  refine ⟨(LinearMap.range φ).comap ψ, _, r ∘ₗ ψ, top_unique fun x _ => ?_, rfl, fun g y ⟨x, hx⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := h x
    exact ⟨y, ⟨x, hy.symm⟩, (congrArg r hy).trans (e x)⟩
  · have w : φ (A.act g x) = ψ (C.act g y) := by rw [hφ, hψ, hx]
    exact ⟨⟨_, w⟩, by rw [LinearMap.comp_apply, LinearMap.comp_apply, ← w, ← hx, e, e]⟩

variable {G : Type} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem inj_baseChange {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ_[ℓ] M] [Module ℤ_[ℓ] N] (t : M →ₗ[ℤ_[ℓ]] N) (a : ℤ_[ℓ]) (ha : a ≠ 0)
    (h : ∀ x, t x = 0 → a • x = 0) : Injective (t.baseChange ℚ_[ℓ]) := by
  have := TowerLimits.flat (ℓ := ℓ)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact ℚ_[ℓ] t.exact_subtype_ker_map x).1 hx
  clear hx
  induction y using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul s m =>
    have ha' : (a : ℚ_[ℓ]) ≠ 0 := PadicInt.coe_ne_zero.2 ha
    have e : s = a • ((a : ℚ_[ℓ])⁻¹ * s) := (mul_inv_cancel_left₀ ha' s).symm
    rw [LinearMap.lTensor_tmul, e, smul_tmul, Submodule.subtype_apply, h _ m.2, tmul_zero]

theorem limit {A B C : Tower G ℓ} (hA : A.Lawful) {v} (hv : B.IsHom C v) (fA : A.IsFinite) (fB : B.IsFinite) (fg : Module.Finite ℤ_[ℓ] A.lim) (lB : B.Lifts)
    (kA : ∀ n (x : A.lim), x.1 n = 0 → ∃ y : A.lim, x = (ℓ : ℤ_[ℓ]) ^ n • y) (kB : ∀ n (x : B.lim), x.1 n = 0 → ∃ y : B.lim, x = (ℓ : ℤ_[ℓ]) ^ n • y)
    (tA : ∀ n (x : A.M n), (ℓ : ℤ_[ℓ]) ^ n • x = 0) (tB : ∀ n (x : B.M n), (ℓ : ℤ_[ℓ]) ^ n • x = 0) (χ : G → ℤ_[ℓ]) (u : ∀ n, A.M n →+ B.M n)
    (ui : ∀ n, Injective (u n)) (ug : ∀ n g x, u n (A.act g n x) = χ g • B.act g n (u n x)) (uv : ∀ n x, v n (u n x) = 0) :
    ∃ φ : A.space.V →ₗ[ℚ_[ℓ]] B.space.V, Injective φ ∧ (∀ g x, φ (A.space.act g x) = (χ g : ℚ_[ℓ]) • B.space.act g (φ x)) ∧ ∀ x, B.spaceMap C v (φ x) = 0 := by
  obtain ⟨N, hN⟩ := lB
  have hB := hv.left
  have l0 : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  let P := fun n (s : A.lim →ₗ[ℤ_[ℓ]] B.M n) => (∀ g x, s (A.limMap A (A.act g) x) = χ g • B.act g n (s x)) ∧ (∀ x, v n (s x) = 0) ∧
    ∀ m (h : m ≤ n) x, B.red h (s x) = 0 → ∃ (c : ℕ) (w : A.lim), (ℓ : ℤ_[ℓ]) ^ c • ((ℓ : ℤ_[ℓ]) ^ N • x - (ℓ : ℤ_[ℓ]) ^ m • w) = 0
  have : ∀ n, Finite {s // P n s} := fun n => by
    have := fB n
    have := Proper.Limit.finite_hom (R := ℤ_[ℓ]) (M := A.lim) (N := B.M n)
    infer_instance
  have : ∀ n, Nonempty {s // P n s} := fun n => by
    have := fA n
    refine ⟨⟨⟨⟨fun y => u n (y.1 n), fun _ _ => map_add (u n) _ _⟩, fun a y => Proper.Limit.map_smul (u n) a (y.1 n)⟩,
      fun g x => (congrArg (u n) (TowerLimits.act_app hA g x n)).trans (ug n g _), fun x => uv n _, fun m h x hx => ?_⟩⟩
    replace hx : B.red h (u n (x.1 n)) = 0 := hx
    obtain ⟨y, hy⟩ := hN n (u n (x.1 n))
    obtain ⟨z, rfl⟩ := kB m y (by rw [← TowerLimits.mem_lim.1 y.2 n m h, hy, map_smul, hx, smul_zero])
    replace hy : (ℓ : ℤ_[ℓ]) ^ m • z.1 n = (ℓ : ℤ_[ℓ]) ^ N • u n (x.1 n) := hy
    have e : (ℓ : ℤ_[ℓ]) ^ (n - m) * (ℓ : ℤ_[ℓ]) ^ m = (ℓ : ℤ_[ℓ]) ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    have z0 : (ℓ : ℤ_[ℓ]) ^ (n - m) • (ℓ : ℤ_[ℓ]) ^ N • x.1 n = 0 := ui n (by
      rw [Proper.Limit.map_smul, Proper.Limit.map_smul, ← hy, smul_smul, e, tB, map_zero])
    obtain ⟨w, hw⟩ := kA n ((ℓ : ℤ_[ℓ]) ^ (n - m) • (ℓ : ℤ_[ℓ]) ^ N • x) z0
    exact ⟨n - m, w, by rw [smul_sub, hw, smul_smul, e, sub_self]⟩
  obtain ⟨s, hs⟩ := exists_seq_forall_proj_of_forall_finite (α := fun n => {s // P n s})
    (fun {i j} h s => ⟨B.red h ∘ₗ s.1, fun g x => (congrArg (B.red h) (s.2.1 g x)).trans ((map_smul _ _ _).trans (congrArg (χ g • ·) (hB.act g h _))),
      fun x => (hv.red h _).symm.trans ((congrArg (C.red h) (s.2.2.1 x)).trans (map_zero _)),
      fun m h' x hx => s.2.2.2 m (h'.trans h) x ((hB.trans h h' _).symm.trans hx)⟩)
    (fun i s => Subtype.ext (LinearMap.ext fun y => hB.refl i _))
    (fun i j k h h' s => Subtype.ext (LinearMap.ext fun y => hB.trans h' h _)) fun _ _ => Set.toFinite _
  let t : A.lim →ₗ[ℤ_[ℓ]] B.lim := (LinearMap.pi fun n => (s n).1).codRestrict B.lim fun y =>
    TowerLimits.mem_lim.2 fun n m h => LinearMap.congr_fun (congrArg Subtype.val (hs h)) y
  obtain ⟨a, ha, ha'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (Submodule.torsion_isTorsion (R := ℤ_[ℓ]) (M := A.lim))
  refine ⟨t.baseChange ℚ_[ℓ], inj_baseChange t (a * (ℓ : ℤ_[ℓ]) ^ N) (mul_ne_zero (nonZeroDivisors.ne_zero ha') (pow_ne_zero _ l0)) fun x hx => ?_,
    fun g x => ?_, fun x => ?_⟩
  · refine Subtype.ext (funext fun m => ?_)
    obtain ⟨c, w, hw⟩ := (s m).2.2.2 m le_rfl x ((hB.refl m _).trans (congrFun (congrArg Subtype.val hx) m))
    have e : a • ((ℓ : ℤ_[ℓ]) ^ N • x - (ℓ : ℤ_[ℓ]) ^ m • w) = 0 := congrArg Subtype.val
      (Submodule.mem_annihilator.1 ha ⟨_, ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero c l0)⟩, hw⟩⟩ trivial)
    rw [smul_sub, sub_eq_zero, smul_smul] at e
    rw [e]
    exact (congrArg (a • ·) (tA m (w.1 m))).trans (smul_zero a)
  · have h : t ∘ₗ A.limMap A (A.act g) = χ g • (B.limMap B (B.act g) ∘ₗ t) :=
      LinearMap.ext fun y => Subtype.ext (funext fun n => ((s n).2.1 g y).trans (congrArg (χ g • ·) (TowerLimits.act_app hB g (t y) n).symm))
    have h' := congrArg (LinearMap.baseChange ℚ_[ℓ]) h
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_comp] at h'
    exact (LinearMap.congr_fun h' x).trans (algebraMap_smul ℚ_[ℓ] (χ g) _).symm
  · have h : B.limMap C v ∘ₗ t = 0 := LinearMap.ext fun y => Subtype.ext (funext fun n => (TowerLimits.hom_app hv (t y) n).trans ((s n).2.2.1 y))
    have h' := congrArg (LinearMap.baseChange ℚ_[ℓ]) h
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at h'
    exact LinearMap.congr_fun h' x

end MainClauses.ArithmeticGeometry.Mixed.GmLimit
