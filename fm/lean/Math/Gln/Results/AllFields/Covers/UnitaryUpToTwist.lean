import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SymmetricPowerUnitary

set_option autoImplicit false

open Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums

variable {G : Type} {d : ℕ}

theorem continuous_sandwich [TopologicalSpace G] {m : ℕ} (P : Matrix (Fin m) (Fin d) ℂ) (S : Matrix (Fin d) (Fin m) ℂ) {A : G → LocalLanglandsTheory.Mat d} (h : Continuous A) :
    Continuous fun z => P * A z * S := (continuous_const.matrix_mul h).matrix_mul continuous_const

theorem continuous_sum [TopologicalSpace G] {s : ℕ} {A : Fin s → G → LocalLanglandsTheory.Mat d} (h : ∀ i, Continuous (A i)) : Continuous fun z => ∑ i, A i z :=
  continuous_finsetSum _ fun i _ => h i

theorem continuous_det [TopologicalSpace G] {A : G → LocalLanglandsTheory.Mat d} (h : Continuous A) : Continuous fun z => Matrix.scalar (Fin 1) (A z).det :=
  (continuous_pi fun _ => h.matrix_det).matrix_diagonal

theorem continuous_twist [TopologicalSpace G] {p : G → ℝ} (c : Continuous p) (x : ℝ) {A : G → LocalLanglandsTheory.Mat d} (h : Continuous A) :
    Continuous fun z => exp (x * p z : ℝ) • A z := (continuous_exp.comp (continuous_ofReal.comp (continuous_const.mul c))).smul h

variable [Group G] {τ : G →* GL (Fin d) ℂ}

theorem schur (h : WeilDeligneTheory.Irred ((Units.coeHom _).comp τ)) {z : G} (c : ∀ g, z * g = g * z) : ∃ l : ℂ, (τ z).val = l • (1 : LocalLanglandsTheory.Mat d) := by
  have : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
  obtain ⟨l, e⟩ := Module.End.exists_eigenvalue ((τ z).val.mulVecLin : Module.End ℂ (Fin d → ℂ))
  have m (v) : v ∈ Module.End.eigenspace (τ z).val.mulVecLin l ↔ (τ z).val *ᵥ v = l • v := Module.End.mem_eigenspace_iff
  have top := (h.2 (Module.End.eigenspace (τ z).val.mulVecLin l) fun g v a => (m _).2 (by
    show (τ z).val *ᵥ ((τ g).val *ᵥ v) = l • ((τ g).val *ᵥ v)
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, c, map_mul, Units.val_mul, ← mulVec_mulVec, (m _).1 a, mulVec_smul])).resolve_left (Module.End.hasEigenvalue_iff.1 e)
  refine ⟨l, Matrix.ext fun i j => ?_⟩
  have := congrFun ((m (Pi.single j 1)).1 (top ▸ Submodule.mem_top)) i
  simpa [one_apply, Pi.single_apply] using this

variable [TopologicalSpace G] [IsTopologicalGroup G]

open scoped ComplexOrder MatrixOrder in
theorem exists_unitary [CompactSpace G] (T : G →* LocalLanglandsTheory.Mat d) (h : Continuous T) :
    ∃ g : GL (Fin d) ℂ, ∀ u, star (g.val * T u * g⁻¹.val) * (g.val * T u * g⁻¹.val) = 1 := by
  obtain ⟨q, posd, fix⟩ := SatoTateMaximalCompact.Compact.exists_form T h
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 posd)
  refine ⟨g, fun u => ?_⟩
  have e : star (T u) * (star g.val * g.val) * T u = star g.val * g.val := fix u
  calc _ = star g⁻¹.val * (star (T u) * (star g.val * g.val) * T u) * g⁻¹.val := by simp only [star_mul, mul_assoc]
    _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
    _ = 1 := by rw [Units.mul_inv, star_one, one_mul]

theorem norm_character {l : ℝ → ℂ} (lc : Continuous l) (lm : ∀ s t, l (s + t) = l s * l t) (l0 : ∀ t, l t ≠ 0) : ∃ x : ℝ, ∀ t, ‖l t‖ = Real.exp (x * t) := by
  let ψ : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => Real.log ‖l t‖) fun s t => by
    rw [lm, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (l0 s)) (norm_ne_zero_iff.2 (l0 t))]
  refine ⟨ψ 1, fun t => ?_⟩
  have := map_real_smul ψ (lc.norm.log fun t => norm_ne_zero_iff.2 (l0 t)) t 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at this
  rw [mul_comm, ← this]
  exact (Real.exp_log (norm_pos_iff.2 (l0 t))).symm

theorem unitary_twist {pos : G → ℝ} (add : ∀ g h, pos (g * h) = pos g + pos h) (cp : Continuous pos) (cpt : IsCompact {z | pos z = 0})
    {c : ℝ → G} (mul : ∀ s t, c (s + t) = c s * c t) (cc : Continuous c) (central : ∀ t g, c t * g = g * c t) (sec : ∀ t, pos (c t) = t)
    (irr : WeilDeligneTheory.Irred ((Units.coeHom _).comp τ)) (ct : Continuous fun z => (τ z).val) : ∃ (x : ℝ) (g : GL (Fin d) ℂ) (r : G →ₜ* unitaryGroup (Fin d) ℂ), WeilDeligneTheory.Irred ((Submonoid.subtype _).comp r.toMonoidHom) ∧
      ∀ z, (τ z).val * g⁻¹.val = g⁻¹.val * (exp (x * pos z : ℝ) • (r z).val) := by
  obtain ⟨g, un⟩ : ∃ g : GL (Fin d) ℂ, ∀ u, pos u = 0 → star (g.val * (τ u).val * g⁻¹.val) * (g.val * (τ u).val * g⁻¹.val) = 1 := by
    obtain ⟨P, hP⟩ : ∃ P : Subgroup G, ∀ z, z ∈ P ↔ pos z = 0 := ⟨(MonoidHom.mk' (fun z => Multiplicative.ofAdd (pos z)) add).ker, fun _ => .rfl⟩
    have : CompactSpace P := isCompact_iff_compactSpace.1 ((Set.ext hP : (P : Set G) = _) ▸ cpt)
    exact (exists_unitary (((Units.coeHom _).comp τ).comp P.subtype) (ct.comp continuous_subtype_val)).imp fun g h u m => h ⟨u, (hP u).2 m⟩
  obtain ⟨M, hM⟩ : ∃ M : G → LocalLanglandsTheory.Mat d, ∀ z, M z = g.val * (τ z).val * g⁻¹.val := ⟨_, fun _ => rfl⟩
  have Mc : Continuous M := (continuous_sandwich _ _ ct).congr fun z => (hM z).symm
  have Mm (a b) : M (a * b) = M a * M b := by simp only [hM, map_mul, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  simp only [← hM] at un
  choose l hl using fun t => schur irr (central t)
  let o : Fin d := ⟨0, irr.1⟩
  have lo (t) : l t = (τ (c t)).val o o := by simp [hl]
  have lm (s t) : l (s + t) = l s * l t := by
    rw [lo, mul, map_mul, Units.val_mul, hl, hl]
    simp [mul_comm]
  have l0 (t) : l t ≠ 0 := fun e => by
    have := congrFun (congrFun (τ (c t)).mul_inv o) o
    simp [hl, e] at this
  obtain ⟨x, nl⟩ := norm_character (((ct.comp cc).matrix_elem o o).congr fun t => (lo t).symm) lm l0
  obtain ⟨E, hE⟩ : ∃ E : G → ℂ, ∀ z, E z = exp (x * pos z : ℝ) := ⟨_, fun _ => rfl⟩
  have E0 (z) : E z ≠ 0 := (hE z).trans_ne (exp_ne_zero _)
  have Ec : Continuous E := (continuous_exp.comp (continuous_ofReal.comp (continuous_const.mul cp))).congr fun z => (hE z).symm
  have mem (z) : (E z)⁻¹ • M z ∈ unitaryGroup (Fin d) ℂ := by
    have a := un (c (-pos z) * z) (by rw [add, sec, neg_add_cancel])
    have b : M (c (-pos z)) = l (-pos z) • 1 := by simp only [hM, hl, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.mul_inv]
    rw [Mm, b, smul_one_mul, star_smul, smul_mul_smul_comm] at a
    rw [mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, ← a, star_def, conj_mul', conj_mul', nl, norm_inv, hE, norm_exp_ofReal, mul_neg, Real.exp_neg]
  obtain ⟨r, e⟩ : ∃ r : G →ₜ* unitaryGroup (Fin d) ℂ, ∀ z, E z • (r z).val = M z := ⟨⟨MonoidHom.mk' (fun z => ⟨_, mem z⟩) fun a b => Subtype.ext (by
      show (E (a * b))⁻¹ • M (a * b) = ((E a)⁻¹ • M a) * ((E b)⁻¹ • M b)
      rw [smul_mul_smul_comm, Mm, ← mul_inv, hE, hE, hE, ← exp_add, ← ofReal_add, ← mul_add, ← add]),
    ((Ec.inv₀ E0).smul Mc).subtype_mk _⟩, fun z => smul_inv_smul₀ (E0 z) _⟩
  refine ⟨x, g, r, ⟨irr.1, fun V st => ?_⟩, fun z => ?_⟩
  · have back (v) : g.val *ᵥ (g⁻¹.val *ᵥ v) = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    refine (irr.2 (V.comap g.val.mulVecLin) fun z v a => ?_).imp (fun b => eq_bot_iff.2 fun v a => ?_) fun b => eq_top_iff.2 fun v _ => ?_
    · have := V.smul_mem (E z) (st z _ a)
      change E z • ((r z).val *ᵥ (g.val *ᵥ v)) ∈ V at this
      rw [← smul_mulVec, e, hM, mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec] at this
      exact this
    · have : g⁻¹.val *ᵥ v ∈ V.comap g.val.mulVecLin := by
        show g.val *ᵥ (g⁻¹.val *ᵥ v) ∈ V
        rwa [back]
      rw [b, Submodule.mem_bot] at this
      rw [Submodule.mem_bot, ← back v, this, mulVec_zero]
    · have : g⁻¹.val *ᵥ v ∈ V.comap g.val.mulVecLin := b ▸ Submodule.mem_top
      rw [← back v]
      exact this
  · rw [← hE, e, hM]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

end MainClauses.ArithmeticGeometry.AllSums
