import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Splitting
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.SmallerDisc

noncomputable section

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Kummer.Cover

open Jets
open Jet (IsSystem Covers disc)

variable {L : Type} [CommRing L] [IsDomain L] [IsDiscreteValuationRing L] [CharZero L] {ϖ : L}

theorem exists_system (Y : Cover L) (irr : Irreducible ϖ) (Δ : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (c : ℕ) (J : ℕ → Submodule L (β → L[X])) (I : β → Ideal Y.B),
      IsSystem (Ideal.span {ϖ}) c Δ J ∧ (∀ b, Y.x ∈ I b) ∧ (∀ b, ∀ d ≠ 0, algebraMap L Y.B d ∉ I b) ∧
      ∀ {Γ : Type} [Fintype Γ] [DecidableEq Γ] {z : Γ → L} {r : L} {𝔡 b₀ A : ℕ}, IsCluster ϖ z r 𝔡 b₀ → b₀ + 𝔡 = Δ + A →
      ∀ c e : Γ → Y.B, (∀ γ, aeval (c γ) (Lagrange.nodal univ z) = ϖ ^ A • (Y.x * e γ)) → (∀ γ, IsCoprime (e γ) Y.x) →
      ∃ π : Γ → β → Γ, (∀ γ b, c γ - algebraMap L Y.B (z (π γ b)) ∈ I b) ∧
        ((∀ b, Function.Bijective (π · b)) → Covers (Ideal.span {ϖ}) A (disc (Ideal.span {ϖ}) z r) J π) := by
  have ne (k : ℕ) := pow_ne_zero k irr.ne_zero
  obtain ⟨Y₁, i₁, normal₁, -, x₁, -⟩ := Y.exists_shrink (one_ne_zero (α := L))
  rw [one_smul] at x₁
  obtain ⟨Z, i₂, normal, inj, x₂, loc⟩ := Y₁.exists_shrink (ne Δ)
  have := IsNoetherianRing.of_finite L[X] Z.B
  obtain ⟨R, _, _, j, _, reg, back, dense⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra L R) (j : Z.B →ₐ[L] R),
      HenselianRing R (Ideal.span {j Z.x}) ∧ (∀ f, IsRegular f → IsLeftRegular (j f)) ∧ (∀ f, j Z.x ∣ j f → Z.x ∣ f) ∧
        ∀ g, ∃ f h, g = j f + j Z.x * h := by
    obtain ⟨R, _, j, h⟩ := exists_completion Z.x
    let _ := (j.comp (algebraMap L Z.B)).toAlgebra
    exact ⟨R, _, _, ⟨j, fun _ => rfl⟩, h⟩
  set y := j Z.x
  let i := j.comp i₂
  have hx : i Y₁.x = ϖ ^ Δ • y := (congrArg j x₂).trans (map_smul ..)
  have regular : IsLeftRegular y := reg _ (.of_ne_zero (by simp [x]))
  have flat {d : L} {f : R} (hd : d ≠ 0) (h : y ∣ d • f) : y ∣ f := by
    obtain ⟨f, k, rfl⟩ := dense f
    rw [smul_add, dvd_add_left (dvd_smul_of_dvd _ (dvd_mul_right ..)), ← map_smul] at h
    exact (_root_.map_dvd j (normal.flat hd (back _ h))).add (dvd_mul_right ..)
  let q := Ideal.Quotient.mkₐ L (Ideal.span {y})
  have centre : q (j Z.x) = 0 := Ideal.Quotient.mk_singleton_self _
  have surj : Function.Surjective (q.comp j) := Ideal.Quotient.mk_surjective.forall.2 fun g => by
    obtain ⟨f, k, rfl⟩ := dense g
    exact ⟨f, by simp [q]⟩
  have : Module.Finite L (R ⧸ Ideal.span {y}) := by
    refine RingHom.finite_algebraMap.1 (.of_comp_finite (f := constantCoeff) ?_)
    convert (RingHom.Finite.of_surjective (q.comp j).toRingHom surj).comp (RingHom.finite_algebraMap.2 Z.finite)
    exact RingHom.ext fun P => by
      change _ = q (j _)
      rw [algebraMap_eq, ← aeval_algHom_apply, ← aeval_algHom_apply, centre]
      exact coeff_zero_eq_aeval_zero' P
  obtain ⟨N, full⟩ : ∃ N : ℕ, ∀ g : R, ∃ f, y ∣ ϖ ^ N • g - i f := by
    let M := LinearMap.range (q.comp i).toLinearMap
    obtain ⟨d, kill, hd⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := L) (M := _ ⧸ M) fun v => by
      obtain ⟨f, rfl⟩ := M.mkQ_surjective.comp surj v
      obtain ⟨d, hd, g, e⟩ := loc f
      exact ⟨⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩, (Submodule.Quotient.mk_eq_zero M).2
        ⟨g, (congrArg (q.comp j) e.symm).trans (map_smul ..)⟩⟩
    obtain ⟨N, hN⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hd) irr
    refine ⟨N, fun g => ?_⟩
    obtain ⟨f, e⟩ := (Submodule.Quotient.mk_eq_zero M).1
      (Submodule.mem_annihilator.1 (Ideal.mem_of_dvd _ hN.dvd kill) (M.mkQ (q g)) trivial)
    exact ⟨f, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e.symm)⟩
  obtain ⟨β, _, ω, hω, atom⟩ := exists_basis (L := L) flat regular
  have H : IsSmallDisc ϖ i Y₁.x y ω Δ N := ⟨hω, regular, hx, fun n g => pow_dvd_of_pow_dvd_map regular
      (hx.trans ((Algebra.smul_def ..).trans (mul_comm ..))) (fun g h => flat (ne Δ) (by rwa [Algebra.smul_def])) fun g h => by
    obtain ⟨f, e⟩ := back (i₂ g) h
    obtain ⟨d, hd, g', e'⟩ := loc f
    exact normal₁.flat (mul_ne_zero (ne Δ) hd) ⟨g', inj (by rw [map_smul, map_mul, e, x₂, ← e', smul_mul_smul_comm])⟩, full⟩
  have not (b : β) : ¬y ∣ ω b := fun h => by
    classical
    simpa using (hω.dvd_iff (n := 1) (f := Pi.single b 1)).1 
      (by rw [chart_apply, Fintype.sum_eq_single b fun _ h => by simp [h]]; simpa using h) b 0
  have : Nonempty β := not_isEmpty_iff.1 fun _ => not_isUnit_X (R := L) <|
    isUnit_of_map_unit (algebraMap L[X] Z.B) _ (isUnit_of_dvd_one (back 1 (by simpa [chart_apply] using hω.exists_dvd 1 1)))
  let I (b : β) : Ideal Y.B := Ideal.comap (i.comp i₁) (Submodule.comap (.mulRight R (ω b)) (Ideal.span {y}))
  have mem {b f} : f ∈ I b ↔ y ∣ i (i₁ f) * ω b := Ideal.mem_span_singleton (α := R)
  refine ⟨β, ‹_›, ‹_›, _, _, I, H.isSystem, fun b => mem.2 (.mul_right ?_ _),
    fun b d hd h => not b (flat hd (by simpa [Algebra.smul_def] using mem.1 h)), ?_⟩
  · rw [x₁, hx]; exact dvd_smul_of_dvd _ dvd_rfl
  intro Γ _ _ z r 𝔡 b₀ A hz sum c e eq cop
  replace eq (γ : Γ) : aeval (i₁ (c γ)) (Lagrange.nodal univ z) = ϖ ^ A • (Y₁.x * i₁ (e γ)) := by
    rw [aeval_algHom_apply, eq, map_smul, map_mul, x₁]
  have int (γ g : Γ) : algebraMap L R (ϖ ^ 𝔡) ∣ aeval (i (i₁ (c γ))) (Lagrange.nodal (univ.erase g) z) := by
    rw [← j.commutes, AlgHom.comp_apply, aeval_algHom_apply]
    refine _root_.map_dvd j ((_root_.map_dvd _ (hz.different g).dvd).trans
      (normal.dvd ((hz.different g).ne_zero_iff.1 (ne _)) ?_))
    trans aeval (i₂ (i₁ (c γ))) (Lagrange.nodal univ z)
    · rw [aeval_algHom_apply, eq, map_smul, map_mul, x₂, smul_mul_assoc, smul_smul, ← pow_add, Algebra.smul_def, ← map_pow]
      refine (_root_.map_dvd _ ((pow_dvd_pow_of_dvd (hz.different g).symm.dvd 2).trans ?_)).mul_right _
      rw [← pow_mul]
      exact pow_dvd_pow _ (by have := hz.le; omega)
    · rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ g), map_mul, mul_comm, ← aeval_C (i₂ (i₁ (c γ))), ← map_sub]
      exact mul_dvd_mul_left _ (_root_.map_dvd _ X_sub_C_dvd_sub_C_eval)
  choose θ π hθ value using fun γ => exists_isPullback (L := L) flat hz
    (fun {d} hd => j.commutes d ▸ reg _ (.of_ne_zero (Z.algebraMap_ne_zero hd))) sum hx
    (fun b (h : ω b = 0) => not b (h ▸ dvd_zero y)) atom (eq γ) (x₁ ▸ (cop γ).map i₁.toRingHom) (int γ)
  exact ⟨π, fun γ b => mem.2 (by simpa using value γ b), H.covers irr hz sum hθ⟩

end FontaineMazurTheory.DeRham.Kummer.Cover
