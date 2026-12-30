import Gln.Motives.AbelianVarieties.Covers.Galois.TraceOnCosets

noncomputable section
namespace Cover.Galois.Tate
open Matrix Submodule
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n] {A : Subalgebra K (Matrix n n K)} {x y : Matrix n n K}

variable (A) in
def Nondeg : Prop := ∀ x ∈ A, (∀ y ∈ A, (x * y).trace = 0) → x = 0

variable (A) in
structure Dual where
  ι : Type
  [fintype : Fintype ι]
  b : ι → Matrix n n K
  c : ι → Matrix n n K
  b_mem (i) : b i ∈ A
  c_mem (i) : c i ∈ A
  sum_b : ∀ x ∈ A, ∑ i, (x * c i).trace • b i = x
  sum_c : ∀ x ∈ A, ∑ i, (x * b i).trace • c i = x

attribute [instance] Dual.fintype

theorem Nondeg.exists_dual' (h : Nondeg A) (R : Type) [CommRing R] (f : R →+* K) (D : Subring (Matrix n n K))
    (sp : span K D = A.toSubmodule) (smul : ∀ r, ∀ x ∈ D, f r • x ∈ D) (int : ∀ x ∈ D, ∃ r, x.trace = f r) :
    ∃ B : Dual A, (∀ i, B.b i ∈ D) ∧ ∃ m : K, m ≠ 0 ∧ ∀ i, m • B.c i ∈ D := by
  classical
  obtain ⟨s, sub, e, li⟩ := exists_linearIndependent K (D : Set (Matrix n n K))
  have := li.finite
  have := Fintype.ofFinite s
  rw [sp] at e
  have mem (i : s) : i.1 ∈ A := e.le (subset_span i.2)
  have ex (x) (hx : x ∈ A) : ∃ v : s → K, ∑ i, v i • i.1 = x :=
    (mem_span_range_iff_exists_fun K).1 (by rw [Subtype.range_coe, e]; exact hx)
  choose g₀ hg using fun i j : s => int _ (D.mul_mem (sub i.2) (sub j.2))
  let g : Matrix s s K := f.mapMatrix (of g₀)
  replace hg (i j : s) : (i.1 * j.1).trace = g i j := hg i j
  have tr (v : s → K) (j : s) : ((∑ i, v i • i.1) * j.1).trace = (v ᵥ* g) j := by
    simp [Finset.sum_mul, hg, vecMul, dotProduct]
  have symm : gᵀ = g := by ext; simp only [transpose_apply, ← hg]; exact trace_mul_comm _ _
  have det : g.det ≠ 0 := fun z => by
    obtain ⟨v, v0, hv⟩ := exists_vecMul_eq_zero_iff.2 z
    refine v0 (funext (Fintype.linearIndependent_iff.1 li v (h _ (sum_mem fun i _ => A.smul_mem (mem i) _) fun y hy => ?_)))
    obtain ⟨u, rfl⟩ := ex y hy
    simp [Finset.mul_sum, tr, hv]
  refine ⟨⟨s, (·.1), fun i => ∑ j, g⁻¹ i j • j.1, mem, fun _ => sum_mem fun j _ => A.smul_mem (mem j) _,
    fun x hx => ?_, fun x hx => ?_⟩, fun i => sub i.2, g.det, det, fun i => ?_⟩
  · obtain ⟨v, rfl⟩ := ex x hx
    refine Finset.sum_congr rfl fun i _ => congrArg (· • i.1) ?_
    have : g⁻¹ *ᵥ (v ᵥ* g) = v := by rw [← mulVec_transpose, symm, mulVec_mulVec, nonsing_inv_mul _ det.isUnit, one_mulVec]
    simpa [Finset.mul_sum, tr, mulVec, dotProduct] using congrFun this i
  · obtain ⟨v, rfl⟩ := ex x hx
    simp only [tr, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (v ᵥ* g) ᵥ* g⁻¹ = v := by rw [vecMul_vecMul, mul_nonsing_inv _ det.isUnit, vecMul_one]
    rw [← Finset.sum_smul]; exact congrArg (· i • i.1) this
  · rw [Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert smul ((of g₀).adjugate i j) _ (sub j.2) using 1
    rw [smul_smul, inv_def, Matrix.smul_apply, smul_eq_mul, Ring.mul_inverse_cancel_left _ _ det.isUnit, ← f.map_adjugate]
    rfl

theorem Nondeg.exists_dual (h : Nondeg A) : Nonempty (Dual A) :=
  (h.exists_dual' K (.id K) A.toSubring (span_eq A.toSubmodule) (fun r _ h => A.smul_mem h r) fun _ _ => ⟨_, rfl⟩).nonempty

theorem trace_nil (h : IsNilpotent x) : x.trace = 0 := (isNilpotent_trace_of_isNilpotent h).eq_zero

theorem Nondeg.semisimple (h : Nondeg A) : IsSemisimpleRing A := by
  have : IsArtinianRing A := .of_finite K A
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx => Subtype.ext (h x x.2 fun y hy => ?_))
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have := Ideal.pow_mem_pow (Ideal.mul_mem_right ⟨y, hy⟩ _ hx) k
  rw [hk] at this
  exact trace_nil ⟨k, congrArg Subtype.val this⟩

namespace Dual
variable (B : Dual A)

include B in
theorem nondeg : Nondeg A := fun x hx h => by simpa [h _ (B.c_mem _)] using (B.sum_b x hx).symm

@[reducible] def swap : Dual A := ⟨B.ι, B.c, B.b, B.c_mem, B.b_mem, B.sum_c, B.sum_b⟩

def P : Matrix n n K →ₗ[K] Matrix n n K := ∑ i, LinearMap.mulLeftRight K (B.c i, B.b i)

theorem P_apply (y) : B.P y = ∑ i, B.c i * y * B.b i := by simp [P]

theorem P_comm (hx : x ∈ A) (y) : x * B.P y = B.P y * x := by
  rw [P_apply, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ i, (∑ j, (x * B.c i * B.b j).trace • B.c j) * y * B.b i := by
        simp only [B.sum_c _ (A.mul_mem hx (B.c_mem _))]; simp only [mul_assoc]
    _ = ∑ j, B.c j * y * ∑ i, (B.b j * x * B.c i).trace • B.b i := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_mul_cycle x]
      exact Finset.sum_comm
    _ = _ := by simp only [B.sum_b _ (A.mul_mem (B.b_mem _) hx)]; simp only [mul_assoc]

theorem trace_eq (f : A →ₗ[K] A) : LinearMap.trace K A f = ∑ i, ((f ⟨_, B.c_mem i⟩).1 * B.b i).trace := by
  let l (i) : A →ₗ[K] K := traceLinearMap n K K ∘ₗ LinearMap.mulRight K (B.b i) ∘ₗ A.val.toLinearMap
  have : f = ∑ i, (l i).smulRight (f ⟨_, B.c_mem i⟩) := LinearMap.ext fun x => by
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum]
    exact congrArg f (Subtype.ext (by simpa [l] using (B.sum_c x x.2).symm))
  rw [congrArg (LinearMap.trace K A) this]; simp [l]

include B in
theorem mem_of_comm (h : ∀ z, (∀ x ∈ A, x * z = z * x) → y * z = z * y) : y ∈ A := by
  have e : y * ∑ i, (1 * B.b i).trace • B.c i = ∑ i, (B.b i * y).trace • B.c i := by
    ext p q
    have key (u v : Matrix n n K) (r) : (u * single q r 1 * v : Matrix n n K) p r = v r r * u p q := by
      simp [mul_apply, single_apply, ite_and, mul_comm]
    have (r : n) : ∑ i, B.b i r r * (y * B.c i) p q = ∑ i, (B.b i * y) r r * B.c i p q := by
      have := congrFun₂ (h _ fun x hx => B.P_comm hx (single q r 1)) p r
      simp only [← key]
      simpa only [P_apply, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, mul_assoc] using this
    simp only [Finset.mul_sum, mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply, one_mul, trace, diag, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_congr _ _ this, Finset.sum_comm]
  rw [B.sum_c 1 A.one_mem, mul_one] at e
  exact e ▸ sum_mem fun i _ => A.smul_mem (B.c_mem i) _

def ω : Matrix n n K := ∑ i, B.b i * B.c i

theorem ω_mem : B.ω ∈ A := sum_mem fun i _ => A.mul_mem (B.b_mem i) (B.c_mem i)

theorem trace_P {z} (hz : ∀ x ∈ A, x * z = z * x) (y) : (B.P y * z).trace = (B.ω * y * z).trace := by
  simp only [P_apply, ω, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, hz _ (B.b_mem i), ← mul_assoc, trace_mul_comm]; simp only [mul_assoc]

variable [CharZero K]

theorem exists_inv : ∃ z ∈ A, B.ω * z = 1 := by
  obtain ⟨z, hz⟩ := (LinearMap.mulLeft K (⟨_, B.ω_mem⟩ : A)).surjective_of_injective
    ((injective_iff_map_eq_zero _).2 fun x h => Subtype.ext <| B.nondeg x x.2 fun y hy => by
      have h : B.ω * x = 0 := congrArg Subtype.val h
      let b := Module.finBasis K A
      have : IsNilpotent (Algebra.leftMulMatrix b (x * ⟨y, hy⟩)) := isNilpotent_of_traces fun k => by
        rw [← map_pow, pow_succ', mul_assoc, Algebra.leftMulMatrix_apply, ← LinearMap.trace_eq_matrix_trace,
          B.swap.trace_eq]
        generalize (⟨y, hy⟩ : A) * _ = u
        have := congrArg (fun z => (z * u.1).trace) h
        simp only [ω, Finset.sum_mul, trace_sum, zero_mul, trace_zero] at this
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
        rw [mul_assoc (B.b i * _), trace_mul_comm (B.b i * _)]; simp [mul_assoc]
      exact trace_nil (((IsNilpotent.map_iff (Algebra.leftMulMatrix_injective b)).1 this).map A.val)) 1
  exact ⟨z, z.2, congrArg Subtype.val hz⟩

include B in
theorem nondeg_centralizer : Nondeg (.centralizer K (A : Set (Matrix n n K))) := fun x hx h => by
  obtain ⟨z, -, hz⟩ := B.exists_inv
  refine ext_iff_trace_mul_left.2 fun y => ?_
  have := h (B.P (z * y)) fun _ h => B.P_comm h _
  rw [trace_mul_comm, B.trace_P hx, ← mul_assoc, hz] at this
  simpa

end Dual

variable (A) in
structure Minimal (e : Matrix n n K) : Prop where
  mem : e ∈ A
  idem : e * e = e
  ne : e ≠ 0
  corner : ∀ x ∈ A, ∃ c : K, e * x * e = c • e

theorem Nondeg.one_mem [IsAlgClosed K] (h : Nondeg A) : (1 : A) ∈ span K {e : A | Minimal A e} := by
  classical
  have := h.semisimple
  obtain ⟨k, d, -, ⟨f⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K A
  have : (1 : A) = ∑ i, ∑ a : Fin (d i), f.symm (Pi.single i (single a a 1)) := f.injective <| by
    simp only [map_sum, f.apply_symm_apply, map_one]
    refine (Finset.univ_sum_single _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.one_apply, ← sum_single_one]
    exact map_sum (AddMonoidHom.single (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i) _ _
  rw [this]
  refine sum_mem fun i _ => sum_mem fun a _ => subset_span ⟨Subtype.prop _, ?_, fun e => ?_, fun x hx => ⟨f ⟨x, hx⟩ i a a, ?_⟩⟩
  · rw [← A.coe_mul, ← map_mul, ← Pi.single_mul]; simp
  · have : (single a a 1 : Matrix _ _ K) = 0 := by simpa using e
    simpa using congrFun₂ this a a
  · refine congrArg Subtype.val (f.injective (a₁ := _ * ⟨x, hx⟩ * _) (a₂ := (_ : K) • (_ : A)) ?_)
    simp [← Pi.single_mul_left, ← Pi.single_smul]

variable [CharZero K]

namespace Minimal
variable {e : Matrix n n K} (h : Minimal A e) (B : Dual A)
include h

theorem trace_ne : e.trace ≠ 0 := fun z => h.ne (idempotent_eq_zero h.idem z)

theorem eq (hx : x ∈ A) : e * x * e = ((e * x).trace / e.trace) • e := by
  obtain ⟨c, hc⟩ := h.corner x hx
  have := congrArg trace hc
  rw [trace_mul_cycle, h.idem] at this
  simp [hc, this, h.trace_ne]

omit [CharZero K] in
theorem sum_mul : ∑ i, (e * B.c i).trace * (e * B.b i).trace = e.trace := by
  simpa [Finset.mul_sum, h.idem] using congrArg (fun x => (e * x).trace) (B.sum_b e h.mem)

theorem sum_trace : ∑ i, (e * B.c i * e * B.b i).trace = 1 := by
  simp [h.eq (B.c_mem _), div_mul_eq_mul_div, ← Finset.sum_div, h.sum_mul, h.trace_ne]

theorem P_eq (y) : e * B.P (e.trace • (e * y * e)) = e * y * e := by
  have a (z) : e * B.P z = e * B.P z * e := by rw [mul_assoc, ← B.P_comm h.mem, ← mul_assoc, h.idem]
  have b (i) : e * (B.c i * (e * y * e) * B.b i) * e = (e * B.c i * e) * y * (e * B.b i * e) := by simp only [mul_assoc]
  rw [map_smul, mul_smul_comm, a, B.P_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [b, h.eq (B.c_mem _), h.eq (B.b_mem _), smul_mul_assoc, mul_smul_comm, smul_smul, ← Finset.sum_smul]
  convert one_smul K (e * y * e) using 2
  simp only [mul_comm (_ / _) ((e * B.c _).trace / _), div_mul_div_comm, ← Finset.sum_div]
  have := h.trace_ne
  have s := h.sum_mul B
  simp only [mul_comm (e * B.c _).trace] at s ⊢
  rw [s]; field_simp

end Minimal

theorem nondeg_of_semisimple (h : IsSemisimpleRing A) : Nondeg A := fun x hx k => by
  obtain ⟨e, idem, sp⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨x, hx⟩ : A)})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (sp ▸ Ideal.mem_span_singleton_self e)
  have : e = 0 := Subtype.ext (idempotent_eq_zero (idem.map A.val) (hy ▸ (trace_mul_comm _ _).trans (k y y.2)))
  exact congrArg Subtype.val (show (⟨x, hx⟩ : A) = 0 by simpa [this] using sp)

variable {Γ : Type} [Group Γ] (ρ : Γ →* Matrix n n K) (N : Subgroup Γ)

omit [CharZero K] in
theorem mem_adjoin : x ∈ Algebra.adjoin K (ρ '' N) ↔ x ∈ span K (ρ '' N) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← N.coe_toSubmonoid, ← Submonoid.coe_map, Submonoid.closure_eq]

theorem Nondeg.normal [N.Normal] [Finite (Γ ⧸ N)] (h : Nondeg (Algebra.adjoin K (ρ '' .univ))) :
    Nondeg (Algebra.adjoin K (ρ '' N)) := fun x hx k => by
  refine h x (Algebra.adjoin_mono (Set.image_mono (Set.subset_univ _)) hx) fun y hy => ?_
  refine (span_le (p := (traceLinearMap n K K ∘ₗ LinearMap.mulLeft K x).ker)).2 ?_ ((mem_adjoin ρ ⊤).1 hy)
  rintro _ ⟨g, -, rfl⟩
  have conj (g) : ρ g * x * ρ g⁻¹ ∈ Algebra.adjoin K (ρ '' N) :=
    (span_le (p := (Algebra.adjoin K (ρ '' N)).toSubmodule.comap (LinearMap.mulLeftRight K (ρ g, ρ g⁻¹)))).2
      (by rintro _ ⟨a, ha, rfl⟩; exact Algebra.subset_adjoin ⟨_, ‹N.Normal›.conj_mem a ha g, by simp⟩)
      ((mem_adjoin ρ N).1 hx)
  have pow (j : ℕ) : ∃ z ∈ Algebra.adjoin K (ρ '' N), (x * ρ g) ^ (j + 1) = x * z * ρ (g ^ (j + 1)) := by
    induction j with
    | zero => exact ⟨1, Subalgebra.one_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz, e⟩ := ih
      refine ⟨_, mul_mem hz (conj (g ^ (j + 1))), ?_⟩
      rw [pow_succ, e, pow_succ g (j + 1)]; simp only [mul_assoc, ← map_mul, inv_mul_cancel_left]
  refine trace_nil (.of_pow (m := N.index) (isNilpotent_of_traces fun j => ?_))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero N.index_ne_zero_of_finite j.succ_ne_zero)
  obtain ⟨z, hz, e⟩ := pow m
  rw [← hm] at e
  rw [← pow_mul, LinearMap.mulLeft_apply, e, mul_assoc, pow_mul]
  exact k _ (mul_mem hz (Algebra.subset_adjoin ⟨_, N.pow_mem (N.pow_index_mem g) _, rfl⟩))

omit [CharZero K] in
theorem spectrum_mul [IsAlgClosed K] (h : Commute x y) (u : (0 : K) ∉ spectrum K y) {μ : K}
    (hμ : μ ∈ spectrum K (x * y)) : ∃ a ∈ spectrum K x, ∃ b ∈ spectrum K y, μ = a * b := by
  simp only [← AlgEquiv.spectrum_eq (toLinAlgEquiv' (R := K) (n := n)), map_mul,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at *
  replace h := h.map toLinAlgEquiv'
  generalize toLinAlgEquiv' x = f at *
  generalize toLinAlgEquiv' y = g at *
  have : Nontrivial (Module.End.eigenspace (f * g) μ) := nontrivial_iff_ne_bot.2 hμ
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (g.restrict (p := Module.End.eigenspace (f * g) μ)
    (Module.End.mapsTo_genEigenspace_of_comm (h.mul_left (.refl g)) μ 1))
  obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
  have v0 : v.1 ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have gv : g v = b • v.1 := congrArg Subtype.val hv.apply_eq_smul
  have eb : Module.End.HasEigenvalue g b := Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 gv, v0⟩
  have b0 : b ≠ 0 := fun e => u (e ▸ eb)
  refine ⟨b⁻¹ * μ, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, v0⟩, b, eb, by field_simp⟩
  rw [mul_smul, ← Module.End.mem_eigenspace_iff.1 v.2]; simp [gv, b0]

end Cover.Galois.Tate
