import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

noncomputable section

open TensorProduct

universe u

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

namespace Eigen

set_option maxHeartbeats 400000

theorem mem_J {a : A} {n : ℕ} : a ∈ S.J 1 n ↔ ∃ b, a - (p : A) ^ n * b ∈ S.I := by
  rw [Setting.J, pow_one, Submodule.mem_sup]
  constructor
  · rintro ⟨i, hi, z, hz, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hz
    exact ⟨b, by simpa using hi⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, _, Ideal.mem_span_singleton.2 ⟨b, rfl⟩, sub_add_cancel _ _⟩

theorem pow_dvd (T : S.AxTate) : ∀ (n : ℕ) (c : ℤ_[p]), algebraMap ℤ_[p] A c ∈ S.J 1 n → (p : ℤ_[p]) ^ n ∣ c
  | 0, _, _ => by simp
  | n + 1, c, h => by
    obtain ⟨b, hb⟩ := mem_J.1 h
    obtain ⟨c, rfl⟩ := T.sat c (mem_J.2 ⟨(p : A) ^ n * b, by convert hb using 2; ring⟩)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (pow_dvd T n c (mem_J.2 ⟨b, T.tf _ ?_⟩))
    convert hb using 1
    rw [map_mul, map_natCast]
    ring

theorem tf (T : S.AxTate) (x : A ⧸ S.I) (h : (p : ℤ_[p]) • x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul] at h
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.tf a h)

theorem quotient_torsionFree_of_axTate (T : S.AxTate) (x : (A ⧸ S.I) ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] (A ⧸ S.I)))
    (h : (p : ℤ_[p]) • x = 0) : x = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨c, hc⟩ := h
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul] at hc
  have hc' : algebraMap ℤ_[p] A c - p * a ∈ S.I := Ideal.Quotient.eq.1 hc
  obtain ⟨c, rfl⟩ := T.sat c (mem_J.2 ⟨a, by rwa [pow_one]⟩)
  rw [map_mul, map_natCast, ← mul_sub] at hc'
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, Ideal.Quotient.eq.2 (T.tf _ hc')⟩

variable (S) in
def bar (g : Γ) : (A ⧸ S.I) →ₗ[ℤ_[p]] A ⧸ S.I :=
  (Ideal.quotientMapₐ S.I (⟨S.σ g, S.sigma_algebraMap₂ g⟩ : A →ₐ[ℤ_[p]] A) fun a h => S.σ_mem g a h).toLinearMap

theorem bar_mk (g : Γ) (a : A) : bar S g (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (S.σ g a) := rfl

variable {E : Type} [AddCommGroup E] [Module ℤ_[p] E]

theorem mk_tmul (a : A) (x : E) : Ideal.Quotient.mk S.I a ⊗ₜ[ℤ_[p]] x = a • ((1 : A ⧸ S.I) ⊗ₜ[ℤ_[p]] x) := by
  rw [smul_tmul', Algebra.smul_def, mul_one]
  rfl

theorem bar_smul (g : Γ) (r : A) (z : (A ⧸ S.I) ⊗[ℤ_[p]] E) : (bar S g).rTensor E (r • z) = S.σ g r • (bar S g).rTensor E z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | tmul b x =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [LinearMap.rTensor_tmul, bar_mk, mk_tmul a, mk_tmul (S.σ g a), smul_smul, smul_smul, ← mk_tmul, ← mk_tmul,
      LinearMap.rTensor_tmul, bar_mk, map_mul]

variable (S E) in
abbrev model (j : ℤ) : SemilinearOperatorModule.{0} S where
  X := (A ⧸ S.I) ⊗[ℤ_[p]] E
  act g :=
    { toFun z := S.c g j • (bar S g).rTensor E z
      map_add' _ _ := by rw [map_add, smul_add]
      map_smul' r z := by rw [bar_smul, smul_comm] }

theorem model_act (j : ℤ) (g : Γ) (z : (A ⧸ S.I) ⊗[ℤ_[p]] E) : (model S E j).act g z = S.c g j • (bar S g).rTensor E z := rfl

def hom {j : ℤ} {N : SemilinearOperatorModule.{u} S} (f : (A ⧸ S.I) ⊗[ℤ_[p]] E →ₗ[A] N.X)
    (h : ∀ g x, N.act g (f (1 ⊗ₜ x)) = S.c g j • f (1 ⊗ₜ x)) : (model S E j).Hom N where
  f := f
  comm g z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b x =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [model_act, LinearMap.rTensor_tmul, bar_mk, mk_tmul a, mk_tmul (S.σ g a), map_smul, map_smul, map_smul, LinearMap.map_smulₛₗ, h,
        smul_comm]

variable (p) in
abbrev Q (m : ℕ) : Type := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}

variable (S) in
def π (m : ℕ) : A →ₗ[A] (A ⧸ S.I) ⊗[ℤ_[p]] Q p m := LinearMap.toSpanSingleton A _ (1 ⊗ₜ 1)

theorem π_apply (m : ℕ) (a : A) : π S m a = Ideal.Quotient.mk S.I a ⊗ₜ 1 := (mk_tmul a _).symm

theorem one_tmul (m : ℕ) (c : ℤ_[p]) :
    (1 : A ⧸ S.I) ⊗ₜ[ℤ_[p]] (Ideal.Quotient.mk _ c : Q p m) = π S m (algebraMap ℤ_[p] A c) := by
  rw [π_apply]
  change _ = algebraMap ℤ_[p] (A ⧸ S.I) c ⊗ₜ _
  rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.smul_def, mul_one]
  rfl

theorem π_surj (m : ℕ) (z : (A ⧸ S.I) ⊗[ℤ_[p]] Q p m) : ∃ a, π S m a = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | tmul b x =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a • algebraMap ℤ_[p] A c, by rw [map_smul, mk_tmul, one_tmul]⟩

theorem π_eq_zero {m : ℕ} {a : A} : π S m a = 0 ↔ a ∈ S.J 1 m := by
  rw [π_apply, ← (tensorQuotEquivQuotSMul (A ⧸ S.I) (Ideal.span {(p : ℤ_[p]) ^ m})).map_eq_zero_iff,
    ← map_one (Ideal.Quotient.mk _), tensorQuotEquivQuotSMul_tmul_mk, one_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, mem_J]
  have key (b : A) : (p : ℤ_[p]) ^ m • Ideal.Quotient.mk S.I b = Ideal.Quotient.mk S.I ((p : A) ^ m * b) := by
    simp [Algebra.smul_def]
  constructor
  · rintro ⟨b, -, hb⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b, Ideal.Quotient.eq.1 (hb.symm.trans (key b))⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, trivial, (key b).trans (Ideal.Quotient.eq.2 hb).symm⟩

theorem bar_π (g : Γ) (m : ℕ) (a : A) : (bar S g).rTensor _ (π S m a) = π S m (S.σ g a) := by
  rw [π_apply, π_apply, LinearMap.rTensor_tmul, bar_mk]

variable (S) in
def form {m : ℕ} (l : E →ₗ[ℤ_[p]] Q p m) : (A ⧸ S.I) ⊗[ℤ_[p]] E →ₗ[A] (A ⧸ S.I) ⊗[ℤ_[p]] Q p m :=
  AlgebraTensorModule.lTensor A (A ⧸ S.I) l

theorem form_apply {m : ℕ} (l : E →ₗ[ℤ_[p]] Q p m) (z : (A ⧸ S.I) ⊗[ℤ_[p]] E) : form S l z = l.lTensor _ z := rfl

theorem swap {M M' F : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M'] [Module ℤ_[p] M'] [AddCommGroup F]
    [Module ℤ_[p] F] (s : M →ₗ[ℤ_[p]] M') (l : E →ₗ[ℤ_[p]] F) (z : M ⊗[ℤ_[p]] E) :
    l.lTensor M' (s.rTensor E z) = s.rTensor F (l.lTensor M z) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

theorem form_act {m : ℕ} (l : E →ₗ[ℤ_[p]] Q p m) {z : (A ⧸ S.I) ⊗[ℤ_[p]] E} {a : A} (h : π S m a = form S l z) (j : ℤ) (g : Γ) :
    form S l ((model S E j).act g z) = π S m (S.c g j * S.σ g a) := by
  rw [model_act, ← smul_eq_mul, map_smul, map_smul, form_apply, swap, ← form_apply, ← h, bar_π]

end Eigen

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
