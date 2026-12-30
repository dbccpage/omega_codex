import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.AdaptedBasis
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.WedgeMatrix
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.AdmissibleFunctions

noncomputable section

open TensorProduct Matrix Function FontaineMazurTheory.DeRham.Kummer

namespace FontaineMazurTheory.Local.Hodge

open Adapted Wedge

variable {k L A B C G : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Field B] [Algebra k B] [Field C] [Group G]
  [MulSemiringAction G C] {α : G →* B ≃ₐ[k] B} {ν : G →* k} {ι : A →+* B} {θ : A →+* C} {σ : G → A →+* A} {t : A} {r : ℕ}
  {ρ : G → Matrix (Fin r) (Fin r) L}

variable (α ν ι θ σ t) in
structure IsFontaine (q : k →+* A) : Prop where
  injective : Injective ι
  commutes : ∀ c, ι (q c) = algebraMap k B c
  ι_act : ∀ g x, α g (ι x) = ι (σ g x)
  θ_act : ∀ g x, θ (σ g x) = g • θ x
  ne_zero : ι t ≠ 0
  period : ∀ g, α g⁻¹ (ι t) = algebraMap k B (ν g) * ι t
  ker : ∀ x, θ x = 0 ↔ t ∣ x
  separated : ∀ x, (∀ n, t ^ n ∣ x) → x = 0
  clear : ∀ b, ∃ (n : ℕ) (x : A), ι x = ι t ^ n * b
  tate : ∀ (c : C) (n : ℤ), c ≠ 0 → (∀ g, θ (q (ν g ^ n)) * g • c = c) → n = 0
  fixed : ∀ c : C, (∀ g : G, g • c = c) → ∃ a, θ (q a) = c

variable (α ρ) in
def fixedPeriods : Set (B ⊗[k] (Fin r → L)) :=
  {d | ∀ g, TensorProduct.map (α g).toAlgHom.toLinearMap ((ρ g).mulVecLin.restrictScalars k) d = d}

variable (α ι ρ) in
def IsEffective : Prop := ∀ d ∈ fixedPeriods α ρ, ∃ (n : ℕ) (a : Fin n → A) (v : Fin n → Fin r → L), d = ∑ j, ι (a j) ⊗ₜ v j

variable (ι) in
def periodStep (D : Set (B ⊗[k] (Fin r → L))) (I : Ideal A) : Submodule L ((Fin r → L) ⊗[k] B) :=
  .span L {d | ∃ (n : ℕ) (a : Fin n → A) (v : Fin n → Fin r → L), (∀ j, a j ∈ I) ∧ ∑ j, ι (a j) ⊗ₜ v j ∈ D ∧ d = ∑ j, v j ⊗ₜ ι (a j)}

variable (α ρ) in
def IsAdmissible (S : Subalgebra k B) : Prop :=
  ∀ φ : Matrix (Fin r) (Fin r) L →ₗ[k] k, (fun g => algebraMap k B (φ (ρ g))) ∈ admissible α S

theorem isAdmissible_of_span (span : Submodule.span B (fixedPeriods α ρ) = ⊤) : IsAdmissible α ρ ⊤ := fun φ => by
  choose F mem eq using fun i j => exists_admissible (α := α) (A := ⊤) span (φ ∘ₗ singleLinearMap k i j ∘ₗ .proj i)
    (fun _ _ => trivial) (Pi.single j 1)
  convert (admissible α ⊤).sum_mem (t := .univ) fun i _ => (admissible α ⊤).sum_mem (t := .univ) fun j _ => mem i j using 2 with g
  conv_lhs => rw [matrix_eq_sum_single (ρ g)]
  simp [← fun i j => eq i j g ((ρ g).mulVecLin.restrictScalars k) fun _ m => m g]

namespace IsFontaine

theorem character_ne_zero (ν : G →* k) (g : G) : ν g ≠ 0 := (ν.toHomUnits g).ne_zero

section

variable [Algebra k A] (F : IsFontaine α ν ι θ σ t (algebraMap k A))

variable (k) in
def simple (v : Fin r → L) (a : A) : Fin r → L ⊗[k] A := fun i => v i ⊗ₜ a

theorem smul_simple (b : A) (v : Fin r → L) (a : A) : ((1 : L) ⊗ₜ[k] b) • simple k v a = simple k v (b * a) := by ext; simp [simple]

theorem act_simple (M : Matrix (Fin r) (Fin r) L) (f : A →ₐ[k] A) (v a) : act M f (simple k v a) = simple k (M *ᵥ v) (f a) := by
  ext i; simp [act_apply, simple, mulVec, dotProduct, sum_tmul, smul_tmul']

theorem exists_sum (x : Fin r → L ⊗[k] A) : ∃ (n : ℕ) (a : Fin n → A) (v : Fin n → Fin r → L), x = ∑ j, simple k (v j) (a j) := by
  choose s eq using fun i => exists_finset (x i)
  let e := (Fintype.equivFin (Σ i, s i)).symm
  refine ⟨_, fun j => (e j).2.1.2, fun j => Pi.single (e j).1 (e j).2.1.1,
    .trans (funext fun i => ?_) (e.sum_comp fun z => simple k (Pi.single z.1 z.2.1.1) z.2.1.2).symm⟩
  rw [Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j ne => by simp [simple, ne], eq, ← Finset.sum_coe_sort]
  simp [simple]

def incl : A →ₐ[k] B := ⟨ι, F.commutes⟩

def gal (g : G) : A →ₐ[k] A := ⟨σ g, fun c => F.injective ((F.ι_act g _).symm.trans (by rw [F.commutes, AlgEquiv.commutes]))⟩

@[simp] theorem incl_apply (x) : F.incl x = ι x := rfl

@[simp] theorem ι_gal (g x) : ι (F.gal g x) = α g (ι x) := (F.ι_act g x).symm

include F in
theorem ι_smul (c : k) (x : A) : ι (c • x) = c • ι x := map_smul F.incl c x

include F in
theorem act_zpow (g : G) (n : ℤ) : α g (ι t ^ n) = (ν g ^ n)⁻¹ • ι t ^ n := by
  have := F.period g⁻¹
  rw [inv_inv] at this
  simp [this, Algebra.smul_def, mul_zpow]

def embed : (Fin r → L ⊗[k] A) →ₗ[L] (Fin r → L) ⊗[k] B :=
  ∑ i, AlgebraTensorModule.map (LinearMap.single L (fun _ => L) i) F.incl.toLinearMap ∘ₗ .proj i

@[simp] theorem embed_simple (v : Fin r → L) (a : A) : F.embed (simple k v a) = v ⊗ₜ ι a := by
  simp [embed, simple, ← sum_tmul, Finset.univ_sum_single]

theorem embed_injective : Injective (F.embed (L := L) (r := r)) := fun x y e => funext fun i => by
  have key (x : Fin r → L ⊗[k] A) : F.incl.toLinearMap.lTensor L (x i) = (LinearMap.proj i).rTensor B (F.embed x) := by
    obtain ⟨n, a, v, rfl⟩ := exists_sum x
    simp [simple]
  exact Module.Flat.lTensor_preserves_injective_linearMap F.incl.toLinearMap F.injective (by rw [key, key, e])

def toPeriods : (Fin r → L ⊗[k] A) →ₗ[k] B ⊗[k] (Fin r → L) := (TensorProduct.comm k _ _).toLinearMap ∘ₗ F.embed.restrictScalars k

@[simp] theorem toPeriods_simple (v : Fin r → L) (a : A) : F.toPeriods (simple k v a) = ι a ⊗ₜ v := by simp [toPeriods]

theorem toPeriods_injective : Injective (F.toPeriods (L := L) (r := r)) := (TensorProduct.comm k _ _).injective.comp F.embed_injective

theorem toPeriods_smul (b : A) (x : Fin r → L ⊗[k] A) : F.toPeriods (((1 : L) ⊗ₜ[k] b) • x) = ι b • F.toPeriods x := by
  obtain ⟨n, a, v, rfl⟩ := exists_sum x
  simp [Finset.smul_sum, smul_simple, smul_tmul']

variable (ρ) in
def eigenspace (n : ℤ) : Submodule L (Fin r → L ⊗[k] A) := ⨅ g, LinearMap.eqLocus (act (ρ g) (F.gal g)) (ν g ^ n • LinearMap.id)

theorem mem_eigenspace {n x} : x ∈ F.eigenspace ρ n ↔ ∀ g, act (ρ g) (F.gal g) x = ν g ^ n • x := Submodule.mem_iInf _

theorem mem_eigenspace_iff {n x} : x ∈ F.eigenspace ρ n ↔ ι t ^ n • F.toPeriods x ∈ fixedPeriods α ρ := by
  refine F.mem_eigenspace.trans (forall_congr' fun g => ?_)
  have key (b : B) : TensorProduct.map (α g).toAlgHom.toLinearMap ((ρ g).mulVecLin.restrictScalars k) (b • F.toPeriods x) =
      α g b • F.toPeriods (act (ρ g) (F.gal g) x) := by
    obtain ⟨n, a, v, rfl⟩ := exists_sum x
    simp [Finset.smul_sum, act_simple, smul_tmul']
  rw [key, F.act_zpow, smul_assoc, inv_smul_eq_iff₀ (zpow_ne_zero _ (character_ne_zero ν g)), smul_comm (ν g ^ n) (ι t ^ n),
    smul_right_inj (zpow_ne_zero n F.ne_zero), ← map_smul, F.toPeriods_injective.eq_iff]

theorem exists_toPeriods (h : IsEffective α ι ρ) {d} (m : d ∈ fixedPeriods α ρ) : ∃ x, F.toPeriods x = d :=
  have ⟨_, a, v, e⟩ := h d m
  ⟨∑ j, simple k (v j) (a j), by simp [e]⟩

theorem rank_periodStep (n : ℕ) : Module.rank L (periodStep ι (fixedPeriods α ρ) (.span {t ^ n})) = Module.rank L (F.eigenspace ρ n) := by
  let f : (Fin r → L ⊗[k] A) →ₗ[L] _ := F.embed ∘ₗ (((1 : L) ⊗ₜ[k] (t ^ n)) • LinearMap.id)
  have hf x : f x = F.embed (((1 : L) ⊗ₜ[k] (t ^ n)) • x) := rfl
  have inj : Injective f := fun x y e => F.toPeriods_injective <| by
    rw [hf, hf] at e
    have := congrArg F.toPeriods (F.embed_injective e)
    rwa [toPeriods_smul, toPeriods_smul, map_pow, smul_right_inj (pow_ne_zero n F.ne_zero)] at this
  clear_value f
  suffices periodStep ι (fixedPeriods α ρ) (.span {t ^ n}) = (F.eigenspace ρ n).map f by rw [this, rank_map_eq inj]
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨m, a, v, dvd, mem, rfl⟩
    choose b e using fun j => Ideal.mem_span_singleton.1 (dvd j)
    exact ⟨∑ j, simple k (v j) (b j), F.mem_eigenspace_iff.2 (by simpa [Finset.smul_sum, smul_tmul', e] using mem),
      by simp [hf, Finset.smul_sum, smul_simple, e]⟩
  · rintro _ ⟨x, mem, rfl⟩
    obtain ⟨m, a, v, rfl⟩ := exists_sum x
    exact Submodule.subset_span ⟨m, (t ^ n * a ·), v, fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩,
      by simpa [Finset.smul_sum, smul_tmul'] using F.mem_eigenspace_iff.1 mem, by simp [hf, Finset.smul_sum, smul_simple]⟩

theorem spans (eff : IsEffective α ι ρ) (span : Submodule.span B (fixedPeriods α ρ) = ⊤) (y : Fin r → L ⊗[k] A) :
    ∃ n : ℕ, ((1 : L) ⊗ₜ[k] t) ^ n • y ∈ Submodule.span (L ⊗[k] A) (F.eigenspace ρ 0 : Set (Fin r → L ⊗[k] A)) := by
  set S := Submodule.span (L ⊗[k] A) (F.eigenspace ρ 0 : Set (Fin r → L ⊗[k] A))
  have key d (m : d ∈ Submodule.span B (fixedPeriods α ρ)) : ∃ n : ℕ, ∃ x ∈ S, F.toPeriods x = ι t ^ n • d := by
    induction m using Submodule.span_induction with
    | mem d m =>
      obtain ⟨x, rfl⟩ := F.exists_toPeriods eff m
      exact ⟨0, x, Submodule.subset_span (F.mem_eigenspace_iff.2 (by simpa)), by simp⟩
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add d d' _ _ a b =>
      obtain ⟨n, x, hx, e⟩ := a
      obtain ⟨m, y, hy, e'⟩ := b
      refine ⟨n + m, _, add_mem (S.smul_mem (1 ⊗ₜ (t ^ m)) hx) (S.smul_mem (1 ⊗ₜ (t ^ n)) hy), ?_⟩
      simp [toPeriods_smul, e, e', smul_smul, pow_add, mul_comm]
    | smul b d _ a =>
      obtain ⟨n, x, hx, e⟩ := a
      obtain ⟨m, c, e'⟩ := F.clear b
      refine ⟨m + n, _, S.smul_mem (1 ⊗ₜ c) hx, ?_⟩
      rw [toPeriods_smul, e, e', smul_smul, smul_smul, pow_add, mul_right_comm]
  obtain ⟨n, x, m, e⟩ := key (F.toPeriods y) (span.ge trivial)
  rw [← map_pow, ← toPeriods_smul] at e
  exact ⟨n, by rwa [Algebra.TensorProduct.tmul_pow, one_pow, ← F.toPeriods_injective e]⟩

variable (ρ) in
def HasWeights (h : Fin r → ℤ) : Prop := ∃ M : Matrix (Fin r) (Fin r) (L ⊗[k] A), IsUnit M ∧ ∀ j, M.col j ∈ F.eigenspace ρ (h j)

theorem exists_hasWeights (eff : IsEffective α ι ρ) (span : Submodule.span B (fixedPeriods α ρ) = ⊤) :
    ∃ h : Fin r → ℕ, F.HasWeights ρ (h ·) ∧ ∀ n : ℕ, Module.rank L (F.eigenspace ρ n) = Fintype.card {j // n ≤ h j} := by
  let : Algebra k C := (θ.comp (algebraMap k A)).toAlgebra
  let θ' : A →ₐ[k] C := ⟨θ, fun _ => rfl⟩
  let s (g : G) : C →ₐ[k] C := ⟨MulSemiringAction.toRingHom G C g, fun c => (F.θ_act g _).symm.trans (congrArg θ ((F.gal g).commutes c))⟩
  have comm g x : extend L (s g) (extend L θ' x) = extend L θ' (extend L (F.gal g) x) := by
    induction x with
    | zero => simp
    | tmul c a => exact congrArg (c ⊗ₜ ·) (F.θ_act g a).symm
    | add x y a b => simp only [map_add, a, b]
  have tate (c : C) (i j : ℕ) (ne : c ≠ 0) (e : ∀ g, ν g ^ i • s g c = ν g ^ j • c) : i = j ∧ ∃ a, algebraMap k C a = c := by
    have nz g := pow_ne_zero j (character_ne_zero ν g)
    obtain rfl : i = j := Int.ofNat_inj.1 <| sub_eq_zero.1 <| F.tate c (i - j) ne fun g => by
      change ν g ^ (i - j : ℤ) • s g c = c
      rw [zpow_natCast_sub_natCast₀ (character_ne_zero ν g), div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ (nz g)]
    exact ⟨rfl, F.fixed c fun g => (smul_right_inj (nz g)).1 (e g)⟩
  obtain ⟨h, x, unit, mem, rank⟩ := exists_basis (extend L θ') (t := (1 : L) ⊗ₜ[k] t)
    (fun x => by simp only [eq_zero_iff, dvd_iff, coord_extend]; exact forall_congr' fun _ => F.ker _)
    (isLeftRegular_of_non_zero_divisor _ fun x e => eq_zero_iff.2 fun ψ => F.injective <| by
      simpa [coord_mul, F.ne_zero] using congrArg ι (eq_zero_iff.1 e ψ))
    (fun x dvd => eq_zero_iff.2 fun ψ => F.separated _ fun n => dvd_iff.1 (by simpa using dvd n) ψ)
    (fun n : ℕ => F.eigenspace ρ n) (fun n x => by simp only [mem_eigenspace_iff, toPeriods_smul, zpow_natCast, pow_succ, mul_smul])
    (F.spans eff span) fun m h x mem => exists_relation s ν tate ρ h _ fun j g => funext fun i => by
      simpa [act_apply, comm] using congrArg (extend L θ') (congrFun (F.mem_eigenspace.1 (mem j) g) i)
  exact ⟨h, ⟨(of x)ᵀ, (isUnit_transpose _).2 unit, mem⟩, rank⟩

variable {h : Fin r → ℤ}

theorem hasWeights_iff : F.HasWeights ρ h ↔ ∃ M : Matrix (Fin r) (Fin r) (L ⊗[k] A), IsUnit M ∧ ∀ g,
    (ρ g).map (algebraMap L (L ⊗[k] A)) * M.map (extend L (F.gal g)) = M * diagonal fun j => algebraMap k (L ⊗[k] A) (ν g ^ h j) := by
  refine exists_congr fun M => and_congr_right' ?_
  simp only [mem_eigenspace, ← Matrix.ext_iff, mul_diagonal, funext_iff, act_apply, Pi.smul_apply, col_apply]
  simp only [mul_apply, map_apply, Algebra.smul_def, mul_comm (M _ _)]
  exact ⟨fun e g i j => e j g i, fun e j g i => e g i j⟩

variable {F}

theorem HasWeights.exterior (w : F.HasWeights ρ h) (n : ℕ) : F.HasWeights (fun g => wedge n (ρ g)) fun s => ∑ j ∈ (subset s).1, h j := by
  obtain ⟨M, unit, eq⟩ := F.hasWeights_iff.1 w
  refine F.hasWeights_iff.2 ⟨wedge n M, unit.map _, fun g => ?_⟩
  rw [← wedge_map, ← wedge_map, ← MonoidHom.map_mul, eq, MonoidHom.map_mul, wedge_diagonal]
  have sum (s : Finset (Fin r)) : ∏ j ∈ s, ν g ^ h j = ν g ^ ∑ j ∈ s, h j := by
    induction s using Finset.induction <;> simp [zpow_add₀ (character_ne_zero ν g), *]
  simp only [← map_prod, sum]

theorem HasWeights.twist (w : F.HasWeights ρ h) (m : ℕ) : F.HasWeights (fun g => (ν g ^ m)⁻¹ • ρ g) fun j => h j - m := by
  obtain ⟨M, unit, mem⟩ := w
  refine ⟨M, unit, fun j => F.mem_eigenspace.2 fun g => ?_⟩
  rw [zpow_sub₀ (character_ne_zero ν g), zpow_natCast, div_eq_inv_mul, mul_smul, ← F.mem_eigenspace.1 (mem j) g]
  ext i; simp [act_apply, Finset.smul_sum]

theorem HasWeights.nonneg (w : F.HasWeights ρ h) (eff : IsEffective α ι ρ) (j) : 0 ≤ h j := by
  obtain ⟨M, unit, mem⟩ := w
  by_contra! neg
  obtain ⟨n, eq⟩ := Int.eq_negSucc_of_lt_zero neg
  obtain ⟨x, e⟩ := F.exists_toPeriods eff (F.mem_eigenspace_iff.1 (mem j))
  rw [eq, zpow_negSucc, eq_inv_smul_iff₀ (pow_ne_zero _ F.ne_zero), ← map_pow, ← toPeriods_smul] at e
  obtain ⟨N, inv⟩ := unit.exists_left_inv
  have dvd : (1 : L) ⊗ₜ[k] (t ^ (n + 1)) ∣ (N * M) j j := by
    rw [mul_apply]
    exact Finset.dvd_sum fun i _ => .mul_left ⟨x i, (congrFun (F.toPeriods_injective e) i).symm⟩ _
  rw [inv, one_apply_eq, Algebra.TensorProduct.one_def] at dvd
  obtain ⟨ψ, one⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := L))
  simpa [one] using (F.ker _).2 ((dvd_pow_self t n.succ_ne_zero).trans (dvd_iff.1 dvd ψ))

theorem HasWeights.isAdmissible (w : F.HasWeights ρ h) {S : Subalgebra k B} (mem : ∀ j a, ι t ^ h j * ι a ∈ S) : IsAdmissible α ρ S := by
  obtain ⟨M, unit, eq⟩ := F.hasWeights_iff.1 w
  obtain ⟨N, inv⟩ := unit.exists_right_inv
  have back g x : extend L (F.gal g⁻¹) (extend L (F.gal g) x) = x := by
    induction x with
    | zero => simp
    | tmul c a => exact congrArg (c ⊗ₜ ·) (F.injective (by simp))
    | add x y a b => simp only [map_add, a, b]
  have entry g i j : ρ g i j ⊗ₜ[k] (1 : A) = ∑ l, ν g ^ h l • (extend L (F.gal g⁻¹) (M i l) * N l j) := by
    have e : (ρ g).map (algebraMap L (L ⊗[k] A)) * M = of fun i l => ν g ^ h l • extend L (F.gal g⁻¹) (M i l) := by
      ext i l
      have := congrArg (extend L (F.gal g⁻¹)) (congrFun₂ (eq g) i l)
      rw [mul_diagonal, mul_comm (M i l), ← Algebra.smul_def] at this
      simpa [mul_apply, back] using this
    have := congrArg (· * N) e
    simp only [mul_assoc, inv, mul_one] at this
    simpa [mul_apply] using congrFun₂ this i j
  have term l (ψ : L →ₗ[k] k) (x y : L ⊗[k] A) : (fun g => ν g ^ h l • ι (coord ψ (extend L (F.gal g⁻¹) x * y))) ∈ admissible α S := by
    induction x with
    | zero => simp only [map_zero, zero_mul, smul_zero]; exact zero_mem _
    | add x x' a b => simp only [map_add, add_mul, smul_add]; exact add_mem a b
    | tmul c a => induction y with
      | zero => simp only [map_zero, mul_zero, smul_zero]; exact zero_mem _
      | add y y' a b => simp only [map_add, mul_add, smul_add]; exact add_mem a b
      | tmul d b =>
        convert Subalgebra.smul_mem _ (orbitMap_mem α (mem l a)) (algebraMap k B (ψ (c * d)) * ι b / ι t ^ h l) using 2 with g
        have := zpow_ne_zero (h l) F.ne_zero
        rw [Pi.smul_apply, orbitMap_apply, map_mul (α _), F.act_zpow, map_inv ν, _root_.inv_zpow, inv_inv]
        simp [Algebra.smul_def, F.commutes, -map_zpow₀]
        field_simp
  intro φ
  convert (admissible α S).sum_mem (t := .univ) fun i _ => (admissible α S).sum_mem (t := .univ) fun j _ =>
    (admissible α S).sum_mem (t := .univ) fun l _ => term l (φ ∘ₗ singleLinearMap k i j) (M i l) (N l j) using 2 with g
  rw [matrix_eq_sum_single (ρ g)]
  simp only [map_sum, Finset.sum_apply]
  congr! 2 with i _ j
  simpa [F.ι_smul, Algebra.algebraMap_eq_smul_one] using congrArg (ι <| coord (φ ∘ₗ singleLinearMap k i j) ·) (entry g i j)

end

theorem exists_weights {q : k →+* A} (F : IsFontaine α ν ι θ σ t q) {S : Subalgebra k B} (mem : ∀ a, ι a ∈ S)
    (eff : IsEffective α ι ρ) (span : Submodule.span B (fixedPeriods α ρ) = ⊤) : ∃ h : Multiset ℕ, h.card = r ∧
      (∀ i, Module.rank L (periodStep ι (fixedPeriods α ρ) (.span {t ^ i})) = h.countP (i ≤ ·)) ∧
      ∀ (n m : ℕ) (ρ' : G → Matrix _ _ L), (∀ g, ρ' g = (ν g ^ m)⁻¹ • wedge n (ρ g)) → IsAdmissible α ρ' ⊤ ∧
        (IsEffective α ι ρ' → ∀ s ∈ h.powersetCard n, m ≤ s.sum) ∧ ((∀ s ∈ h.powersetCard n, m ≤ s.sum) → IsAdmissible α ρ' S) := by
  let := q.toAlgebra
  change IsFontaine α ν ι θ σ t (algebraMap k A) at F
  obtain ⟨h, w, rank⟩ := F.exists_hasWeights eff span
  refine ⟨Finset.univ.val.map h, by simp, fun i => ?_, fun n m ρ' eq => ?_⟩
  · rw [F.rank_periodStep, rank, Multiset.countP_map, Fintype.card_subtype]; rfl
  obtain rfl := funext eq
  have w := (w.exterior n).twist m
  rw [forall_powersetCard h (m ≤ ·)]
  refine ⟨w.isAdmissible fun _ _ => trivial, fun eff s => mod_cast Int.sub_nonneg.1 (w.nonneg eff s), fun le => w.isAdmissible fun s a => ?_⟩
  rw [← Nat.cast_sum, ← Nat.cast_sub (le s), zpow_natCast]
  exact mul_mem (pow_mem (mem t) _) (mem a)

end IsFontaine

end FontaineMazurTheory.Local.Hodge
