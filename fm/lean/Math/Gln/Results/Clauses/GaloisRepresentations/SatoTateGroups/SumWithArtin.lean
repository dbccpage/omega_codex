import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function Matrix
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup cyclotomic coordinates Represents)
open scoped ComplexOrder

namespace MainClauses.ArithmeticGeometry.Name
open CharactersWithLocalConditions (Fld)
open Lift (U)

namespace Step

theorem pull {Z ι κ : Type} (u : Z → ι → ℂ) (w : Z → κ → ℂ) (h : ∀ j, ∃ p : MvPolynomial ι ℂ, ∀ z, p.eval (u z) = w z j) (f : MvPolynomial κ ℂ) :
    ∃ p : MvPolynomial ι ℂ, ∀ z, p.eval (u z) = f.eval (w z) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨.C c, fun z => by simp⟩
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun z => by rw [map_add, map_add, hp, hq]⟩
  | mul_X f j hf =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := h j
    exact ⟨p * q, fun z => by rw [map_mul, map_mul, hp, hq, MvPolynomial.eval_X]⟩

variable {n m : ℕ}

def top (Y : Matrix (Fin (n + m)) (Fin (n + m)) ℂ) : Matrix (Fin n) (Fin n) ℂ := Y.submatrix (Fin.castAdd m) (Fin.castAdd m)
def bot (Y : Matrix (Fin (n + m)) (Fin (n + m)) ℂ) : Matrix (Fin m) (Fin m) ℂ := Y.submatrix (Fin.natAdd n) (Fin.natAdd n)

theorem top_sum (M : Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin m) (Fin m) ℂ) : top (Name.sum M N) = M := by
  ext i j; simp [top, Name.sum]

theorem bot_sum (M : Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin m) (Fin m) ℂ) : bot (Name.sum M N) = N := by
  ext i j; simp [bot, Name.sum]

theorem pull_sum (N : Matrix (Fin m) (Fin m) ℂ) (f : MvPolynomial (Option (Fin (n + m) × Fin (n + m))) ℂ) :
    ∃ p : MvPolynomial (Option (Fin n × Fin n)) ℂ, ∀ M t, p.eval (coordinates M t) = f.eval (coordinates (Name.sum M N) t) := by
  refine (pull (fun z : Matrix (Fin n) (Fin n) ℂ × ℂ => coordinates z.1 z.2) (fun z => coordinates (Name.sum z.1 N) z.2) ?_ f).imp fun p hp M t => hp (M, t)
  rintro (_ | ⟨i, j⟩)
  · exact ⟨.X none, fun z => by simp [coordinates]⟩
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · exact ⟨.X (some (i, j)), fun z => by simp [coordinates, Name.sum]⟩
  · exact ⟨0, fun z => by simp [coordinates, Name.sum]⟩
  · exact ⟨0, fun z => by simp [coordinates, Name.sum]⟩
  · exact ⟨.C (N i j), fun z => by simp [coordinates, Name.sum]⟩

theorem pull_top (f : MvPolynomial (Option (Fin n × Fin n)) ℂ) :
    ∃ p : MvPolynomial (Option (Fin (n + m) × Fin (n + m))) ℂ, ∀ Y t, p.eval (coordinates Y t) = f.eval (coordinates (top Y) t) := by
  refine (pull (fun z : Matrix (Fin (n + m)) (Fin (n + m)) ℂ × ℂ => coordinates z.1 z.2) (fun z => coordinates (top z.1) z.2) ?_ f).imp fun p hp M t => hp (M, t)
  rintro (_ | ⟨i, j⟩)
  · exact ⟨.X none, fun z => by simp [coordinates]⟩
  · exact ⟨.X (some (Fin.castAdd m i, Fin.castAdd m j)), fun z => by simp [coordinates, top]⟩

def directSumMatrixHom (n m : ℕ) : GL (Fin n) ℂ × U m →* Matrix (Fin (n + m)) (Fin (n + m)) ℂ where
  toFun z := Name.sum z.1.val z.2.val
  map_one' := by simp [Name.sum]
  map_mul' z w := by simp [Name.sum, fromBlocks_multiply]

def sg (n m : ℕ) : GL (Fin n) ℂ × U m →* GL (Fin (n + m)) ℂ := (directSumMatrixHom n m).toHomUnits

theorem directSumMap_val (z : GL (Fin n) ℂ × U m) : (sg n m z).val = Name.sum z.1.val z.2.val := rfl

theorem sg_injective : Injective (sg n m) := fun z w h => by
  have h' : Name.sum z.1.val z.2.val = Name.sum w.1.val w.2.val := congrArg Units.val h
  refine Prod.ext (Units.ext ?_) (Subtype.ext ?_)
  · simpa only [top_sum] using congrArg top h'
  · simpa only [bot_sum] using congrArg bot h'

theorem continuous_sg₂ : Continuous (sg n m) := by
  have h : Continuous fun z => (sg n m z).val :=
    ((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  have h' : Continuous fun z => (sg n m z⁻¹).val :=
    ((Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp continuous_snd).matrix_conjTranspose).matrix_reindex _ _
  simpa only [← map_inv] using h'

theorem compact_top (C : Subgroup (GL (Fin (n + m)) ℂ)) (hC : IsCompact (C : Set (GL (Fin (n + m)) ℂ))) (h : ∀ y ∈ C, ∃ z, sg n m z = y) :
    IsCompact ((C.comap (sg n m)).map (MonoidHom.fst _ _) : Set (GL (Fin n) ℂ)) := by
  have e (z : GL (Fin n) ℂ × U m) : (top (sg n m z).val, MulOpposite.op (top (sg n m z)⁻¹.val)) = Units.embedProduct _ z.1 := by
    rw [← map_inv, directSumMap_val, directSumMap_val, top_sum, top_sum]; rfl
  have c : Continuous fun y : GL (Fin (n + m)) ℂ => (top y.val, MulOpposite.op (top y⁻¹.val)) :=
    (Units.continuous_val.matrix_submatrix _ _).prodMk (MulOpposite.continuous_op.comp (Units.continuous_coe_inv.matrix_submatrix _ _))
  rw [Units.isEmbedding_embedProduct.isCompact_iff]
  convert hC.image c using 1
  ext w
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨sg n m z, hz, e z⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := h y hy
    exact ⟨z.1, ⟨z, hy, rfl⟩, (e z).symm⟩

theorem part_reindex {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (e : p ≃ q) {M s : Matrix p p ℂ} (h : FontaineMazurTheory.SatoTate.IsUnitaryPart M s) :
    FontaineMazurTheory.SatoTate.IsUnitaryPart (reindex e e M) (reindex e e s) := by
  intro α k v hv
  have h1 : (reindex e e M - α • 1) ^ k = reindex e e ((M - α • 1) ^ k) := by
    have := map_pow (reindexAlgEquiv ℂ ℂ e) (M - α • 1) k
    rw [map_sub, map_smul, map_one] at this
    exact this.symm
  rw [h1, reindex_apply, submatrix_mulVec_equiv] at hv
  have h2 := h α k (v ∘ e) (funext fun i => by simpa using congrFun hv (e i))
  rw [reindex_apply, submatrix_mulVec_equiv]
  funext i
  simpa using congrFun h2 (e.symm i)

theorem part_self (N : Matrix (Fin m) (Fin m) ℂ) (h1 : Nᴴ * N = 1) (h2 : N * Nᴴ = 1) : FontaineMazurTheory.SatoTate.IsUnitaryPart N N := by
  intro α k v hv
  have c : (N - α • 1)ᴴ * (N - α • 1) = (N - α • 1) * (N - α • 1)ᴴ := by
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub, h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, mul_comm α]
    abel
  have adj (w) (hw : (N - α • 1) *ᵥ w = 0) : (N - α • 1)ᴴ *ᵥ w = 0 := by
    rw [← self_mul_conjTranspose_mulVec_eq_zero, ← c, conjTranspose_mul_self_mulVec_eq_zero]; exact hw
  have one : (N - α • 1) *ᵥ v = 0 := by
    induction k generalizing v with
    | zero => rw [pow_zero, one_mulVec] at hv; rw [hv, mulVec_zero]
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec] at hv
      rw [← conjTranspose_mul_self_mulVec_eq_zero, ← mulVec_mulVec]
      exact adj _ (ih _ hv)
  have two := adj v one
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one] at two
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at one two
  by_cases h0 : v = 0
  · rw [h0, mulVec_zero, smul_zero]
  have e : (α * star α) • v = (1 : ℂ) • v := by
    rw [mul_smul, ← two, ← mulVec_smul, ← one, mulVec_mulVec, h1, one_mulVec, one_smul]
  have e' := congrArg norm (smul_left_injective ℂ h0 e)
  rw [norm_mul, norm_star, norm_one] at e'
  have : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
  rw [one, this, Complex.ofReal_one, div_one]

variable {k : Fld} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : AdicGaloisHom k ℓ n} {a : AbsGaloisGroupOf k →ₜ* U m} {R' : AdicGaloisHom k ℓ (n + m)}

omit [NumberField k] in
theorem coset (ha : IsOpen {g | a g = 1}) (g : AbsGaloisGroupOf k) : {h | a h = a g} ∈ 𝓝 g := by
  refine mem_of_superset ((ha.preimage (continuous_const.mul continuous_id : Continuous fun h : AbsGaloisGroupOf k => g⁻¹ * h)).mem_nhds (by simp)) fun h hh => ?_
  have : a (g⁻¹ * h) = 1 := hh
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

theorem into (ha : IsOpen {g | a g = 1}) (hR : ∀ g, (R' g).val.map σ = Name.sum ((R g).val.map σ) (a g).val) {x g} (h : Near σ R x g) :
    LiesOver σ R' Set.univ (sg n m (x, a g)) := fun f hf => by
  obtain ⟨p, hp⟩ := pull_sum (a g).val f
  rw [directSumMap_val, ← hp]
  refine h _ (coset ha g) p fun u hu => ?_
  rw [hp, ← show a u = a g from hu, ← hR]
  exact hf u trivial

theorem onto (ha : IsOpen {g | a g = 1}) (hR : ∀ g, (R' g).val.map σ = Name.sum ((R g).val.map σ) (a g).val) {y g} (h : Near σ R' y g) :
    ∃ x, Near σ R x g ∧ sg n m (x, a g) = y := by
  have e : y.val = Name.sum (top y.val) (a g).val := by
    ext i j
    obtain ⟨p, hp⟩ := pull_sum (a g).val (.X (some (i, j)))
    obtain ⟨q, hq⟩ := pull_top (m := m) p
    have := h _ (coset ha g) (.X (some (i, j)) - q) fun u hu => by
      rw [map_sub, hq, hp, hR, top_sum, show a u = a g from hu, sub_self]
    rw [map_sub, hq, hp, MvPolynomial.eval_X, MvPolynomial.eval_X, sub_eq_zero] at this
    exact this
  have d : (top y.val).det ≠ 0 := fun h0 => by
    have := y.det_ne_zero
    rw [e, Name.sum, det_reindex_self, det_fromBlocks_zero₂₁, h0, zero_mul] at this
    exact this rfl
  refine ⟨.mkOfDetNeZero _ d, fun S hS f hf => ?_, Units.ext e.symm⟩
  obtain ⟨q, hq⟩ := pull_top (m := m) f
  refine (hq y.val 1).symm.trans (h S hS q fun u hu => ?_)
  rw [hq, hR, top_sum]
  exact hf u hu

end Step

open Step in
theorem s_step : St_generic → St_near → St_step := by
  intro hg hn k _ n ℓ _ σ R K hK G hG m a R' ha hR
  have := (hg k).1
  have L : NearLaws σ R := hn k n ℓ σ R
  have L' : NearLaws σ R' := hn k (n + m) ℓ σ R'
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.2
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.closed.isCompact
  let π : G →* GL (Fin (n + m)) ℂ := (sg n m).comp ((K.subtype.prodMap a.toMonoidHom).comp G.subtype)
  have hπ (u : G) : π u = sg n m (u.val.1.val, a u.val.2) := rfl
  have c : Continuous π := continuous_sg₂.comp ((continuous_subtype_val.prodMap a.continuous).comp continuous_subtype_val)
  have inn {x g} (h : Near σ R x g) : sg n m (x, a g) ∈ algebraicGroup σ.toRingHom R' := (L'.univ _).1 (into ha hR h)
  have out {y} (h : y ∈ algebraicGroup σ.toRingHom R') : ∃ x g, Near σ R x g ∧ sg n m (x, a g) = y := by
    obtain ⟨g, -, h'⟩ := L'.point _ y isCompact_univ ((L'.univ y).2 h)
    obtain ⟨x, hx⟩ := onto ha hR h'
    exact ⟨x, g, hx⟩
  refine ⟨π.range, ⟨π.rangeRestrict, c.subtype_mk _⟩, ⟨⟨?_, isCompact_range c⟩, fun C hC le y hy => ?_⟩, π.rangeRestrict_surjective, fun u hu => ?_, fun u hu => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact inn ((hG.mem _ _).1 u.2)
  · have hle : (C.comap (sg n m)).map (MonoidHom.fst _ _) ≤ K := by
      refine hK.2 ⟨?_, compact_top C hC.2 fun y hy => ?_⟩ fun x hx => ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨x, g, h, e⟩ := out (hC.1 hz)
        obtain rfl := sg_injective e
        exact (L.univ x).1 (h _ univ_mem)
      · obtain ⟨x, g, -, e⟩ := out (hC.1 hy)
        exact ⟨_, e⟩
      · obtain ⟨g, h⟩ := hG.left ⟨x, hx⟩
        exact ⟨(x, a g), le ⟨⟨_, h⟩, rfl⟩, rfl⟩
    obtain ⟨x, g, h, rfl⟩ := out (hC.1 hy)
    exact ⟨⟨(⟨x, hle ⟨(x, a g), hy, rfl⟩⟩, g), (hG.mem _ _).2 h⟩, rfl⟩
  · have e : (u.val.1.val, a u.val.2) = 1 := sg_injective ((congrArg Subtype.val hu).trans (map_one _).symm)
    exact ⟨Subtype.ext (congrArg Prod.fst e), congrArg Prod.snd e⟩
  · obtain ⟨y, hy, hs⟩ := hu
    refine ⟨_, inn hy, ?_⟩
    have e : sg n m (y, a 1) * π u * (sg n m (y, a 1))⁻¹ = sg n m (y * u.val.1.val * y⁻¹, a u.val.2) := by
      rw [hπ, ← map_inv, ← map_mul, ← map_mul]
      simp
    have t : FontaineMazurTheory.SatoTate.IsUnitaryPart ((R' u.val.2).val.map σ) (sg n m (y, a 1) * π u * (sg n m (y, a 1))⁻¹).val := by
      rw [e, hR, directSumMap_val]
      exact part_reindex _ (SatoTateMaximalCompact.GeneralisedEigenspaceScalar.blocks (ψ := fun α => α / ‖α‖) hs (part_self _ (a u.val.2).2.1 (a u.val.2).2.2))
    exact t

end MainClauses.ArithmeticGeometry.Name
