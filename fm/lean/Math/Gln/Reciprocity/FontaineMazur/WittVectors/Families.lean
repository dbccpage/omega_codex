import Gln.Reciprocity.FontaineMazur.WittVectors.PeriodAction

noncomputable section

open NumberField Function FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine
open scoped NNReal Matrix

namespace FontaineMazurTheory.Witt

open Real (exp log)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {κ n : Type} [Fintype κ] [Fintype n] [DecidableEq n] {w : ℕ}

section Module
variable {𝓡 V : Type*} [CommRing 𝓡] [AddCommGroup V] (f : 𝓡 →+* AddMonoid.End V) {χ τ : 𝓡} {Ψ : κ → n → 𝓡} {c : κ → V} {m : n → V}

theorem equations_iff (unit : IsUnit χ) {R R' : Matrix n n 𝓡} (inv : R * R' = 1) :
    (∀ a, f (χ * τ) (m a) = ∑ b, f (χ * ∑ a', R' a a' * Ψ b a') (c b)) ↔ ∀ a, f τ (∑ a', f (R a a') (m a')) = ∑ b, f (Ψ b a) (c b) := by
  let _ := Module.compHom V f
  have cancel {R R' : Matrix n n 𝓡} (inv : R * R' = 1) (v : n → V) (a) : ∑ a', R a a' • ∑ a'', R' a' a'' • v a'' = v a := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← Matrix.mul_apply, inv, Matrix.one_apply]
  show (∀ a, (χ * τ) • m a = ∑ b, (χ * ∑ a', R' a a' * Ψ b a') • c b) ↔ ∀ a, τ • ∑ a', R a a' • m a' = ∑ b, Ψ b a • c b
  simp only [mul_smul, Finset.sum_smul, ← Finset.smul_sum, unit.smul_left_cancel, Finset.sum_comm (γ := κ)]
  simp only [Finset.smul_sum (r := τ), smul_comm τ]
  exact ⟨fun h a => by simp only [h, cancel inv], fun h a => by simp only [← h, cancel (mul_eq_one_comm.1 inv)]⟩

omit [DecidableEq n] in
theorem consequence (inj : Injective (f τ)) (h : ∀ a, f τ (m a) = ∑ b, f (Ψ b a) (c b)) {x : n → 𝓡} {y : κ → 𝓡}
    (zero : ∀ b, f (∑ a, x a * Ψ b a + y b * τ) (c b) = 0) : ∑ a, f (x a) (m a) + ∑ b, f (y b) (c b) = 0 := inj <| by
  let _ := Module.compHom V f
  have smul (r v) : f r v = r • v := rfl
  simp only [smul, add_smul, Finset.sum_smul, mul_smul] at h zero ⊢
  simp only [smul_add, Finset.smul_sum, smul_comm τ, h, smul_zero]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun b _ => zero b

end Module

def Encodes {O : Type} [CommRing O] {k : ℕ} (θ : O →+* PadicAlgClosureIntegers₄ ℓ) (w : ℕ) (Ψ : κ → n → Bmax ℓ) (R : Matrix n n ℤ_[ℓ])
    (M : Matrix n (κ ⊕ n) (Fin k → O)) : Prop :=
  ∃ (χ : ℤ_[ℓ]) (R' : Matrix n n ℤ_[ℓ]) (Q : WittVector ℓ O) (Φ : n → κ → WittVector ℓ O), IsUnit χ ∧ R * R' = 1 ∧
    (∀ c, c * entries k Q = 0 → c = 0) ∧ M = graphRows (entries k Q) (.of fun a b => entries k (Φ a b)) ∧
    Represents k (WittVector.map θ Q) (χ • twoPiI ℓ ^ w) ∧ ∀ a b, Represents k (WittVector.map θ (Φ a b)) (χ • ∑ a', R' a a' • Ψ b a')

omit [Fintype κ] in
theorem Encodes.free {O : Type} [CommRing O] {k : ℕ} {θ : O →+* PadicAlgClosureIntegers₄ ℓ} {Ψ : κ → n → Bmax ℓ} {R} {M : Matrix n (κ ⊕ n) (Fin k → O)} :
    Encodes θ w Ψ R M → FreeRows M := fun ⟨_, _, _, _, _, _, regular, eq, _⟩ => eq ▸ freeRows_graphRows regular _

def ofCoordinates {C A Z : Type} [AddCommGroup C] [AddCommGroup A] [AddCommGroup Z] (eC : C ≃+ (κ → Z)) (eA : A ≃+ (n → Z)) :
    (κ ⊕ n → Z) ≃+ C × A := AddEquiv.trans ⟨.sumArrowEquivProdArrow κ n Z, fun _ _ => rfl⟩ (eC.prodCongr eA).symm

variable {I : Type} {S : Scale I} {P : I → Traces.Points} {C A : I → Type} [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)]
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {k : I → ℕ} {O : I → Type} [∀ i, CommRing (O i)]
  (W : ∀ i, ℝ → Stacks (Fin (k i) → O i) (ℓ ^ k i) (P i)) (eC : ∀ i, C i ≃+ (κ → ZMod (ℓ ^ k i))) (eA : ∀ i, A i ≃+ (n → ZMod (ℓ ^ k i)))
  {δ u : I → ℝ} {M M' : ∀ i, Matrix n (κ ⊕ n) (Fin (k i) → O i)}

variable (u M) in
abbrev solutions (i : I) : (P i).Point (C i × A i) := (P i).relabel (ofCoordinates (eC i) (eA i)).toEquiv ((W i (u i)).solutionGroupPoint (M i))

omit [DecidableEq n] in
variable (S u) in
theorem isCrudeSubgroup_solutions (free : ∀ i, FreeRows (M i)) : S.IsCrudeSubgroup₂ (solutions W eC eA u M) := (isCrudeSubgroup S _ free).relabel _

abbrev coordinate {β : ∀ i, (P i).Pairing} (E : Elements S β) (m : E.El A) (a : n) := E.proj a (E.map (fun i => (eA i).toAddMonoidHom) m)

variable [S.Moderate fun i => ZMod (ℓ ^ k i)]

omit [DecidableEq n] [∀ i, Finite (A i)] hℓ in
include eA in
variable (S) in
theorem moderate_of_coordinates : S.Moderate A := .of_injective inferInstance _ fun i => (eA i).injective

omit [DecidableEq n] in
theorem dim_solutions {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β) (free : ∀ i, FreeRows (M i)) :
    E.dim (E.group (solutions W eC eA u M)) = E.entropy C := by
  have := isCrudeSubgroup_solutions S W eC eA u free
  have := moderate_of_coordinates S eC
  have := moderate_of_coordinates S eA
  simp [E.dim_group, solutions, Stacks.mass_crude_of_freeRows _ (free _), Elements.entropy, fun i => Nat.card_congr (eC i).toEquiv, Nat.card_fun]

variable {W} {β : ∀ i, ℝ → (P i).Pairing} [∀ i δ, (β i δ).IsLocal] {θ : ∀ i, O i →+* PadicAlgClosureIntegers₄ ℓ} (h : ∀ i, OnBand (W i) (β i) (θ i))
  {e : ℕ} (witness : ∀ i, HasWitness e (k i) (θ i)) {Ψ : I → κ → n → Bmax ℓ} (mem : ∀ i b a, Ψ i b a ∈ listed (k i) (θ i))
  {R R' : I → Matrix n n ℤ_[ℓ]} (hM : ∀ i, Encodes (θ i) w (Ψ i) (R i) (M i)) {f : ∀ i, A i →+ A i}
  (hf : ∀ i m, eA i (f i m) = (R i).map (PadicInt.toZModPow (k i)) *ᵥ eA i m)

variable (w) in
theorem periodOp_pow_injective (E : Elements S fun i => β i (exp (u i) / 2)) :
    Injective (periodOp h (below_half u) E ((fun i => ⟨_, (witness i).mem⟩) ^ w)) := by
  rw [map_pow]
  refine (periodOp_bijective h _ E witness fun i => ?_).1.iterate w
  rw [sub_sub, Real.exp_sub]
  gcongr
  linarith [Real.add_one_le_exp (1 + √(k i)), Real.sqrt_nonneg (k i)]

include h witness mem hM hf

theorem mem_solutions (E : Elements S fun i => β i (exp (u i) / 2)) {c m} : E.pair c m ∈ E.group (solutions W eC eA u M) ↔
    ∀ a, periodOp h (below_half u) E ((fun i => ⟨_, (witness i).mem⟩) ^ w) (coordinate eA E (E.map f m) a) =
      ∑ b, periodOp h (below_half u) E (fun i => ⟨_, mem i b a⟩) (coordinate eC E c b) := by
  have crude := isCrudeSubgroup S (fun i => W i (u i)) fun i => (hM i).free
  choose χ R' Q Φ unit inv regular eq hQ hΦ using hM
  obtain rfl := funext eq
  have place (i) := (h i).atPlace ((below_half u).pos i)
  let g (i) := (ofCoordinates (eC i) (eA i)).symm.toAddMonoidHom
  let const (z : I → ℤ_[ℓ]) (i) : listed (k i) (θ i) := algebraMap _ _ (z i)
  have unit' : IsUnit (const χ) := Pi.isUnit_iff.2 fun i => (unit i).map _
  have opQ := periodOp_eq h (below_half u) E (b := Q) (const χ * (fun i => ⟨_, (witness i).mem⟩) ^ w) fun i => by
    simpa only [Pi.mul_apply, Pi.pow_apply, Subalgebra.coe_mul, Subalgebra.coe_pow, const, Subalgebra.coe_algebraMap, Algebra.smul_def] using hQ i
  have opΦ (a b) := periodOp_eq h (below_half u) E (b := (Φ · a b)) (const χ * ∑ a', const (R' · a a') * fun i => ⟨_, mem i b a'⟩) fun i => by
    simpa only [Pi.mul_apply, Finset.sum_apply, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, const, Subalgebra.coe_algebraMap,
      Algebra.smul_def] using hΦ i a b
  have image (a) : coordinate eA E (E.map f m) a = ∑ a', periodOp h (below_half u) E (const (R · a a')) (coordinate eA E m a') := by
    simp only [fun z => periodOp_const h (below_half u) E (const z) z fun _ => SModEq.sub_mem.1 .rfl, coordinate, Elements.proj,
      ← E.comp_map, ← E.sum_map]
    exact DFunLike.congr_fun (E.map_congr fun i m => by simp [hf, Matrix.mulVec, dotProduct]) m
  have left (b) : E.proj (.inl b) (E.map g (E.pair c m)) = coordinate eC E c b := by
    rw [E.proj_map (fun i => (Pi.evalAddMonoidHom _ b).comp ((eC i).toAddMonoidHom.comp (.fst _ _))) fun _ _ => rfl]
    simp only [E.comp_map, E.fst_map, E.fst_pair]; rfl
  have right (a) : E.proj (.inr a) (E.map g (E.pair c m)) = coordinate eA E m a := by
    rw [E.proj_map (fun i => (Pi.evalAddMonoidHom _ a).comp ((eA i).toAddMonoidHom.comp (.snd _ _))) fun _ _ => rfl]
    simp only [E.comp_map, E.snd_map, E.snd_pair]; rfl
  simp only [image]
  refine Iff.trans ?_ (equations_iff _ unit' (R := .of fun a a' => const (R · a a')) (R' := .of fun a a' => const (R' · a a'))
    (Matrix.ext fun a a' => funext fun i => by
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.mul_apply, const, ← map_mul, ← map_sum]
      rw [← Matrix.mul_apply, inv, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      exacts [map_one _, map_zero _]))
  simp only [Matrix.of_apply, opQ, opΦ, ← left, ← right]
  refine Iff.trans ?_ (mem_graphRows E (Ψ := fun i => .of fun a b => entries (k i) (Φ i a b)) regular
    (acts S u place fun i => map_mem_admissible.1 (hQ i).1) (fun a b => acts S u place fun i => map_mem_admissible.1 (hΦ i a b).1) fun v v' same => ?_)
  · rw [E.group_relabel crude.self]
    exact Set.mem_image_iff_of_inverse (E.map_map_eq_self (by simp [g])) (E.map_map_eq_self (by simp [g]))
  replace same := (opQ v).trans (same.trans (opQ v').symm)
  rw [map_mul] at same
  exact periodOp_pow_injective w h witness E ((unit'.map (periodOp h (below_half u) E)).smul_left_cancel.1 same)

theorem map_mem_solutions (hM' : ∀ i, Encodes (θ i) w (Ψ i) (R' i) (M' i)) {g : ∀ i, A i →+ A i}
    (hg : ∀ i m, eA i (f i (g i m)) = (R' i).map (PadicInt.toZModPow (k i)) *ᵥ eA i m) (hu : Below δ u) (E : Elements S fun i => β i (δ i))
    {c m} (hm : E.pair c m ∈ E.group (solutions W eC eA u M')) : E.pair c (E.map g m) ∈ E.group (solutions W eC eA u M) := by
  have := moderate_of_coordinates S eC
  have := moderate_of_coordinates S eA
  have eq {β} (E : Elements S (P := P) β) (c m) : E.map (fun i => (AddMonoidHom.id (C i)).prodMap (g i)) (E.pair c m) = E.pair c (E.map g m) := by simp
  rw [← eq]
  refine map_mem_of_deeper (fun i => (h i).anti (hu.pos i) (hu.le i)) (isCrudeSubgroup_solutions S W eC eA u fun i => (hM' i).free)
    (isCrudeSubgroup_solutions S W eC eA u fun i => (hM i).free) _ (fun E => E.forall_pair.2 fun c m hm => ?_) E _ hm
  rw [eq, mem_solutions eC eA h witness mem hM hf, ← E.comp_map]
  exact (mem_solutions eC eA h witness mem hM' (f := fun i => (f i).comp (g i)) hg E).1 hm

theorem obeys (hu : Below δ u) (comparable : ∀ i, exp (u i - 1 - √(k i)) ≤ δ i) (E : Elements S fun i => β i (δ i)) (j : I → ℕ) {c m}
    (hm : E.pair c m ∈ E.group (solutions W eC eA (fun i => u i + j i * log ℓ) M)) :
    (operators h hu E witness comparable).Obeys w Ψ j (coordinate eC E c) (coordinate eA E (E.map f m)) := by
  intro (x : n → ∀ i, listed (k i) (θ i)) (y : κ → ∀ i, listed (k i) (θ i)) zero
  have := moderate_of_coordinates S eC
  have := moderate_of_coordinates S eA
  have hu' : Below δ fun i => u i + j i * log ℓ := hu.mono fun i => le_add_of_nonneg_right (by positivity)
  let g : n ⊕ κ → ∀ i, C i × A i →+ ZMod (ℓ ^ k i) := Sum.elim
    (fun a i => (Pi.evalAddMonoidHom _ a).comp ((eA i).toAddMonoidHom.comp ((f i).comp (.snd _ _))))
    fun b i => (Pi.evalAddMonoidHom _ b).comp ((eC i).toAddMonoidHom.comp (.fst _ _))
  have eq {δ u} (hu : Below δ u) (E : Elements S fun i => β i (δ i)) (c m) : ∑ t, periodOp h hu E (Sum.elim x y t) (E.map (g t) (E.pair c m)) =
      ∑ a, periodOp h hu E (x a) (coordinate eA E (E.map f m) a) + ∑ b, periodOp h hu E (y b) (coordinate eC E c b) := by
    simp only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, E.comp_map, E.fst_map, E.fst_pair, E.snd_map, E.snd_pair]; rfl
  refine Eq.trans ?_ (sum_periodOp_of_deeper h hu' E (isCrudeSubgroup_solutions S W eC eA _ fun i => (hM i).free) g (Sum.elim x y)
    (fun E' => E'.forall_pair.2 fun c m hm => ?_) _ hm)
  · rw [eq]
    refine congrArg₂ _ ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => periodOp_frobenius h hu E j hu' (fun _ => rfl) _
  rw [eq]
  refine consequence _ (periodOp_pow_injective w h witness E') ((mem_solutions eC eA h witness mem hM hf E').1 hm) fun b => ?_
  choose z hz same using (zero · b)
  let N (i) : listed (k i) (θ i) := algebraMap ℤ_[ℓ] _ (ℓ ^ k i)
  refine (congrArg (periodOp h _ E' · _) (a₂ := N * fun i => ⟨z i, hz i⟩) (funext fun i => Subtype.ext ?_)).trans ?_
  · simpa only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
      AddSubmonoidClass.coe_finsetSum, N, map_pow, map_natCast, SubringClass.coe_natCast] using same i
  simp only [map_mul]
  refine (periodOp_const h _ E' N (ℓ ^ k ·) (fun _ => SModEq.sub_mem.1 .rfl) _).trans ?_
  rw [E'.map_congr (g := fun _ => 0) fun i a => by rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self]; exact zero_mul a, E'.zero_map]

end FontaineMazurTheory.Witt
