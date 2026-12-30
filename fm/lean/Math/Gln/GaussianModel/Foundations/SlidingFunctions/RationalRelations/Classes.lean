import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Orbits
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Matrix Function Set
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ)

abbrev MotiveIndex : Type := parts k.fixingSubgroup (S.char ι)

def tr (σ : GalQ) (u : MotiveIndex S ι) : ℂ := mult k.fixingSubgroup (S.char ι) u * u.1 σ

def rat : Submodule ℚ (MotiveIndex S ι → ℂ) where
  carrier := {a | ∀ σ, S.FrobPow σ → a ⬝ᵥ tr S ι σ ∈ (⊥ : IntermediateField ℚ ℂ)}
  zero_mem' := by simp
  add_mem' h k σ f := by rw [add_dotProduct]; exact add_mem (h σ f) (k σ f)
  smul_mem' q _ h σ f := by rw [smul_dotProduct]; exact IntermediateField.smul_mem _ (h σ f)

variable {S ι} {M : Coefs ℓ} {x : Fin M.s → ℚ_[ℓ]} {a a' : MotiveIndex S ι → ℂ} {σ : GalQ}

def BelongsToCentralElement₂ (i : M.TypeIndex) (x : Fin M.s → ℚ_[ℓ]) (a : MotiveIndex S ι → ℂ) : Prop := ∀ σ, ι (fn M i x σ) = a ⬝ᵥ tr S ι σ

theorem BelongsToCentralElement₂.nsmul {i} (h : BelongsToCentralElement₂ i x a) (n : ℕ) : BelongsToCentralElement₂ i (n • x) (n • a) := fun σ => by rw [map_nsmul, Pi.smul_apply, map_nsmul, h, smul_dotProduct]

theorem MotiveIndex.mem (u : MotiveIndex S ι) : u.1 ∈ pieces k.fixingSubgroup (S.char ι) := mem_parts.1 u.2

theorem MotiveIndex.mult_ne (u : MotiveIndex S ι) : (mult k.fixingSubgroup (S.char ι) u : ℂ) ≠ 0 := mod_cast (mult_pos.2 u.mem).ne'

theorem tr_off (h : σ ∉ k.fixingSubgroup) : tr S ι σ = 0 := funext fun u => mul_eq_zero_of_right _ ((isIrr_of_mem u.mem).isChar.eq_zero h)

theorem tr_conj {g} (h : g ∈ k.fixingSubgroup) : tr S ι (g * σ * g⁻¹) = tr S ι σ := funext fun u => by
  rw [tr, mul_assoc, (isIrr_of_mem u.mem).isChar.mem_classes.2 g h, inv_mul_cancel_right, tr]

theorem mem_span_parts {y} : y ∈ Submodule.span ℂ (parts k.fixingSubgroup (S.char ι) : Set (GalQ → ℂ)) ↔ ∃ a, ∀ σ, y σ = a ⬝ᵥ tr S ι σ := by
  rw [Submodule.mem_span_finset']
  refine ⟨fun ⟨a, e⟩ => ⟨fun u => a u / mult k.fixingSubgroup (S.char ι) u, ?_⟩, fun ⟨a, e⟩ => ⟨fun u => a u * mult k.fixingSubgroup (S.char ι) u, ?_⟩⟩
  · simp only [← e, dotProduct, tr, ← mul_assoc, div_mul_cancel₀ _ (MotiveIndex.mult_ne _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, implies_true]
  · ext; simp only [e, dotProduct, tr, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem range_fn (o : M.IsModuleOfSystem S) : LinearMap.range (fn M 0) = translates ⊤ S.f := by
  have e (g) : fn M 0 ((M.act g *ᵥ M.f) ·) = fun σ => S.f (σ * g) := funext fun σ => by
    rw [fn_coe, ← o, dotProduct_mulVec]; simp [Coefs.form]
  refine le_antisymm ?_ (translates_le.2 fun g _ => ⟨_, e g⟩)
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, y, z, h⟩ := exists_multiple x
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ_[ℓ]) |>.2 z), Nat.cast_smul_eq_nsmul, ← map_nsmul, ← h]
  exact Submodule.span_le (p := (((translates ⊤ S.f).comap (fn M 0)).restrictScalars ℤ_[ℓ]).comap ((Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft _)).2
    (range_subset_iff.2 fun g => by exact mem_of_eq_of_mem (s := translates ⊤ S.f) (e g) (translate_mem _ (Subgroup.mem_top g))) (M.span_f.ge (x := y) trivial)

variable [Calculus]

theorem one_tr : 1 ⬝ᵥ tr S ι σ = S.char ι σ := by
  rw [one_dotProduct]; refine .trans ?_ (congrFun (S.isChar ι).sum_parts σ)
  rw [Finset.sum_apply, ← Finset.sum_coe_sort (parts ..)]; simp [tr]

theorem is_f (o : M.IsModuleOfSystem S) : BelongsToCentralElement₂ 0 (M.f ·) (1 : MotiveIndex S ι → ℂ) := fun σ => by rw [fn_coe, o, one_tr]; rfl

theorem mem_inf (a : MotiveIndex S ι → ℂ) : (a ⬝ᵥ tr S ι ·) ∈ translates ⊤ (S.char ι) ⊓ classes ℂ k.fixingSubgroup :=
  Characters.inf_classes (S.isChar ι) le_top ▸ mem_span_parts.2 ⟨a, fun _ => rfl⟩

theorem tr_adic (a : MotiveIndex S ι → ℂ) : (a ⬝ᵥ tr S ι ·) ∈ adic ι := mem_adic_of_mem_translates (S.isSystem ι).mem_adic (mem_inf a).1

theorem ext_tr (h : ∀ p σ, S.Good p → IsFrobMod p σ → a ⬝ᵥ tr S ι σ = a' ⬝ᵥ tr S ι σ) : a = a' := by
  have e := eq_of_adic (tr_adic a) (tr_adic a') ((usual_of_eventually (Links.eventually_good (S := S))).mono fun p g σ f => h p σ g f.mod)
  have i : LinearIndependent ℂ fun u : MotiveIndex S ι => u.1 := (Characters.independent k.fixingSubgroup).comp
    (fun u : MotiveIndex S ι => ⟨u, isIrr_of_mem u.mem⟩) fun _ _ e => Subtype.ext congr(($e).1)
  let m (u : MotiveIndex S ι) : ℂ := mult k.fixingSubgroup (S.char ι) u
  refine funext fun u => mul_right_cancel₀ u.mult_ne (Fintype.linearIndependent_iffₛ.1 i (a * m) (a' * m) (funext fun σ => ?_) u)
  simpa [dotProduct, tr, mul_assoc, m] using congrFun e σ

variable (S ι) in
theorem exists_basis : ∃ b : Module.Basis (MotiveIndex S ι) ℂ (MotiveIndex S ι → ℂ), ∀ j, ∃ p σ, S.Good p ∧ IsFrobMod p σ ∧ ∀ a, b.repr a j = a ⬝ᵥ tr S ι σ := by
  classical
  have sp : ⊤ ≤ Submodule.span ℂ {φ : Module.Dual ℂ (MotiveIndex S ι → ℂ) | ∃ p σ, S.Good p ∧ IsFrobMod p σ ∧ ∀ a, φ a = a ⬝ᵥ tr S ι σ} :=
    (Submodule.span_eq_top_of_ne_zero fun a n => by
      contrapose! n
      exact ext_tr fun p σ g f => (n ((dotProductBilin ℂ ℂ).flip (tr S ι σ)) ⟨p, σ, g, f, fun _ => rfl⟩).trans (zero_dotProduct _).symm).ge
  let b := (Module.Basis.ofSpan sp).dualBasis.map (Module.evalEquiv ℂ _).symm
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun ..)), fun j => ?_⟩
  simpa [b] using Module.Basis.ofSpan_subset sp ⟨(b.indexEquiv (Pi.basisFun ..)).symm j, rfl⟩

variable (S ι) in
def basis : Module.Basis (MotiveIndex S ι) ℂ (MotiveIndex S ι → ℂ) := (exists_basis S ι).choose

theorem basis_spec (j) : ∃ p σ, S.Good p ∧ IsFrobMod p σ ∧ ∀ a, (basis S ι).repr a j = a ⬝ᵥ tr S ι σ := (exists_basis S ι).choose_spec j

theorem repr_mem (h : a ∈ rat S ι) (j) : (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ) :=
  have ⟨_, σ, g, f, e⟩ := basis_spec j; e a ▸ h σ (g.frobPow f)

theorem exists_central (o : M.IsModuleOfSystem S) (h : fn M 0 x ∈ classes ℚ_[ℓ] k.fixingSubgroup) : ∃ a : MotiveIndex S ι → ℂ, BelongsToCentralElement₂ 0 x a :=
  mem_span_parts.1 <| (Characters.inf_classes (S.isChar ι) le_top).le <| (inf_classes_along ι S.f).ge <|
    Submodule.subset_span ⟨_, ⟨(range_fn o).le ⟨x, rfl⟩, h⟩, rfl⟩

theorem exists_central_of_orbits (o : M.IsModuleOfSystem S) (h : ∀ b : Orbit M, b.i = 0 → (b.σ ∉ k.fixingSubgroup → fn M 0 x b.σ = 0) ∧
    ∀ g ∈ k.fixingSubgroup, fn M 0 x (g * b.σ * g⁻¹) = fn M 0 x b.σ) : ∃ a : MotiveIndex S ι → ℂ, BelongsToCentralElement₂ 0 x a := by
  have c := continuous_fn 0 x
  refine exists_central o ⟨fun σ n => ?_, fun g m σ => ?_⟩
  · rw [ext_orbits M finite_empty c ((continuous_unit k.fixingSubgroup_isOpen).mul c) fun b _ e => ?_, Pi.mul_apply, unit_of_notMem n, zero_mul]
    rw [Pi.mul_apply, unit_apply]; split_ifs with m; exacts [(one_mul _).symm, by rw [(h b e).1 m, mul_zero]]
  · simpa [mul_assoc] using congrFun (ext_orbits M (f := fun σ => fn M 0 x (g * σ * g⁻¹)) finite_empty (by fun_prop) c fun b _ e => (h b e).2 g m) (σ * g)

theorem exists_is (o : M.IsModuleOfSystem S) (h : ∀ j, (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) : ∃ x : Fin M.s → _, BelongsToCentralElement₂ 0 x a := by
  let _ := ι.toAlgebra
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ_[ℓ] ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
  obtain ⟨t, c, c'⟩ := mem_inf a
  obtain ⟨x, e⟩ := (range_fn o).ge ((Submodule.span_eq _).le (comp_mem_span ((translates_along ι S.f).le t) φ))
  obtain ⟨a', i⟩ := exists_central (ι := ι) (x := x) o (e ▸ ⟨fun σ n => (congrArg φ (c σ n)).trans φ.map_zero, fun g m σ => congrArg φ (c' g m σ)⟩)
  suffices a' = a from ⟨x, this ▸ i⟩
  refine (basis S ι).ext_elem fun j => ?_
  obtain ⟨_, σ, -, -, r⟩ := basis_spec j
  obtain ⟨q, hq : (q : ℂ) = _⟩ := h j
  rw [r a', ← i, e, Function.comp, ← r, ← hq, ← map_ratCast ι]
  exact congr(ι ($l q))

theorem tr_eq {p τ} (g : S.Good p) (h : σ⁻¹ * τ ∈ inertia p) : tr S ι τ = tr S ι σ := funext fun u =>
  congrArg (_ * ·) (eq_of_mem_kernel (((g.isGood ι).of_mem (S.isChar ι) u.mem).le h))

variable [IntegerFacts]

variable (S ι) in
theorem tr_pow : ∃ C : ℕ, ∀ {p F}, S.Good p → IsFrobMod p F → ∀ (j : ℕ) u,
    IsIntegral ℤ (tr S ι (F ^ j) u) ∧ ‖tr S ι (F ^ j) u‖ ≤ ‖tr S ι 1 u‖ * (p ^ C) ^ j := by
  obtain ⟨β, s⟩ := S.small
  refine ⟨⌈β⌉₊, fun {p F} g f j u => ?_⟩
  by_cases m : F ^ j ∈ k.fixingSubgroup
  swap; · rw [tr_off m, Pi.zero_apply, norm_zero]; exact ⟨isIntegral_zero, by positivity⟩
  obtain ⟨Q, e, le⟩ := IntegerFacts.charpoly_pow g f m
  have c := (isIrr_of_mem u.mem).isChar
  have root {z} (h : z ∈ eigen u.1 (F ^ j)) : z ∈ Q.aroots ℂ := by
    have : z ∈ eigen (S.char ι) (F ^ j) := (S.isChar ι).eigen_eq_bind m ▸ Multiset.mem_bind.2 ⟨_, u.mem, h⟩
    rwa [S.eigen_char ι ⟨_, m⟩, e, Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)] at this
  refine ⟨(isIntegral_natCast _).mul (c.sum_eigen m ▸ .multiset_sum fun z h =>
    ⟨Q, Polynomial.monic_of_injective (RingHom.injective_int _) (e ▸ charpoly_monic _), (Polynomial.mem_aroots.1 (root h)).2⟩), ?_⟩
  rw [tr, tr, norm_mul, norm_mul, mul_assoc, ← c.cast_dim, Complex.norm_natCast (dim _), ← Real.rpow_natCast p]
  grw [c.norm_le m fun z h => le β s z (root h)]
  gcongr; exacts [mod_cast g.prime.pos, Nat.le_ceil β]

theorem isIntegral_tr (h : S.FrobPow σ) (u) : IsIntegral ℤ (tr S ι σ u) :=
  have ⟨_, _, j, g, f, e⟩ := h; tr_eq (ι := ι) g e ▸ ((tr_pow S ι).choose_spec g f j u).1

theorem one_mem_rat : 1 ∈ rat S ι := fun σ ⟨_, _, j, g, f, e⟩ => by
  obtain ⟨a, h, -⟩ := IntegerFacts.f_pow g f j
  rw [tr_eq g e, one_tr, System.char, h, map_intCast]; exact intCast_mem ..

theorem isIntegral_of_repr (h : ∀ j, (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) (u) : IsIntegral ℚ (a u) := by
  let A := algebraicClosure ℚ ℂ
  obtain ⟨φ, l⟩ := (Algebra.linearMap A ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  suffices (fun u => (φ (a u)).1) = a from this ▸ (φ (a u)).2
  refine (basis S ι).ext_elem fun j => ?_
  obtain ⟨_, σ, g, f, r⟩ := basis_spec j
  refine .trans ?_ congr(($l ⟨_, bot_le (a := A) (h j)⟩).1)
  change _ = (φ ((basis S ι).repr a j)).1
  simp only [r, dotProduct, map_sum, IntermediateField.coe_sum, mul_comm _ (tr ..)]
  exact Finset.sum_congr rfl fun u _ => congr($(φ.map_smul ⟨_, (isIntegral_tr (g.frobPow f) u).tower_top⟩ (a u)).1).symm

theorem exists_int (r : a ∈ rat S ι) (i : ∀ u, IsIntegral ℤ (a u)) : ∃ C : ℕ, ∀ {p F}, S.Good p → IsFrobMod p F → ∀ j : ℕ,
    ∃ n : ℤ, a ⬝ᵥ tr S ι (F ^ j) = n ∧ (0 < j → |(n : ℝ)| ≤ (p ^ C) ^ j) := by
  obtain ⟨C, h⟩ := tr_pow S ι
  obtain ⟨C', big⟩ := pow_unbounded_of_one_lt (∑ u, ‖a u‖ * ‖tr S ι 1 u‖) one_lt_two
  refine ⟨C' + C, fun {p F} g f j => ?_⟩
  obtain ⟨n, e⟩ := (IsIntegral.sum _ fun u _ => (i u).mul (h g f j u).1 : IsIntegral ℤ (a ⬝ᵥ tr S ι (F ^ j))).exists_int_iff_exists_rat.1
    (Exists.imp (fun _ => Eq.symm) (r _ ((g.frobPow f).pow j)))
  refine ⟨n, e, fun pos => ?_⟩
  rw [← Complex.norm_intCast, ← e, pow_add, mul_pow]
  refine (norm_sum_le_of_le (n := fun u => ‖a u‖ * ‖tr S ι 1 u‖ * (p ^ C) ^ j) _ fun u _ => by grw [norm_mul, (h g f j u).2, mul_assoc]).trans ?_
  grw [← Finset.sum_mul, big, le_self_pow₀ (one_le_pow₀ (n := C') (one_le_two (α := ℝ))) pos.ne']
  gcongr; exact mod_cast g.prime.two_le

theorem intClass (o : M.IsModuleOfSystem S) {x : Fin M.s → ℤ_[ℓ]} {a : M.TypeIndex → MotiveIndex S ι → ℂ} (h : ∀ i, BelongsToCentralElement₂ i (x ·) (a i)) (r : ∀ i, a i ∈ rat S ι)
    (int : ∀ i u, IsIntegral ℤ (a i u)) : M.IntClass S x := by
  have inj {b c : ℤ_[ℓ]} (e : ι b = ι c) : b = c := Subtype.ext (ι.injective e)
  simp only [BelongsToCentralElement₂, fn_coe] at h
  have val {i σ} {n : ℤ} (e : a i ⬝ᵥ tr S ι σ = n) : M.form i σ ⬝ᵥ x = M.int x i σ ∧ M.int x i σ = n := by
    have e : M.form i σ ⬝ᵥ x = n := inj (by simp [h, e])
    simp [Coefs.int, e]
  choose C l using fun i => exists_int (r i) (int i)
  have small {p F} (g : S.Good p) (f : IsFrobMod p F) (j) (pos : 0 < j) : M.Small x (F ^ j) ((p ^ ∑ i, C i) ^ j) := fun i => by
    obtain ⟨n, e, le⟩ := l i g f j
    refine ⟨(val e).1, (val e).2 ▸ (le pos).trans ?_⟩
    gcongr; exacts [mod_cast g.prime.pos, Finset.single_le_sum (by simp) (by simp)]
  exact ⟨⟨∑ i, C i, fun p σ g f => by simpa using small ((Links.coefs_good o).1 g) f.mod 1⟩,
    fun i σ ⟨_, _, j, g, f, e⟩ => (val ((congrArg _ (tr_eq g e)).trans (l i g f j).choose_spec.1)).1, fun g f => ⟨_, small g f⟩,
    fun i σ n => inj (by simp [h, tr_off n]), fun i σ g m => inj (by rw [h, h, tr_conj m])⟩

end GaussianFoundations.SlidingFunctions.Relations
