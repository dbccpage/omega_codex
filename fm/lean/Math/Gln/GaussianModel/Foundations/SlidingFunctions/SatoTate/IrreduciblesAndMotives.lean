import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Kernel

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField
open Systems hiding kernel classes
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ d m : ℕ} [Fact ℓ.Prime] {S S' : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ} {𝔭 : PrimeIndex k}
  {σ : k.fixingSubgroup} {H : Subgroup (GL (Fin S.r) ℂ)} {ρ : k.fixingSubgroup →* Mat m} {R : Mat S.r → Mat m}

theorem mem_roots_iff {x : Mat m} {z} : z ∈ x.charpoly.roots ↔ z ∈ spectrum ℂ x := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero]

theorem IsChevalleyReplica.of_scalar {x : Mat m} {φ a} {b : ℂ} (r : IsChevalleyReplica φ x (b • 1)) (h : a ∈ spectrum ℂ x) : φ a = b := by
  by_contra n
  have : IsUnit (x - a • 1) := IsArtinianRing.isUnit_iff_isLeftRegular.2 <| isLeftRegular_of_non_zero_divisor _ fun y e =>
    by_contra fun z => n (smul_left_injective ℂ z (by simpa using (r (a := a) (x := y) ⟨1, by simpa⟩).symm))
  exact spectrum.mem_iff.1 h (by simpa [Algebra.algebraMap_eq_smul_one] using this.neg)

variable (S ι) in
structure Extends (d : ℕ) (ρ : k.fixingSubgroup →* Mat m) (R : Mat S.r → Mat m) : Prop where
  poly : IsPoly R
  smul (t : ℂ) (x) : R (t • x) = t ^ d • R x
  eq (σ : k.fixingSubgroup) : R (S.hom ι σ) = ρ σ

theorem Extends.one (e : Extends S ι d ρ R) : R 1 = 1 := by simpa using e.eq 1

theorem Extends.mul (e : Extends S ι d ρ R) {x y} (a : x ∈ core S ι w) (b : y ∈ core S ι w) : R (x * y) = R x * R y :=
  have := e.poly
  zariski.eq a (fun x => R (x * y)) (R · * R y) <| forall_normal fun σ t _ _ =>
    zariski.eq b (fun y => R (t ^ w • S.hom ι σ * y)) (R (t ^ w • S.hom ι σ) * R ·) <| forall_normal fun _ _ _ _ => by simp [e.smul, ← map_mul, e.eq]

def Extends.rep (e : Extends S ι d ρ R) (f : IsForm (core S ι w) (mats H)) : H →ₜ* Mat m where
  toFun h := R h.1
  map_one' := e.one
  map_mul' a b := e.mul (f.mem a) (f.mem b)
  continuous_toFun := continuous_matrix fun i j => (polynomials.continuous (e.poly.entry i j).mem).comp (by fun_prop)

namespace IsTensorPower
variable (p : IsTensorPower S d S')
include p

theorem hom (ι : ℚ_[ℓ] →+* ℂ) : ∃ e : Fin S'.r ≃ _, ∀ σ, (S'.ρ σ).map ⇑ι = (tensor d (S.hom ι σ)).submatrix e e :=
  p.imp fun e h σ => by ext; simp [h, tensor_apply, System.hom]

theorem good (g : S.GoodAt 𝔭) : S'.GoodAt 𝔭 := g.imp fun _ => And.imp_left fun g => ⟨g.1, g.2, fun i => (g.3 i).imp fun _ h => by
  obtain ⟨e, p⟩ := p
  ext; rw [p, ← tensor_apply, h]; simp [one_apply]⟩

theorem exists_extends (U : Motive S' ι) : ∃ R, Extends S ι d U.ρ R := by
  obtain ⟨A, n, a⟩ := U.piece
  obtain ⟨B, b⟩ := exists_left_inv U.irreducible n a
  obtain ⟨e, h⟩ := p.hom ι
  exact ⟨fun x => B * ((tensor d x).submatrix e e * A), .matMul (.const B) (.matMul (.of_entries fun i j => isPoly_tensor.entry (e i) (e j)) (.const A)),
    by simp [tensor_smul, submatrix_smul], fun σ => by rw [← h, a, ← Matrix.mul_assoc, b, one_mul]⟩

end IsTensorPower

variable [Calculus]

theorem exists_power (S : System k ℓ) : ∀ d, ∃ S', IsTensorPower S d S'
  | 0 =>
    have ⟨a, b, c⟩ := Calculus.of_finite (k := k) (ℓ := ℓ) (r := 1) 1 finite_range_const fun _ => ⟨1, by simp⟩
    ⟨⟨1, 1, a, b, 0, c⟩, Equiv.ofUnique (Fin 1) _, fun _ (a b : Fin 1) => by simp [Subsingleton.elim a b]⟩
  | d + 1 =>
    have ⟨S', e, h⟩ := exists_power S d
    have ⟨T, f, t⟩ := (Calculus.links S).exists_tensor S'
    ⟨T, f.symm.trans (((Equiv.refl _).prodCongr e).trans (Fin.consEquiv fun _ => _)), by simp [t, h, Fin.prod_univ_succ]⟩

theorem OneWeight.twist_iff (W : OneWeight S ι w) (f : IsForm (core S ι w) (mats H)) {V : Type} [AddCommGroup V] [Module ℂ V] {F G : Mat S.r → V}
    (p : IsPoly F) (q : IsPoly G) (d m : ℕ) (a : ∀ (t : ℂ) x, F (t • x) = t ^ d • F x) (b : ∀ (t : ℂ) x, G (t • x) = t ^ m • G x) :
    (∀ h : H, F h.1 = G h.1) ↔ ∃ j : ℤ, ∀ σ, F (S.hom ι σ) = cyclo ι σ ^ j • G (S.hom ι σ) := by
  refine ⟨fun h => ?_, fun ⟨j, e⟩ h => ?_⟩
  · have key (σ : k.fixingSubgroup) (t : ℂ) (n : t ≠ 0) (e : cyclo ι σ * t ^ 2 = 1) : F (S.hom ι σ) = t ^ (w * m - w * d) • G (S.hom ι σ) := by
      have := zariski.eq (f.mem_zariski (subset_zariski (normal_mem e))) F G (forall_mem_range.2 h)
      rw [zpow_sub₀ n, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (zpow_ne_zero _ n)]
      simpa [a, b, _root_.zpow_mul] using this
    obtain ⟨j, i | i⟩ := Int.even_or_odd' (w * m - w * d)
    all_goals
      refine ⟨-j, fun σ => ?_⟩
      obtain ⟨t, n, e⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    · rw [key σ t n e, i, eq_inv_of_mul_eq_one_left e]; simp [_root_.zpow_mul]
    have := (key σ t n e).symm.trans (key σ (-t) (by simpa) (by simpa))
    rw [Odd.neg_zpow ⟨j, i⟩, ← sub_eq_zero, ← sub_smul] at this
    simp [key σ t n e, (smul_eq_zero.1 this).resolve_left (by simp [zpow_ne_zero _ n])]
  obtain ⟨u, v, rfl⟩ : ∃ u v : ℕ, j = u - v := ⟨j.toNat, (-j).toNat, by omega⟩
  simpa using zariski.eq (W.mem_core.1 (f.mem h)) (fun x => x.2 ^ v • F x.1) (fun x => x.2 ^ u • G x.1) <| forall_mem_range.2 fun σ =>
    show cyclo ι σ ^ v • F (S.hom ι σ) = cyclo ι σ ^ u • G (S.hom ι σ) by simp [e, smul_smul, zpow_sub₀, cyclo_ne_zero, mul_div_cancel₀]

theorem hasWeight_of [Weights] (U : Motive S ι) (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) (h : ∀ z ∈ spectrum ℂ (U.ρ σ), ‖z‖ = size w 𝔭) : U.HasWeight w := by
  obtain ⟨v, e, -⟩ := Weights.purity k ℓ S ι U
  have := Fin.pos_iff_nonempty.1 U.irreducible.1
  obtain ⟨z, m⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (U.ρ σ)
  rwa [(size_inj (w' := v)).1 ((h z m).symm.trans (congr_arg _ (e 𝔭 σ g f z (mem_roots_iff.2 m))))]

theorem OneWeight.of_prime [Weights] (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) (h : ∀ z ∈ ((S.ρ σ).charpoly.map ι).roots, ‖z‖ = size w 𝔭) :
    OneWeight S ι w := fun U => hasWeight_of U g f fun z i => h z <| by
  rw [← S.eigen_char, (S.isChar ι).eigen_eq_bind σ.2]
  exact Multiset.mem_bind.2 ⟨_, U.char_mem, eigen_char U.ρ σ ▸ mem_roots_iff.2 i⟩

theorem OneWeight.power [Weights] (W : OneWeight S ι w) (p : IsTensorPower S d S') : OneWeight S' ι (d * w) := fun U => by
  obtain ⟨R, e⟩ := p.exists_extends U
  obtain ⟨𝔭, g⟩ := exists_goodAt S
  have := (IsChevalleyReplica.scalar (φ := fun z => ‖z‖) fun _ => W.norm_eq g (frob 𝔭)).map (by simp) (by simp) e.poly (by simp [← map_pow, e.eq])
  rw [e.smul, e.one, e.eq] at this
  exact hasWeight_of U (p.good g) (frob 𝔭) fun z m => (this.of_scalar m).trans (by simp [size_eq, _root_.zpow_mul'])

namespace Extends
variable (e : Extends S ι d ρ R) (f : IsForm (core S ι w) (mats H))
include e

omit [Calculus] in
theorem irreducible_iff : IsIrreducible (e.rep f) ↔ IsIrreducible ρ := by
  refine and_congr_right' (forall_congr' fun V => imp_congr_left ?_)
  have p (v) : IsPoly fun x => R x *ᵥ v := (IsPoly.linear ((mulVecBilin ℂ ℂ).flip v)).comp e.poly
  refine ⟨fun s σ v m => ?_, fun s h v m => zariski.mem (f.mem h) _ (forall_normal fun σ t _ _ => ?_) (p v)⟩
  · obtain ⟨t, n, r⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    simpa [e.smul, e.eq, smul_mulVec, V.smul_mem_iff (pow_ne_zero d (zpow_ne_zero w n))] using
      zariski.mem (f.mem_zariski (subset_zariski (normal_mem r))) _ (U := V) (forall_mem_range.2 fun h => by exact s h v m) (p v)
  · simpa only [e.smul, e.eq, smul_mulVec] using V.smul_mem _ (s σ v m)

variable (W : OneWeight S ι w)
include W

theorem eq_one_iff : (∀ h, e.rep f h = 1) ↔ ∃ j : ℤ, ∀ σ, ρ σ = cyclo ι σ ^ j • 1 :=
  (W.twist_iff f e.poly (.const 1) d 0 e.smul (by simp)).trans (by simp [e.eq])

theorem trace {h : H} (i : IsFrobAt 𝔭 σ) (c : IsClass S ι w 𝔭 h) : (e.rep f h).trace = (ρ σ).trace / size (d * w) 𝔭 := by
  obtain ⟨g, m, s⟩ := c σ i
  rw [W.mem_kernel] at m
  have := (s.replica.map rfl (fun _ _ => rfl) e.poly fun n => show R (S.hom ι σ ^ n) = R (S.hom ι σ) ^ n by simp [← map_pow, e.eq]).charpoly
  rw [eq_div_iff size_ne_zero, ← e.eq, trace_eq_neg_charpoly_nextCoeff (R _), show S.hom ι σ = (S.ρ σ).map ι from rfl, this,
    ← trace_eq_neg_charpoly_nextCoeff, e.smul, Units.val_mul, Units.val_mul, e.mul (mul_mem m (f.mem h)) (envelope.inv_mem m), e.mul m (f.mem h),
    trace_smul, trace_mul_cycle, ← e.mul (envelope.inv_mem m) m, g.inv_mul, e.one, one_mul, mul_comm, size_eq, size_eq, _root_.zpow_mul', zpow_natCast]
  rfl

end Extends

omit [Calculus] in
theorem exists_motive (f : IsForm (core S ι w) (mats H)) {π : H →ₜ* Mat m} (i : IsIrreducible π) : ∃ d ρ R, ∃ e : Extends S ι d ρ R, e.rep f = π ∧
    ∀ S', IsTensorPower S d S' → ∃ A : Matrix (Fin S'.r) (Fin m) ℂ, A ≠ 0 ∧ ∀ σ, (S'.ρ σ).map ι * A = A * ρ σ := by
  obtain ⟨d, A, a, n⟩ := f.exists_tensor π ⟨0, i.1⟩
  obtain ⟨B, b⟩ := exists_left_inv i n a
  let R (x : Mat S.r) := B * (tensor d x * A)
  have q : IsPoly fun x : Mat S.r => tensor d x * A := isPoly_tensor.matMul (.const A)
  have p : IsPoly R := .matMul (.const B) q
  have r (h : H) : R h.1 = π h := by simp only [R, a]; rw [← Matrix.mul_assoc, b, one_mul]
  have s (σ) : tensor d (S.hom ι σ) * A = A * R (S.hom ι σ) := by
    obtain ⟨t, n, e⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    simpa [R, tensor_smul, zpow_ne_zero w n] using zariski.eq (f.mem_zariski (subset_zariski (normal_mem e))) (tensor d · * A) (A * R ·)
      (forall_mem_range.2 fun h => by rw [r, a]) q (.matMul (.const A) p)
  refine ⟨d, ⟨⟨fun σ => R (S.hom ι σ), by simp [R, b]⟩, fun σ τ => ?_⟩, R, ⟨p, by simp [R, tensor_smul], fun _ => rfl⟩, DFunLike.ext _ _ r, fun S' p => ?_⟩
  · change B * _ = B * _ * _
    rw [map_mul, map_mul, Matrix.mul_assoc, s τ]; simp only [Matrix.mul_assoc]
  obtain ⟨e, h⟩ := p.hom ι
  refine ⟨A.submatrix e id, fun z => n (by ext i j; simpa using congr($z (e.symm i) j)), fun σ => ?_⟩
  rw [h, submatrix_mul_equiv, s]; rfl

theorem OneWeight.dictionary (W : OneWeight S ι w) (f : IsForm (core S ι w) (mats H)) : AutomorphicFormDictionary S ι w H := by
  have iff {S' : System k ℓ} {U : Motive S' ι} {d R π} (e : Extends S ι d U.ρ R) : Restricts U π ↔ e.rep f = π := by
    have p (a b) : IsPoly fun x : Mat S.r × ℂ => R x.1 a b := (e.poly.comp IsPoly.id.fst).entry a b
    refine ⟨fun r => ?_, fun h a b => ⟨_, (p a b).mem, fun σ => congr($(e.eq σ) a b), fun x => congr($h x a b)⟩⟩
    ext h a b
    obtain ⟨g, m, u, v⟩ := r a b
    exact (zariski.eq (W.mem_core.1 (f.mem h)) _ g (forall_mem_range.2 fun σ => by rw [u, ← e.eq]; rfl) (p a b) (.of_mem m)).trans (v h)
  refine ⟨fun p U => ?_, fun π i => ?_, fun {d₁ d₂} _ _ p₁ p₂ U₁ U₂ π₁ π₂ r₁ r₂ => ?_⟩
  · obtain ⟨R, e⟩ := p.exists_extends U
    exact ⟨_, (iff e).2 rfl, (e.irreducible_iff f).2 U.irreducible, fun _ _ _ _ => e.trace f W⟩
  · obtain ⟨d, ρ, R, e, rfl, h⟩ := exists_motive f i
    obtain ⟨S', p⟩ := exists_power S d
    have := Fin.pos_iff_nonempty.1 i.1
    exact ⟨d, S', p, ⟨_, ρ, (e.irreducible_iff f).1 i, h S' p⟩, e.rep f, (iff (by exact e)).2 rfl, 1, one_ne_zero, by simp⟩
  obtain ⟨R₁, e₁⟩ := p₁.exists_extends U₁
  obtain ⟨R₂, e₂⟩ := p₂.exists_extends U₂
  rw [← (iff e₁).1 r₁, ← (iff e₂).1 r₂, Motive.IsTwist, exists_comm]
  refine exists_congr fun A => (and_congr_right' ?_).trans exists_and_left.symm
  exact (W.twist_iff f (e₂.poly.matMul (.const A)) (.matMul (.const A) e₁.poly) d₂ d₁ (by simp [e₂.smul]) (by simp [e₁.smul])).trans (by simp [e₁.eq, e₂.eq])

end GaussianFoundations.SlidingFunctions.SatoTate
