import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.ConjugateTorus
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Automorphisms

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable {B : Torus W ι} {Λ' : Submodule ℤ W} {b : V} {z : ι → ℂ}

variable (σ A Λ H b z) in
def const : ℂ := Classical.epsilon fun c : ℂ => ∀ f ∈ A.theta Λ H, shift (cls σ A H) z (twist σ f) = c • twist σ (shift H (A.emb b) f)

variable (A) in
def pinned : Set (Matrix ι ι ℂ × ((ι → ℂ) → ℂ)) := {x | ∃ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ) (r : ℕ) (a : Fin r → V), A.Ample Λ x.1 ∧ x.2 ∈ A.theta Λ x.1 ∧
  (∀ i, shift x.1 (A.emb (a i)) x.2 0 ∈ toC.fieldRange) ∧ ∀ g ∈ A.theta Λ x.1, (∀ i, shift x.1 (A.emb (a i)) g 0 = 0) → g = 0}

variable (A) in
def translates : Set ((ι → ℂ) → ℂ) := {f | ∃ x ∈ pinned A, ∃ q b, toC q • shift x.1 (A.emb b) x.2 = f}

theorem countable_translates : (translates A).Countable := by
  have := A.finite
  let b := finBasis ℚ V
  have := b.repr.injective.countable
  have r : {H | A.Rational H}.Countable := ((Set.countable_pi fun _ => Set.countable_pi fun _ => Set.countable_range ((↑) : ℚ → ℝ)).preimage
    (f := fun H i j => A.form H (b i) (b j)) fun H K e => herm_ext (LinearMap.congr_fun₂ (f := imForm H) (g := imForm K)
      (LinearMap.BilinForm.ext_basis (A.realBasis b) fun i j => by simpa [form] using congr($e i j)))).mono
    (by exact fun H r i j => (r.2 ..).imp fun _ => Eq.symm)
  have p : (pinned A).Countable := by
    refine (r.biUnion fun H _ => Set.countable_iUnion fun s : Finset V => Set.countable_iUnion fun r => Set.countable_iUnion fun a : Fin r → V =>
      Set.countable_iUnion fun q : Fin r → Qbar => Set.Subsingleton.countable (s := {x : _ × _ | x.1 = H ∧ x.2 ∈ A.theta (.span ℤ s) H ∧
        (∀ i, toC (q i) = shift H (A.emb (a i)) x.2 0) ∧ ∀ g ∈ A.theta (.span ℤ s) H, (∀ i, shift H (A.emb (a i)) g 0 = 0) → g = 0})
      fun x ⟨e, m, u, h⟩ y ⟨f, n, v, _⟩ => Prod.ext (e.trans f.symm) (sub_eq_zero.1 (h _ (sub_mem m n) fun i => by rw [map_sub, Pi.sub_apply, ← u, v, sub_self]))).mono ?_
    rintro x ⟨Λ, i, r, a, t, m, v, h⟩
    obtain ⟨s, rfl⟩ := i.fg
    choose q v using v
    simp only [Set.mem_iUnion]; exact ⟨_, t.rational, s, r, a, q, rfl, m, v, h⟩
  exact (p.image2 Set.countable_univ fun x (y : Qbar × V) => toC y.1 • shift x.1 (A.emb y.2) x.2).mono
    (by exact fun _ ⟨x, m, q, b, e⟩ => ⟨x, m, (q, b), trivial, e⟩)

theorem translates_pull [DecidableEq ι] {M : Matrix ι ι ℂ} (i : IsUnit M) (u : V ≃ₗ[ℚ] W) (e : ∀ a, B.emb (u a) = M *ᵥ A.emb a) (m : f ∈ translates B) :
    (fun z => f (M *ᵥ z)) ∈ translates A := by
  obtain ⟨⟨H, f⟩, ⟨Λ, _, r, a, t, m, v, h⟩, q, b, rfl⟩ := m
  have := i.invertible
  refine ⟨⟨Mᴴ * H * M, fun z => f (M *ᵥ z)⟩, ⟨_, isLattice_comap Λ u, r, u.symm ∘ a, ⟨t.1.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit i), fun x m y n => ?_⟩,
    linear_mem_theta (B := B) (L := Λ) (by exact fun a h => ⟨u a, h, e a⟩) m, by simpa [shift_linear, ← e, -shift_apply] using v, fun g n z => ?_⟩, q, u.symm b, by simp [shift_linear, ← e, -shift_apply, Pi.smul_def]⟩
  · simpa only [form, herm_conj_mul, e] using t.2 (u x) m (u y) n
  have k (b) : M⁻¹ *ᵥ B.emb b = A.emb (u.symm b) := by rw [← u.apply_symm_apply b, e]; simp
  have := h (fun z => g (M⁻¹ *ᵥ z)) (by
    convert linear_mem_theta (A := B) (Λ := Λ) (fun b h => ⟨_, by simpa using h, (k b).symm⟩) n using 2
    simp [← mul_assoc, ← conjTranspose_mul]) fun i => by simpa [k] using z i
  ext z; simpa using congrFun this (M *ᵥ z)

variable [A.HasCM]

theorem exists_generator [DecidableEq ι] {χ : ι → ℂ} (m : diagonal χ ∈ ends A) (i : Function.Injective (Sum.elim χ (star χ))) :
    ∃ w, (∀ i, A.emb w i ≠ 0) ∧ ∀ z, z ∈ A.emb.range ↔ ∃ d ∈ Algebra.adjoin ℚ {χ}, d * A.emb w = z := by
  obtain ⟨w, n⟩ := A.denseRange_emb.exists_mem_open (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ne (x := 0)) ⟨1, by simp⟩
  replace n (i) : A.emb w i ≠ 0 := n i trivial
  have l : Algebra.adjoin ℚ {χ} ≤ (ends A).comap (diagonalAlgHom ℚ) := Algebra.adjoin_singleton_le m
  have k {d} (h : d ∈ Algebra.adjoin ℚ {χ}) : d * A.emb w ∈ A.emb.range := by convert l h w; ext; simp [mulVec_diagonal]
  refine ⟨w, n, fun z => ⟨?_, fun ⟨d, h, e⟩ => e ▸ k h⟩⟩
  rintro ⟨b, rfl⟩; by_contra h
  obtain ⟨φ, o, z⟩ := Submodule.exists_le_ker_of_notMem (p := ((Algebra.adjoin ℚ {χ}).toSubmodule.map (.mulRight ℚ (A.emb w))).comap A.emb) h
  obtain ⟨ψ, e⟩ := exists_real_linear A (φ.smulRight 1)
  have := (Submodule.span_le (p := (ψ ∘ₗ .mulRight ℝ (A.emb w)).ker)).2 (Set.range_subset_iff.2 fun j : ℕ => by
    have m := pow_mem (Algebra.self_mem_adjoin_singleton ℚ χ) j
    obtain ⟨a, h⟩ := k m
    exact show ψ (χ ^ j * _) = 0 by rw [← h, e]; simpa using z ⟨_, m, h.symm⟩) (mem_span_pow i (A.emb b / A.emb w))
  exact o (by simpa [e, show A.emb b / A.emb w * A.emb w = A.emb b by ext; simp [n]] using this)

section
variable [Λ.IsLattice ℚ] (p : (b, -z) ∈ periods σ A Λ) (a : A.Ample Λ H)
include p a

theorem const_spec : ∀ f ∈ A.theta Λ H, shift (cls σ A H) z (twist σ f) = const σ A Λ H b z • twist σ (shift H (A.emb b) f) :=
  Classical.epsilon_spec (exists_const a p)

theorem const_one (i : ∀ x ∈ Λ, ∃ k : ℤ, A.form H b x = 2 * k) : const σ A Λ H b z = 1 := const_eq_one a i fun f m e => (const_spec p a f m).trans (by rw [e])

theorem const_add (a' : A.Ample Λ H') : const σ A Λ (H + H') b z = const σ A Λ H b z * const σ A Λ H' b z := by
  obtain ⟨f, m, u⟩ := exists_ev_ne a σ (b, 0)
  obtain ⟨g, n, v⟩ := exists_ev_ne a' σ (b, 0)
  have e := const_spec p (a.add a') _ (mul_mem_theta m n)
  rw [((conj_theta σ a m).mul (conj_theta σ a' n)).eq, cls_add a a', shift_mul, shift_mul, const_spec p a f m, const_spec p a' g n,
    ((conj_ev a m b).mul (conj_ev a' n b)).eq, smul_mul_smul] at e
  exact mul_right_cancel₀ (mul_ne_zero u v) (congrFun e 0).symm

theorem const_pow {k : ℕ} (m : k • b ∈ Λ) : const σ A Λ H b z ^ k = 1 := by
  obtain rfl | q := k.eq_zero_or_pos
  · simp
  rw [← const_one p (a.nsmul q) fun x n => by rw [nsmul_form, ← form_nsmul_left]; exact a.even _ m x n]; clear m
  induction k, q using Nat.le_induction with
  | base => simp
  | succ k q h => rw [succ_nsmul, const_add p (a.nsmul q) a, ← h, pow_succ]

theorem const_mem : ∃ q ≠ 0, toC q = const σ A Λ H b z := by
  obtain ⟨k, q, m⟩ := exists_nsmul_mem Λ b
  obtain ⟨r, e⟩ := exists_rat_eq_cis_of_pow_eq_one q (const_pow p a m)
  have := toC_phase_eq_cis_of_rat ⟨r, rfl⟩
  exact ⟨_, (map_ne_zero toC).1 (this ▸ cis_ne_zero₂ r), this.trans e.symm⟩

end

theorem translates_twist [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] (t : Twin σ A Λ B Λ') (m : f ∈ translates A) : ∃ g ∈ translates B, Conj σ f g := by
  obtain ⟨⟨H, f⟩, ⟨L, _, r, x, a, m, v, h⟩, q, b, rfl⟩ := m
  obtain ⟨L', _, t⟩ := t.exists_level L
  obtain ⟨ρ, k⟩ := t.exists_addr
  choose u p using fun a => (L'.mkQ_surjective (ρ (L.mkQ a))).imp fun b e => (k a b).1 e.symm
  have s (q) : σ (toC q) ∈ toC.fieldRange := mem_range_toComplex <|
    have : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ
    (this.1 q).algHom (σ.toRingHom.comp toC).toRatAlgHom
  choose c n e using fun b => const_mem (p b) a
  have w {g} (m : g ∈ A.theta L H) (b) : shift (cls σ A H) (B.emb (u b)) (twist σ g) 0 = toC (c b) * σ (shift H (A.emb b) g 0) := by
    rw [const_spec (p b) a g m, e, ← (conj_ev a m b).value]; rfl
  obtain ⟨q', o⟩ := s q
  refine ⟨_, ⟨⟨cls σ A H, twist σ f⟩, ⟨L', ‹_›, r, fun i => u (x i), t.ample a, t.twist_mem a m, fun i => ?_, fun g l z => ?_⟩, q' / c b, u b, ?_⟩, (conj_ev a m b).smul _⟩
  · obtain ⟨q, e⟩ := v i; rw [w m, ← e]; exact mul_mem ⟨_, rfl⟩ (s q)
  · obtain ⟨g, l', rfl⟩ := (t.image a).ge l
    rw [h g l' fun i => by simpa [w l', n, -shift_apply] using z i, Conj.zero.eq]
  · rw [const_spec (p b) a f m, ← e, smul_smul, ← map_mul, div_mul_cancel₀ _ (n b), o]; rfl

theorem coeff_taylor_scale (h : Differentiable ℂ f) (d : ι → ℂ) (m : ι →₀ ℕ) : coeff m (taylor fun z => f (d * z)) = coeff m (taylor f) * ∏ i, d i ^ m i := by
  have : HasTaylor (fun z => f (d * z)) fun m => coeff m (taylor f) * ∏ i, d i ^ m i := fun z => by
    convert hasTaylor_taylor h (d * z) using 2
    exact (mul_assoc ..).trans (by simp [mul_pow, Finset.prod_mul_distrib])
  rw [this.taylor_eq]; rfl

theorem ratio_mem {g : ι → (ι → ℂ) → ℂ} (m : f ∈ translates A) (n : ∀ i, g i ∈ translates A) (e : ι →₀ ℕ) :
    coeff e (taylor f) / ∏ i, coeff (.single i 1) (taylor (g i)) ^ e i ∈ toC.fieldRange := by
  classical
  refine mem_range_of_countable ((countable_translates (A := A)).image2 (Set.countable_pi fun _ => countable_translates (A := A))
    fun f g => coeff e (taylor f) / ∏ i, coeff (.single i 1) (taylor (g i)) ^ e i) fun σ s => ?_
  obtain ⟨Λ, _⟩ := A.exists_isLattice
  obtain ⟨B, t⟩ := exists_twin σ A Λ
  obtain ⟨χ, c, i⟩ := exists_cm A
  have x (i) : σ (χ i) = χ i := by
    obtain ⟨q, e⟩ := mem_range_of_countable (z := χ i) (Set.countable_range (Sum.elim χ (star χ))) fun τ _ => by simpa [exists_or, eq_comm] using exists_eigen τ c i
    rw [← e, s]
  have := t.hasComplexMultiplication
  obtain ⟨a, p, u⟩ := exists_generator c i
  obtain ⟨b, q, v⟩ := exists_generator (A := B) (fun b => by simpa [x] using t.mem_range t c b) i
  let d := B.emb b / A.emb a
  have D (z) : diagonal d *ᵥ z = d * z := funext (mulVec_diagonal _ _)
  have k (z) : d * (z * A.emb a) = z * B.emb b := by ext i; have := p i; simp [d]; field_simp
  obtain ⟨l, h⟩ := exists_map (A := A) (B := B) (P := diagonal d) fun y => (v _).2 (((u _).1 ⟨y, rfl⟩).imp fun z e => ⟨e.1, by rw [← e.2, D, k]⟩)
  have T {f} (m : f ∈ translates A) : ∃ g ∈ translates A, ∀ e, coeff e (taylor g) = σ (coeff e (taylor f)) * ∏ i, d i ^ e i := by
    obtain ⟨g, m, c⟩ := translates_twist t m
    refine ⟨_, translates_pull (M := diagonal d) (by simp [Pi.isUnit_iff, d, p, q]) (.ofBijective l ?_) h m, fun e => by simp [D, coeff_taylor_scale c.right, c.taylor_eq]⟩
    have := A.finite
    suffices Function.Surjective l from ⟨LinearMap.injective_iff_surjective.2 this, this⟩
    intro y
    obtain ⟨z, m, e⟩ := (v _).1 ⟨y, rfl⟩
    exact ((u _).2 ⟨z, m, rfl⟩).imp fun x f => B.emb_injective (by rw [h, f, D, k, e])
  obtain ⟨f', m, u⟩ := T m
  choose g' n v using fun i => T (n i)
  refine ⟨f', m, g', n, ?_⟩
  simp [u, v, Finsupp.single_apply, mul_pow, Finset.prod_mul_distrib]
  exact mul_div_mul_right _ _ (by simp [Finset.prod_ne_zero_iff, d, p, q])

end Galois
end SteinbergForms.Abelian
