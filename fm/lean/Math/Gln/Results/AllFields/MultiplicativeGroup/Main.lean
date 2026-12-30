import Gln.Results.AllFields.NormalCone.Statement
import Gln.Results.AllFields.MultiplicativeGroup.InverseLimits
import Gln.Results.AllFields.CohomologyOfPairs.Continuity
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace GmLimit

variable {O G : Scheme.{0}} {q : G ⟶ O} {s : Γ(G, ⊤)}

theorem affine (h : IsGm q s) : IsAffineHom q ∧ LocallyOfFiniteType q := by
  let x := AffineSpace.coord O (0 : Fin 1)
  let U := 𝔸(Fin 1; O).basicOpen x
  have c : fn (AffineSpace.homOfVector q fun _ : Fin 1 => s) x = s := AffineSpace.homOfVector_appTop_coord _ _ _
  have hu : IsUnit (fn U.ι x) := RingedSpace.isUnit_of_isUnit_germ _ _ _ fun y _ => (Scheme.mem_basicOpen_top _ _ y).1 (by
    rw [← Scheme.preimage_basicOpen_top]
    exact y.2)
  obtain ⟨b, ⟨b₁, b₂⟩, -⟩ := h.2 _ (U.ι ≫ 𝔸(Fin 1; O) ↘ O) _ hu
  obtain ⟨a, ha⟩ : ∃ a : G ⟶ U, a ≫ U.ι = AffineSpace.homOfVector q fun _ => s := ⟨_, IsOpenImmersion.lift_fac _ _ (by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : y ∈ (AffineSpace.homOfVector q fun _ : Fin 1 => s) ⁻¹ᵁ U := by
      rw [Scheme.preimage_basicOpen_top]
      exact (congrArg G.basicOpen c).ge ((G.basicOpen_of_isUnit h.1).ge trivial)
    exact this)⟩
  have w : a ≫ U.ι ≫ 𝔸(Fin 1; O) ↘ O = q := by rw [← Category.assoc, ha, AffineSpace.homOfVector_over]
  have : IsIso a := ⟨b, (h.2 G q s h.1).unique ⟨by rw [Category.assoc, b₁, w], by rw [fn_comp_g1, b₂, ← fn_comp_g1, ha, c]⟩ ⟨Category.id_comp _, fn_id_g1 _⟩, by
    rw [← cancel_mono U.ι, Category.assoc, ha, Category.id_comp]
    refine AffineSpace.hom_ext (by rw [Category.assoc, AffineSpace.homOfVector_over, b₁]) fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (fn_comp_g1 _ _ _).trans ((congrArg (fn b) c).trans b₂)⟩
  rw [← w]
  exact ⟨inferInstance, inferInstance⟩

theorem unit (h : IsGm q s) : ∃ e : O ⟶ G, e ≫ q = 𝟙 O ∧ fn e s = 1 ∧ (G.basicOpen (s - 1) : Set G) = (Set.range e)ᶜ := by
  obtain ⟨e, ⟨e₁, e₂⟩, -⟩ := h.2 O (𝟙 O) 1 isUnit_one
  refine ⟨e, e₁, e₂, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro hy ⟨x, rfl⟩
    have : x ∈ e ⁻¹ᵁ G.basicOpen (s - 1) := hy
    have z : fn e (s - 1) = 0 := by rw [fn, map_sub, map_one]; exact sub_eq_zero.2 e₂
    rw [Scheme.preimage_basicOpen_top] at this
    exact ((congrArg O.basicOpen z).trans (O.basicOpen_zero _)).le this
  · by_contra hn
    let a := G.fromSpecResidueField y
    have z : fn a (s - 1) = 0 := (basicOpen_eq_bot_iff _).1 (by
      rw [← Scheme.preimage_basicOpen_top]
      exact bot_unique fun t ht => hn (G.fromSpecResidueField_apply y t ▸ ht))
    have z' : fn a s = 1 := by
      rw [fn, map_sub, map_one] at z
      exact sub_eq_zero.1 z
    have w : (a ≫ q) ≫ e = a := (h.2 _ (a ≫ q) 1 isUnit_one).unique
      ⟨by rw [Category.assoc, e₁, Category.comp_id], by rw [fn_comp_g1, e₂]; exact map_one _⟩ ⟨rfl, z'⟩
    obtain ⟨t⟩ : Nonempty (Spec (G.residueField y)) := inferInstance
    refine hy ⟨(a ≫ q) t, ?_⟩
    rw [← Scheme.Hom.comp_apply, w]
    exact G.fromSpecResidueField_apply y _

theorem finiteType {S : Scheme.{0}} {f : O ⟶ S} (hf : IsSeparatedOfFiniteType f) (h : IsAffineHom q ∧ LocallyOfFiniteType q) : IsSeparatedOfFiniteType (q ≫ f) := by
  obtain ⟨_, _, _⟩ := hf
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem torsion (C : St_Chg) (ℓ : ℕ) [Fact ℓ.Prime] (U : O.Opens) (i n : ℕ) (x : RelativeEtaleCohomology₂ U (Zn ℓ n) i) : (ℓ : ℤ_[ℓ]) ^ n • x = 0 := by
  obtain ⟨-, e, -⟩ := C ℓ n
  obtain ⟨y, rfl⟩ := (e U i).surjective x
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_self, zero_smul, map_zero]

theorem exact {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] (R : St_Rel k ℓ) (g : G ⟶ Spec (.of k)) (e : O ⟶ G) {f} (h : e ≫ g = f) {V' V W} (t : IsTriple e V' V W) (m n) :
    Exact (relPull g ℓ (𝟙 G) (Category.id_comp g) V' V m n) (relPull g ℓ e h V W m n) := by
  subst h
  obtain ⟨δ, -, H⟩ := R.longExactSequence₃ g e V' V W t
  exact ((H m).2 n).1

end GmLimit

open GmLimit in
theorem gm : OpenClosedFunctorLaws → St_Chg → St_Rels → St_GmLevel → St_Lift → St_All → St_Gm := by
  intro S C R H L A k _ ℓ _ O G f q s V i hf hq
  obtain ⟨e, e₁, e₂, e₃⟩ := unit hq
  have hg := finiteType hf (affine hq)
  have := (affine hq).1
  have : IsClosedImmersion (e ≫ q) := e₁ ▸ inferInstance
  have w : e ≫ q ≫ f = f := by rw [← Category.assoc, e₁, Category.id_comp]
  have hV : V = e ⁻¹ᵁ q ⁻¹ᵁ V := by rw [← Scheme.Hom.comp_preimage, e₁]; rfl
  have t : IsTriple e (q ⁻¹ᵁ V ⊓ G.basicOpen (s - 1)) (q ⁻¹ᵁ V) V := ⟨.of_comp e q, by rw [TopologicalSpace.Opens.coe_inf, e₃]; rfl, hV⟩
  have fin {X : Scheme.{0}} {g : X ⟶ Spec (.of k)} (hg : IsSeparatedOfFiniteType g) (U j) : (relTower g U ℓ j).IsFinite := (A k ℓ g U hg j).choose_spec.1
  choose u u₁ u₂ u₃ using fun n => H k ℓ f q s V i n hf hq
  have lA := Cont.lift f V S L ℓ (fin hf V) i
  have lB := Cont.lift (q ≫ f) (q ⁻¹ᵁ V) S L ℓ (fin hg _) (i + 1)
  have hv := (R k ℓ).pull e w (q ⁻¹ᵁ V) V (i + 1) hV.ge
  have ha := (R k ℓ).pull (𝟙 G) (Category.id_comp (q ≫ f)) (q ⁻¹ᵁ V ⊓ G.basicOpen (s - 1)) (q ⁻¹ᵁ V) (i + 1) inf_le_left
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := limit ((R k ℓ).forget f V i).left hv (fin hf V i) (fin hg _ _) lA.2.1 lB.1 lA.2.2 lB.2.2
    (torsion C ℓ _ _) (torsion C ℓ _ _) (chi ℓ k 1) u u₁ u₂ fun n => u₃ n e w e₁ e₂
  refine subquotient (A := negTateTwist (relative f V ℓ i) 1) φ _ (fun g x => ?_) (TowerLimits.map ha) φ₁ fun x =>
    (TowerLimits.exact ha hv (fin hg _ _) (GmLimit.exact (R k ℓ) _ e w t _) _).1 (φ₃ x)
  have c : cyclotomic k ℓ g ≠ 0 := PadicInt.coe_ne_zero.2 (Units.ne_zero _)
  have c' : (chi ℓ k 1 g : ℚ_[ℓ]) = cyclotomic k ℓ g := congrArg _ (pow_one _)
  have key (y) : φ ((cyclotomic k ℓ g)⁻¹ ^ (1 : ℤ) • (relTower f V ℓ i).space.act g y) = (relTower (q ≫ f) (q ⁻¹ᵁ V) ℓ (i + 1)).space.act g (φ y) := by
    rw [map_smul, φ₂, c', zpow_one, smul_smul, inv_mul_cancel₀ c, one_smul]
  exact key x

end MainClauses.ArithmeticGeometry.Mixed
