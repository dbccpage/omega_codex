import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits Set RamanujanBound

variable {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {δ : C → ℝ} {δ' : C' → ℝ} {E O S T X : C} {ξ u z : End E} {n : ℕ}
  {b s m ρ κ w : ℝ}

structure IsBasis (ξ u z : End E) : Prop where
  left : IsIso u
  right : IsIso z
  comm : u ≫ z = z ≫ u
  span {T Y : C} (t : T ⟶ E) (p : E ⟶ Y) : t ≫ u ≫ p = 0 ∧ t ≫ z ≫ p = 0 ↔ t ≫ p = 0 ∧ t ≫ ξ ≫ p = 0

theorem IsBasis.symm (h : IsBasis ξ u z) : IsBasis ξ z u := ⟨h.2, h.1, h.3.symm, fun t p => and_comm.trans (h.4 t p)⟩

theorem isBasis_add {K : Type*} [Semiring K] [Linear K C] (ξ : E ⟶ E) (a : K) (h : IsIso (ξ + a • 𝟙 E)) :
    IsBasis (E := E) ξ (𝟙 E) (ξ + a • 𝟙 E : E ⟶ E) := ⟨IsIso.id E, h, by simp, fun t p => by simp +contextual⟩

structure IsSpan (ι : X ⟶ E) (u z : End E) (p q : X ⟶ S) (j : S ⟶ E) : Prop where
  mono : Mono j
  left : p ≫ j = ι ≫ u
  right : q ≫ j = ι ≫ z
  epi {T : C} (t : S ⟶ T) : p ≫ t = 0 → q ≫ t = 0 → t = 0

theorem IsSpan.symm {ι : X ⟶ E} {p q : X ⟶ S} {j} (h : IsSpan ι u z p q j) : IsSpan ι z u q p j := ⟨h.1, h.3, h.2, fun t a b => h.4 t b a⟩

theorem exists_span (ι : X ⟶ E) (u z : End E) : ∃ (S : C) (p q : X ⟶ S) (j : S ⟶ E), IsSpan ι u z p q j :=
  ⟨_, biprod.inl ≫ factorThruImage _, biprod.inr ≫ factorThruImage _, image.ι (biprod.desc (ι ≫ u) (ι ≫ z)), inferInstance, by simp, by simp,
    fun t a b => zero_of_epi_comp (factorThruImage _) (by ext <;> simp_all)⟩

theorem IsSpan.layer {f : E ⟶ T} {l : ℕ} {p q : _ ⟶ S} {j} (h : IsSpan (kernel.ι (orbit ξ f l)) u z p q j) (k : IsBasis ξ u z) :
    (∃ i : cokernel q ⟶ copies T l, Mono i) ∧ ∃ g : kernel (orbit ξ f (l + 1)) ⟶ kernel (orbit ξ f l),
      g ≫ kernel.ι _ = kernel.ι _ ≫ z ∧ Nonempty (cokernel g ≅ cokernel q) := by
  have := h.1; have := k.2
  have mem {A} (t : A ⟶ E) := (k.span t (orbit ξ f l)).trans comp_orbit_succ.symm
  have comm : u ≫ inv z = inv z ≫ u := by rw [IsIso.eq_inv_comp, ← reassoc_of% k.comm]; simp
  have w : q ≫ j ≫ inv z ≫ orbit ξ f l = 0 := by simp [reassoc_of% h.right]
  have i : Mono (cokernel.desc _ _ w) := (exact_of_lift (S := .mk _ _ w) fun t e =>
    ⟨kernel.lift _ (t ≫ j ≫ inv z) (by simpa using e), by simp [← cancel_mono j, h.right]⟩).mono_cokernelDesc
  have zero {A} (t : A ⟶ kernel (orbit ξ f l)) : t ≫ p ≫ cokernel.π q = 0 ↔ t ≫ kernel.ι _ ≫ inv z ≫ u ≫ orbit ξ f l = 0 := by
    rw [← cancel_mono (cokernel.desc _ _ w)]; simp only [Category.assoc, cokernel.π_desc, reassoc_of% h.left, reassoc_of% comm, zero_comp]
  have e := (mem _).2 (kernel.condition _)
  suffices (ShortComplex.mk (kernel.lift _ (kernel.ι (orbit ξ f (l + 1)) ≫ z) (by simpa using e.2)) (p ≫ cokernel.π q)
      ((zero _).2 (by simpa using e.1))).ShortExact from
    ⟨⟨_, i⟩, _, kernel.lift_ι .., ⟨(cokernelIsCokernel _).coconePointUniqueUpToIso this.gIsCokernel⟩⟩
  refine .mk' (exact_of_lift fun t e => ?_) (by dsimp; infer_instance) (Preadditive.epi_of_cancel_zero _ fun t e => ?_)
  · exact ⟨kernel.lift _ (t ≫ kernel.ι _ ≫ inv z) ((mem _).1 ⟨by simpa using (zero t).1 e, by simp⟩), by dsimp; ext; simp⟩
  · exact zero_of_epi_comp (cokernel.π q) (h.epi _ (by simpa using e) (by simp))

end FormsAsCovers.Shear.Good
