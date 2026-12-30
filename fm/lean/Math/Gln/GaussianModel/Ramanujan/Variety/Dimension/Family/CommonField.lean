import Gln.GaussianModel.Ramanujan.Variety.Grading

noncomputable section
namespace RamanujanBound.Variety
open Function TensorProduct

private theorem exists_field {R A B : Type} [Field R] [Field A] [Field B] (α : R →+* A) (β : R →+* B) :
    ∃ (E : Type) (_ : Field E) (u : A →+* E) (v : B →+* E), ∀ r, u (α r) = v (β r) := by
  algebraize [α, β]
  obtain ⟨m, _⟩ := Ideal.exists_maximal (A ⊗[R] B)
  exact ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp (algebraMap _ _), (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom,
    fun r => congrArg (Ideal.Quotient.mk m) (Algebra.TensorProduct.includeRight.commutes r).symm⟩

theorem exists_amalgam {R A B : Type} [CommRing R] [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (α : R →+* A) (β : R →+* B)
    (h : ∀ r, α r = 0 ↔ β r = 0) : ∃ (E : Type) (_ : Field E) (u : A →+* E) (v : B →+* E), Injective u ∧ Injective v ∧ ∀ r, u (α r) = v (β r) := by
  have := RingHom.ker_isPrime α
  obtain ⟨E, _, u, v, e⟩ := exists_field
    (Ideal.ResidueField.lift (RingHom.ker α) ((algebraMap _ (FractionRing A)).comp α) (fun _ => by simp) fun _ => by simp [IsUnit.mem_submonoid_iff])
    (Ideal.ResidueField.lift (RingHom.ker α) ((algebraMap _ (FractionRing B)).comp β) (fun _ => by simp [h]) fun _ => by simp [IsUnit.mem_submonoid_iff, h])
  exact ⟨E, _, u.comp (algebraMap _ _), v.comp (algebraMap _ _), u.injective.comp (IsFractionRing.injective ..),
    v.injective.comp (IsFractionRing.injective ..), fun r => by simpa using e (algebraMap _ _ r)⟩

variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''}

private theorem exists_twist (f : Map Y X) (y : Y.Point) : ∃ t : X.A →+* AddMonoidAlgebra (Y.A ⧸ y.ideal) X.G,
    (∀ d, ∀ s ∈ X.deg d, t s = .single d (Ideal.Quotient.mk _ (f.ring s))) ∧ ∀ s, t s = 0 ↔ s ∈ (f.pt y).ideal := by
  let t : X.A →+* AddMonoidAlgebra (Y.A ⧸ y.ideal) X.G := RingHom.comp (DirectSum.toSemiring (A := fun d => X.deg d)
    (fun d => .mk' (fun s => .single d (Ideal.Quotient.mk _ (f.ring s))) (by simp)) (by simp [AddMonoidAlgebra.one_def]) (by simp))
    (DirectSum.decomposeRingEquiv X.deg).toRingHom
  have h (d s) (hs : s ∈ X.deg d) : t s = .single d (Ideal.Quotient.mk _ (f.ring s)) := by
    have e : (DirectSum.decomposeRingEquiv X.deg).toRingHom s = _ := DirectSum.decompose_of_mem X.deg hs
    simp only [t, RingHom.comp_apply, e, DirectSum.toSemiring_of]
    rfl
  clear_value t
  have e (s d) : (t s).coeff d = Ideal.Quotient.mk _ (f.ring (X.O.proj d s)) := by
    induction s using X.O.induction with
    | mem g s hs => by_cases e : g = d <;> simp [h g s hs, X.O.proj_eq_ite hs, e]
    | add _ _ a b => simp [a, b]
  have e (s d) : (t s).coeff d = 0 ↔ X.O.proj d s ∈ (f.pt y).ideal := by rw [e, Ideal.Quotient.eq_zero_iff_mem, f.mem_pt (X.O.proj_mem d s)]
  refine ⟨t, h, fun s => ⟨fun h => X.O.mem_of_proj_mem fun d => (e s d).1 (by simp [h]), fun h => ?_⟩⟩
  ext d
  exact (e s d).2 (X.O.proj_mem_of_mem h d)

theorem Map.exists_common [AddGroup.FG X.G] (f : Map Y X) (g : Map W X) {y : Y.Point} {w : W.Point} (h : f.pt y = g.pt w) :
    ∃ (E : Type) (_ : Field E) (u : Y.A →+* E) (v : W.A →+* E) (χ : X.G → E), (∀ s, u s = 0 ↔ s ∈ y.ideal) ∧ (∀ s, v s = 0 ↔ s ∈ w.ideal) ∧
      χ 0 = 1 ∧ (∀ d, χ d ≠ 0) ∧ ∀ d, ∀ s ∈ X.deg d, u (f.ring s) = χ d * v (g.ring s) := by
  obtain ⟨α, hα, kα⟩ := exists_twist f y
  obtain ⟨β, hβ, kβ⟩ := exists_twist g w
  have : AddMonoid.FG X.G := AddGroup.fg_iff_addMonoid_fg.1 ‹_›
  obtain ⟨E, _, u, v, hu, hv, e⟩ := exists_amalgam α β fun s => by rw [kα, kβ, h]
  have n (d) : u (.single d 1) ≠ 0 := by simp [map_eq_zero_iff _ hu]
  refine ⟨E, _, u.comp (AddMonoidAlgebra.singleZeroRingHom.comp (Ideal.Quotient.mk _)), v.comp (AddMonoidAlgebra.singleZeroRingHom.comp (Ideal.Quotient.mk _)),
    fun d => v (.single d 1) / u (.single d 1), by simp [map_eq_zero_iff _ hu, Ideal.Quotient.eq_zero_iff_mem],
    by simp [map_eq_zero_iff _ hv, Ideal.Quotient.eq_zero_iff_mem], by simp [← AddMonoidAlgebra.one_def], by simp [n, map_eq_zero_iff _ hv], fun d s hs => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (n d), RingHom.comp_apply u, RingHom.comp_apply v, ← map_mul, ← map_mul]
  simpa [hα d s hs, hβ d s hs] using e s

end RamanujanBound.Variety
