import Mathlib
import Gln.GaussianModel.Ramanujan.Lattice.PerfectAffine

noncomputable section
namespace RamanujanBound.Tube
open TensorProduct

structure Test (k : Type) [Field k] where
  of ::
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra k carrier]
  [finiteType : Algebra.FiniteType k carrier]

attribute [instance] Test.ring Test.algebra Test.finiteType
variable {k S T : Type} [Field k] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
instance : CoeSort (Test k) Type := ⟨Test.carrier⟩

variable (k S) in
def Locally (C : ∀ T : Test k, (S →ₐ[k] T) → Prop) : Prop :=
  ∀ s : S →ₐ[k] k, ∃ (T : Test k) (a : S →ₐ[k] T) (t : T →ₐ[k] k), a.toRingHom.Flat ∧ t.comp a = s ∧ C T a

variable {C D : ∀ T : Test k, (S →ₐ[k] T) → Prop}

theorem Locally.mono (h : Locally k S C) (l : ∀ T a, C T a → D T a) : Locally k S D := fun s =>
  let ⟨T, a, t, f, e, c⟩ := h s; ⟨T, a, t, f, e, l _ _ c⟩

theorem Locally.bind (h : Locally k S C) (l : ∀ T a, C T a → Locally k T fun P b => D P (b.comp a)) : Locally k S D := fun s => by
  obtain ⟨T, a, t, f, rfl, c⟩ := h s
  obtain ⟨P, b, t, g, rfl, d⟩ := l T a c t
  exact ⟨P, b.comp a, t, f.comp g, rfl, d⟩

theorem exists_smul_eq_zero [Algebra S T] [Module.Flat S T] (t : T →ₐ[k] k) {M : Type} [AddCommGroup M] [Module S M] {m : M}
    (h : m ⊗ₜ[S] (1 : T) = 0) : ∃ u : S, t (algebraMap S T u) ≠ 0 ∧ u • m = 0 := by
  obtain ⟨z, e⟩ := (Module.Flat.rTensor_exact T (LinearMap.toSpanSingleton S M m).exact_subtype_ker_map (1 ⊗ₜ 1)).1 (by simpa)
  by_contra! n
  have (z : (LinearMap.toSpanSingleton S M m).ker ⊗[S] T) : t (TensorProduct.lid S T ((Submodule.subtype _).rTensor T z)) = 0 := by
    induction z with
    | add _ _ h h' => simp only [map_add, h, h', add_zero]
    | tmul u r => simp [Algebra.smul_def, of_not_not (mt (n u) (not_not.2 u.2))]
  simpa [e] using this z

variable [Algebra.FiniteType k S] [Algebra.FiniteType k T]

theorem exists_pushout {a : S →ₐ[k] T} (f : a.toRingHom.Flat) (t : T →ₐ[k] k) {T' : Test k} (b : S →ₐ[k] T') :
    ∃ (P : Test k) (i : T →ₐ[k] P) (j : T' →ₐ[k] P), j.comp b = i.comp a ∧ (∀ r, j r = 0 → ∃ u, t (a u) ≠ 0 ∧ b u * r = 0) ∧
      ∀ r r', j r = i r' → ∃ u g, t (a u) ≠ 0 ∧ b u * r = b g := by
  algebraize [a.toRingHom, b.toRingHom]
  have : Algebra.FiniteType S T := .of_restrictScalars_finiteType k _ _
  have : Algebra.FiniteType k (T' ⊗[S] T) := .trans (S := T') inferInstance inferInstance
  refine ⟨.of (T' ⊗[S] T), Algebra.TensorProduct.includeRight.restrictScalars k, Algebra.TensorProduct.includeLeft,
    AlgHom.coe_ringHom_injective Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap, fun r e => exists_smul_eq_zero (S := S) t e, fun r r' e => ?_⟩
  let N := (Algebra.linearMap S T').range
  obtain ⟨u, n, z⟩ := exists_smul_eq_zero (S := S) t (m := N.mkQ r) <| (congrArg (N.mkQ.rTensor T) e).trans <| by
    change N.mkQ 1 ⊗ₜ r' = 0
    rw [show N.mkQ 1 = 0 from (Submodule.Quotient.mk_eq_zero N).2 ⟨1, by simp⟩, zero_tmul]
  obtain ⟨g, e⟩ := (Submodule.Quotient.mk_eq_zero N).1 z
  exact ⟨u, g, n, e.symm⟩

theorem Locally.of_away (h : ∀ s : S →ₐ[k] k, ∃ f, s f ≠ 0 ∧ ∀ (T : Test k) (a : S →ₐ[k] T), IsUnit (a f) → C T a) : Locally k S C := fun s => by
  obtain ⟨f, n, h⟩ := h s
  exact ⟨.of (Localization.Away f), IsScalarTower.toAlgHom .., IsLocalization.Away.liftAlgHom f n.isUnit,
    RingHom.flat_algebraMap_iff.2 inferInstance, by ext; simp, h _ _ (IsLocalization.Away.algebraMap_isUnit f)⟩

variable [IsAlgClosed k]

variable (k) in
theorem one_mem_of_points {I : Ideal S} (h : ∀ s : S →ₐ[k] k, ∃ f ∈ I, s f ≠ 0) : 1 ∈ I := by
  by_contra n
  obtain ⟨s, z, -⟩ := Affine.exists_algHom (k := k) (I := I) (r := 1) (by simpa [Ideal.mem_radical_iff])
  obtain ⟨f, m, n⟩ := h s
  exact n (z f m)

theorem Locally.of_cover {a : S →ₐ[k] T} (f : a.toRingHom.FaithfullyFlat) (h : C (.of T) a) : Locally k S C := fun s => by
  obtain ⟨P, e⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 f).2 ⟨_, RingHom.ker_isPrime s⟩
  obtain ⟨t, z, -⟩ := Affine.exists_algHom (k := k) (I := P.1) (r := 1) (by rw [P.2.radical]; exact P.1.one_notMem)
  refine ⟨.of T, a, t, f.flat, AlgHom.ext fun g => ?_, h⟩
  simpa [sub_eq_zero] using z _ ((congrArg PrimeSpectrum.asIdeal e).ge (x := g - algebraMap k S (s g)) (by simp))

theorem Locally.eq_zero {g : S} (h : Locally k S fun _ a => a g = 0) : g = 0 := by
  refine (one_mul g).symm.trans (one_mem_of_points k (I := (LinearMap.toSpanSingleton S S g).ker) fun s => ?_)
  obtain ⟨T, a, t, f, rfl, z⟩ := h s
  obtain ⟨P, i, j, e, l, -⟩ := exists_pushout f t (T' := .of S) (.id ..)
  exact (l g (congr($e g).trans (by simp [z]))).imp fun _ => And.symm

theorem Locally.eq {f g : S} (h : Locally k S fun _ a => a f = a g) : f = g := sub_eq_zero.1 (h.mono (by simp +contextual)).eq_zero

theorem descend (R : ∀ T : Test k, (S →ₐ[k] T) → T → Prop) (unique : ∀ T a r r', R T a r → R T a r' → r = r')
    (map : ∀ (T P : Test k) a r (b : T →ₐ[k] P), R T a r → R P (b.comp a) (b r)) (h : Locally k S fun T a => ∃ r, R T a r) :
    ∃ g, ∀ T a r, R T a r → r = a g := by
  classical
  let E := Σ T : Test k, Σ a, {r // R T a r}
  have some (l : Finset E) : ∃ g, ∀ z ∈ l, z.2.2.1 = z.2.1 g := by
    let I : Ideal S :=
      { carrier := {u | ∃ g, ∀ z ∈ l, z.2.1 u * z.2.2.1 = z.2.1 g}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨g, e⟩ ⟨g', e'⟩ => ⟨g + g', fun z h => by simp [add_mul, e z h, e' z h]⟩
        smul_mem' := fun c _ ⟨g, e⟩ => ⟨c * g, fun z h => by simp [mul_assoc, e z h]⟩ }
    refine (one_mem_of_points k (I := I) fun s => ?_).imp (by simp)
    obtain ⟨T, a, t, f, rfl, r, h⟩ := h s
    obtain ⟨P, i, j, e, -, c⟩ := exists_pushout f t a
    obtain ⟨u, g, n, v⟩ := c r r (unique _ _ _ _ (map _ _ _ _ j h) (e ▸ map _ _ _ _ i h))
    have (z : E) : ∃ w, t (a w) ≠ 0 ∧ z.2.1 w * (z.2.1 u * z.2.2.1 - z.2.1 g) = 0 := by
      obtain ⟨P, i, j, e, c, -⟩ := exists_pushout f t z.2.1
      refine c _ ?_
      have e' (g) : j (z.2.1 g) = i (a g) := congr($e g)
      simp [unique _ _ _ _ (map _ _ _ _ j z.2.2.2) (e ▸ map _ _ _ _ i h), e', ← v]
    choose w m e using this
    refine ⟨l.prod w * u, ⟨l.prod w * g, fun z i => ?_⟩, by simp [Finset.prod_eq_zero_iff, m, n]⟩
    obtain ⟨c, d⟩ := Finset.dvd_prod_of_mem w i
    simp only [d, map_mul]; linear_combination z.2.1 c * e z
  let I : Ideal S :=
    { carrier := {u | ∃ l : Finset E, ∀ g, (∀ z ∈ l, z.2.1 g = 0) → u * g = 0}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := fun ⟨l, e⟩ ⟨l', e'⟩ => ⟨l ∪ l', fun g h => by rw [Finset.forall_mem_union] at h; simp [add_mul, e g h.1, e' g h.2]⟩
      smul_mem' := fun c _ ⟨l, e⟩ => ⟨l, fun g h => by simp [mul_assoc, e g h]⟩ }
  obtain ⟨l, inj⟩ := one_mem_of_points k (I := I) fun s => by
    obtain ⟨T, a, t, f, rfl, r, h⟩ := h s
    obtain ⟨P, i, j, e, c, -⟩ := exists_pushout f t (T' := .of S) (.id ..)
    have := Algebra.FiniteType.isNoetherianRing k S
    have n : ⟨_, RingHom.ker_isPrime (t.comp a)⟩ ∉ Module.support S (RingHom.ker a) := Module.notMem_support_iff'.2 fun g =>
      (c g (congr($e g).trans (by simp [RingHom.mem_ker.1 g.2]))).imp fun _ h => ⟨h.1, Subtype.ext h.2⟩
    obtain ⟨u, m, n⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 n)
    exact ⟨u, ⟨{⟨T, a, r, h⟩}, fun g z => congr($(Module.mem_annihilator.1 m ⟨g, z ⟨T, a, r, h⟩ (Finset.mem_singleton_self _)⟩).1)⟩, n⟩
  obtain ⟨g, e⟩ := some l
  refine ⟨g, fun T a r h => ?_⟩
  obtain ⟨g', e'⟩ := some (insert ⟨T, a, r, h⟩ l)
  rw [Finset.forall_mem_insert] at e'
  obtain rfl : g = g' := by simpa [sub_eq_zero] using inj (g - g') fun z m => by simp [← e z m, ← e'.2 z m]
  exact e'.1

end RamanujanBound.Tube
