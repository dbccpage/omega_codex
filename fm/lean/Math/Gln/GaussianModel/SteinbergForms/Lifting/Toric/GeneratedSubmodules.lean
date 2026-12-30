import Gln.GaussianModel.SteinbergForms.Lifting.Basic.AbelianCategory
import Gln.GaussianModel.Ramanujan.LengthCategory.CompleteLattice

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Filter

theorem exists_complete (C : LenCat ℚ) : ∃ D : LenCat ℚ, CauchyComplete D ∧ Nonempty (LenFunctor ℚ C D 1) :=
  ⟨.ultra (hyperfilter ℕ) fun _ => C, inferInstanceAs (CauchyComplete (Ultra (hyperfilter ℕ) fun _ => C)), ⟨.const _ ℚ C⟩⟩

variable {C : LenCat ℚ} [CauchyComplete C]

open GaussianFoundations in
theorem exists_cokernel {ι : Type} {X : C} {Z : ι → C} (f : ∀ i, Z i ⟶ X) :
    ∃ (Q : C) (π : X ⟶ Q), Epi π ∧ ∀ {T} (g : X ⟶ T), (∃ u, π ≫ u = g) ↔ ∀ i, f i ≫ g = 0 := by
  classical
  let F (s : Finset ι) := s.sup fun i => imageSubobject (f i)
  have m : Monotone F := fun _ _ => sup_mono
  have t := (tendsto_atTop_ciSup (rk_strictMono.monotone.comp m) ⟨rk (⊤ : Subobject X), Set.forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  obtain ⟨U, t⟩ := cauchySeq_tendsto_of_complete (u := F) <| Metric.cauchySeq_iff'.2 fun ε p =>
    (Metric.cauchySeq_iff'.1 t ε p).imp fun s h r l => by rw [dist_comm, dist_of_le (m l)]; exact (le_abs_self _).trans_lt (h r l)
  refine ⟨_, cokernel.π U.arrow, inferInstance, fun g => ⟨fun ⟨u, e⟩ i => ?_, fun h => ⟨_, cokernel.π_desc _ _ ?_⟩⟩⟩
  · have l : imageSubobject (f i) ≤ U := ge_of_tendsto t ((eventually_ge_atTop {i}).mono fun s l => by simpa [F] using m l)
    rw [← imageSubobject_arrow_comp_assoc, ← Subobject.ofLE_arrow_assoc l, ← e, cokernel.condition_assoc]; simp
  · have l : U ≤ kernelSubobject g := le_of_tendsto' t fun s => Finset.sup_le fun i _ =>
      imageSubobject_le _ _ (factorThruKernelSubobject_comp_arrow _ _ (h i))
    rw [← Subobject.ofLE_arrow_assoc l, kernelSubobject_arrow_comp, comp_zero]

theorem exists_generated {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} (N : A.Mod C) (p : J → Prop) : ∃ (M : A.Mod C) (ι : M ⟶ N), Mono ι ∧
    (∀ a, p a → IsIso (ι.app a)) ∧ ∀ b {T} (g : M.obj b ⟶ T), (∀ a, p a → ∀ s ∈ A.hom a b, M.act a b s ≫ g = 0) → g = 0 := by
  choose Q π _ h using fun b => exists_cokernel fun x : {x : J × B // p x.1 ∧ x.2 ∈ A.hom x.1 b} => N.act x.1.1 b x.1.2
  have z {a b s} (o : p a) (m : s ∈ A.hom a b) : N.act a b s ≫ π b = 0 := (h b _).1 ⟨_, Category.comp_id _⟩ ⟨(a, s), o, m⟩
  obtain ⟨act, a, b, c, w⟩ := N.exists_sub (fun a => kernel.ι (π a)) fun a b s m => by
    obtain ⟨u, e⟩ := (h a (N.act a b s ≫ π b)).2 fun x => by rw [← Category.assoc, ← N.act_mul m x.2.2, z x.2.1 (A.mul_mem m x.2.2)]
    exact ⟨_, kernel.lift_ι _ _ (by simp [← e])⟩
  refine ⟨⟨_, act, a, b, c⟩, ⟨fun a => kernel.ι (π a), w⟩, Mod.mono_of_app _ fun _ => equalizer.ι_mono,
    fun a o => kernel.ι_of_zero (by simpa using z o (A.one_mem a)), fun b T (g : kernel (π b) ⟶ T) k => ?_⟩
  dsimp only at w k
  obtain ⟨u, e⟩ := (h b (pushout.inl (kernel.ι (π b)) g)).2 fun x => by
    have := kernel.ι_of_zero (f := π x.1.1) (by simpa using z x.2.1 (A.one_mem _))
    refine zero_of_epi_comp (kernel.ι (π x.1.1)) ?_
    rw [← reassoc_of% w x.2.2, pushout.condition, reassoc_of% k _ x.2.1 _ x.2.2, zero_comp]
  exact zero_of_comp_mono (pushout.inr (kernel.ι (π b)) g) (by simp [← pushout.condition, ← e])

end SteinbergForms.Lifting.Toric
