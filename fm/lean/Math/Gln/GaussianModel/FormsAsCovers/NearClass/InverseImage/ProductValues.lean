import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ModuleFamilyLimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.SetTheory.Cardinal.Finsupp

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory Limits RamanujanBound RamanujanBound.Enlarge Filter Topology Tests.Limit
open scoped ENNReal NNReal ModuleCat.Algebra

variable {R : Type} [Ring R]

variable (R) in
abbrev Cover : ModuleCat.{0} R := .of R (ℕ ⊕ R →₀ R)

open Cardinal in
theorem exists_onto (N : ModuleCat.{0} R) (f : N → Cover R × Cover R) (i : Function.Injective f) : ∃ p : Cover R ⟶ N, Function.Surjective p := by
  have e : #(Cover R) ≤ #(ℕ ⊕ R) := by
    obtain _ | _ := subsingleton_or_nontrivial R
    · exact (le_one_iff_subsingleton.2 (Module.subsingleton R _)).trans (one_le_aleph0.trans (aleph0_le_mk _))
    · exact (mk_finsupp_of_infinite ..).trans_le (max_le le_rfl (mk_le_of_injective Sum.inr_injective))
  obtain ⟨j⟩ : #N ≤ #(ℕ ⊕ R) := (mk_le_of_injective i).trans ((mul_def ..).ge.trans ((mul_le_mul' e e).trans (mul_eq_self (aleph0_le_mk _)).le))
  exact ⟨ModuleCat.ofHom _, Finsupp.linearCombination_surjective R (Function.invFun_surjective j.injective)⟩

theorem exists_dense [BigLength R] (N : ModuleCat.{0} R) (fin : elen N ≠ ∞) : ∃ p : Cover R ⟶ N, elen (cokernel p) = 0 := by
  obtain ⟨u, -, t, m⟩ := exists_seq_tendsto_sSup (Set.range_nonempty fun s : Finset N => moduleLength R (Submodule.span R (s : Set N))) (OrderTop.bddAbove _)
  choose s m using m
  obtain ⟨v, l⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_iUnion fun n => (s n).countable_toSet)
  let p : Cover R ⟶ N := ModuleCat.ofHom (Finsupp.linearCombination R (Sum.elim v 0))
  have : elen N ≤ erank p := (moduleLength_congr (Submodule.topEquiv (R := R) (M := N))).ge.trans <| moduleLength_le_of_fg <| by
    rintro _ - ⟨a, rfl⟩
    refine (le_sSup (Set.mem_range_self a)).trans (le_of_tendsto' t fun n => (m n).ge.trans (moduleLength_mono (Submodule.span_le.2 fun x h => ?_)))
    obtain ⟨k, rfl⟩ := l (Set.mem_iUnion.2 ⟨n, h⟩)
    exact ⟨.single (.inl k) 1, by simp [p]⟩
  exact ⟨p, le_zero_iff.1 (ENNReal.le_of_add_le_add_left fin ((add_le_add this le_rfl).trans ((imageLength_add_cokernel p).trans (add_zero _).symm).le))⟩

theorem exists_values {I : Type} (R : I → Type) [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] (U : Ultrafilter I) (c : I → ℝ≥0) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (Φ : Fam R ⥤ ModuleCat.{0} S) (_ : Φ.Additive), Φ.PreservesHomology ∧
      ∀ X, ∀ x ≠ ∞, Tendsto (fun i => c i * elen (X i)) U (𝓝 x) → elen (Φ.obj X) = x := by
  let := famLength R U c
  let P : Fam R := fun i => Cover (R i)
  have cov {X : Fam R} (h : ∀ᶠ i in U, ∃ p : Cover (R i) ⟶ X i, c i * elen (cokernel p) = 0) : Covers (fun _ : Unit => P) X := by
    obtain ⟨p, h⟩ := Filter.skolem.1 h
    exact ⟨(), p, tendsto_nhds_unique (tendsto_lim ..) (tendsto_const_nhds.congr' (h.mono fun i e =>
      e.symm.trans (congrArg _ (objectLength_congr (PreservesCokernel.iso (ev R i) (X := P) (Y := X) p).symm))))⟩
  obtain ⟨S, _, a, _, Φ, _, -, len, ex⟩ := exists_homs ℚ (P := fun _ : Unit => P) fun _ _ Z m _ => cov <| .of_forall fun i => by
    obtain ⟨p, s⟩ := exists_onto (Z i) (fun z => ((biprod.fst : P ⊞ P ⟶ _) i (m i z), (biprod.snd : P ⊞ P ⟶ _) i (m i z))) fun x y e => by
      have t z : (biprod.inl : _ ⟶ P ⊞ P) i ((biprod.fst : P ⊞ P ⟶ _) i z) + (biprod.inr : _ ⟶ P ⊞ P) i ((biprod.snd : P ⊞ P ⟶ _) i z) = z :=
        congrArg (fun f : P ⊞ P ⟶ P ⊞ P => f i z) biprod.total
      refine (ModuleCat.mono_iff_injective ((ev R i).map m)).1 inferInstance ((t _).symm.trans (.trans ?_ (t _)))
      exact congrArg₂ (· + ·) (congrArg _ (Prod.mk.inj e).1) (congrArg _ (Prod.mk.inj e).2)
    have := (ModuleCat.epi_iff_surjective p).2 s
    exact ⟨p, by rw [elength_zero (isZero_cokernel_of_epi p), mul_zero]⟩
  refine ⟨S, _, a, ‹_›, Φ, ‹_›, Φ.preservesHomology_of_map_exact fun T h => ex T fun _ x z => ?_, fun X x fin t =>
    (len X (cov ((t.eventually_ne fin).mono fun i n => ?_))).trans (tendsto_nhds_unique (tendsto_lim ..) t)⟩
  · exact ⟨fun i => (h.map (ev R i)).liftFromProjective (P := Cover (R i)) (x i) (congrFun z i), funext fun i => (h.map (ev R i)).liftFromProjective_comp ..⟩
  by_cases z : c i = 0
  · exact ⟨0, by simp [z]⟩
  exact (exists_dense (X i) fun e => n (by simp [e, z])).imp fun _ e => by rw [e, mul_zero]

end FormsAsCovers.Near.Inverse
