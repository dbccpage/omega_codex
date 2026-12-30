import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.SubmoduleQuotient
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Shear
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Sheaf
open scoped UpperHalfPlane
variable {S M N ι : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [AddCommGroup N] [Module S N] [Module ℂ N] [Fintype ι]
  {τ : Bool → ℍ} {F : Sheaf S M ι τ} {G : Sheaf S N ι τ} {A : Submodule S M} {g : M →ₗ[S] N} {u : ℝ}

theorem IsHom.values_le (h : F.IsHom G g) (u : ℝ) : F.values u ≤ (G.values u).comap g := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s, t, m, d, a, c, l, Φ, p, rfl⟩
  have n := ne_zero_of_dot (dot_ne l)
  exact Submodule.subset_span (s := {w | G.IsValue u w})
    ⟨s, t, m, d, a, c, l, fun y z => g (Φ y z), ⟨fun z => h _ n.1 (p.1 z), fun y => h _ n.2 (p.2 y)⟩, rfl⟩

theorem exists_first_level {v : ℝ} (a : F.values u = ⊥) (b : F.values v ≠ ⊥) : ∃ h, IsGreatest {u | F.values u = ⊥} h := by
  refine ⟨_, IsClosed.isGreatest_csSup ?_ ⟨u, a⟩ ⟨v, fun u a => le_of_not_ge fun l => b (eq_bot_mono (Submodule.span_mono ?_) a)⟩⟩
  · simp only [values, Submodule.span_eq_bot, Set.mem_ofPred, IsValue, forall_exists_index, and_imp]
    iterate 7 rw [Set.ofPred_forall]; refine isClosed_iInter fun _ => ?_
    exact isClosed_imp (isOpen_lt continuous_const (by fun_prop)) isClosed_const
  · exact fun w ⟨s, t, m, d, a, c, k, p⟩ => ⟨s, t, m, d, a, c, k.trans_le (by gcongr), p⟩

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

theorem preserves_values [Nontrivial ι] (F : Sheaf S M ι τ) (u : ℝ) : F.Preserves (F.values u) := fun f _ => F.values_le_comap u f

theorem values_part [Nontrivial ι] : (F.preserves_values u).part.values u = ⊤ := by
  refine eq_top_mono (Submodule.span_mono ?_) Submodule.span_span_coe_preimage
  rintro w ⟨s, t, m, d, a, c, l, Φ, p, e⟩
  have n := ne_zero_of_dot (dot_ne l)
  exact ⟨s, t, m, d, a, c, l, fun y z => ⟨Φ y z, Submodule.subset_span ⟨s, t, m, d, _, _, l, _,
    flip_mem ((F.flat _ n.2).plane_shift (flip_mem ((F.flat _ n.1).plane_shift p y)) z), by simp⟩⟩, p, Subtype.ext e⟩

variable [HasDim S] [FinMod S M]

theorem HasHeight.exists_values [DecidableEq ι] (h : F.HasHeight) (l : realDim A < size S M) : ∃ u, ¬ F.values u ≤ A := by
  obtain ⟨i, m, d, a, c, l⟩ := h _ l
  have n : (Pi.single i 1 : ι → ℤ) ≠ 0 := by simp
  obtain ⟨y, ap, -⟩ := exists_apart (τ true) (Fin m) Set.countable_empty
  obtain ⟨z, aq, -⟩ := exists_apart (τ false) (Fin d) Set.countable_empty
  refine ⟨m * d + 1, fun k => l.not_ge ((realDim_le_of_injOn (C := .pi .univ fun _ => A)
    (.pi fun j : Fin m × Fin d => .proj (φ := fun _ => M) (z j.2) ∘ₗ .proj (y j.1)) (fun Φ p j _ => k ?_) fun Φ p e => ?_).trans (by simp [realDim_pi]))⟩
  · exact Submodule.subset_span ⟨Pi.single i 1, Pi.single i 1, m, d, _, _, by simp, _,
      flip_mem ((F.flat _ n).plane_shift (flip_mem ((F.flat _ n).plane_shift p (y j.1))) (z j.2)), by simp⟩
  · exact (F.flat _ n).plane_eq_zero p ap (by simp) fun j => (F.flat _ n).eq_zero (p.2 _) aq (by simp) fun k => congrFun e (j, k)

theorem exists_isWindow [Nontrivial ι] [Strict S M] {v : ℝ} (a : F.values u = ⊥) (b : F.values v ≠ ⊥) :
    ∃ h ≥ u, ∀ v > h, (F.preserves_values v).part.IsWindow h v := by
  obtain ⟨h, e, k⟩ := exists_first_level a b
  refine ⟨h, k a, fun v l => ⟨inferInstance, inferInstance, ?_, ?_, values_part⟩⟩
  · rw [size, realDim_top]; exact (realDim_nonneg _).lt_of_ne' fun z => l.not_ge (k (realDim_eq_zero_iff₂.1 z))
  · simpa [e.out] using (F.preserves_values v).isHom_subtype.values_le h
