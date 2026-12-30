import Gln.GaussianModel.SteinbergForms.ConstantLabels.Limit
import Gln.GaussianModel.SteinbergForms.ConstantLabels.GaussianModel.Main
import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Limit.Swaps
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section

namespace SteinbergForms.Labels

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter MeasureTheory TopologicalSpace
open scoped ProbabilityTheory

variable {L K : Lin} [World L] [Tensor K] {Γ H : Type} [Group Γ] [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H}

variable (L K) in
def AmongConstants : Prop := ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (ψ : Emb K L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
  ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), Neutral (ψ X)

theorem AmongConstants.upow (h : AmongConstants L K) : AmongConstants L (FieldUltrapower (hyperfilter ℕ) K) := by
  obtain ⟨L₁, _, φ, ψ, keeps, swaps, neutral⟩ := h
  obtain ⟨L₂, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L₁) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨j, k, -⟩ := Λ.exists_ext
  have {ι : Type} [Finite ι] (X : (FieldUltrapower (hyperfilter ℕ) K).Sub ι) : ∃ Y Z, ulim _ Y = X ∧ Λ.To (fun n => ψ (Y n)) Z :=
    let ⟨Y, _, e⟩ := exists_ultralimit_eq X; ⟨Y, _, e, Λ.to_lim (.of_ht_le (C := 0) (.of_forall fun n => ⟨(neutral _).1, by simp [(neutral (Y n)).2]⟩))⟩
  choose Y Z eq t using @this
  have e {ι : Type} [Finite ι] {X : (FieldUltrapower (hyperfilter ℕ) K).Sub ι} (A) {B} (h : ulim _ A = X) (k : Λ.To (fun n => ψ (A n)) B) : Z X = B :=
    (t X).unique (k.congr_dist (by simpa using ultralimit_eq_iff.1 ((eq X).trans h.symm)))
  exact ⟨L₂, _, j.comp φ, ⟨.mk' Z (fun A B => e (fun n => Y A n ⊓ Y B n) (by simp [eq]) (by simpa using (t A).inf (t B)))
    (fun f A => e (fun n => (Y A n).map f) (by simp [eq]) (by simpa using (t A).map f))
    fun f A => e (fun n => (Y A n).comap f) (by simp [eq]) (by simpa using (t A).comap f),
    fun X => (rk_ultralimit_eq (X := Y X) (c := rk (Z X)) (by simpa using (t X).tendsto_rk)).symm.trans (congrArg rk (eq X))⟩, k.comp keeps, Λ.hasSwaps_neutral fun _ => swaps,
    fun _ _ X => (t X).neutral fun _ => neutral _⟩

theorem AmongConstants.exists_copy [HasCopies L] (h : AmongConstants L K) {ι : Type} [Finite ι] {s : Set (K.Sub ι)} (sep : IsSeparable s) :
    ∃ (C : Class K) (φ : PartialRankEmbedding C L), ∀ X ∈ s, C X ∧ Neutral (φ X) := by
  obtain ⟨L', _, φ, ψ, keeps, swaps, neutral⟩ := h
  have := φ.neBot_copies keeps swaps; have := sep.separableSpace
  obtain ⟨c, h⟩ := (φ.eventually_forall_dom (Y := fun X : s => ψ X.1) (ψ.isometry.continuous.comp continuous_subtype_val)).exists
  exact ⟨c.dom.preimage ψ.toHom, c.emb.comp (ψ.toPartialRankEmbedding _) fun _ _ _ => id, fun X m => ⟨h ⟨X, m⟩, c.neutral (h ⟨X, m⟩) (neutral X)⟩⟩

theorem isSeparable_label {R : Type} [Laurent.OpField R] [MeasurableSpace.CountablyGenerated H] (e : Laurent.Label R H) : IsSeparable (.range e) := by
  obtain ⟨𝒜, count, dense⟩ := exists_countable_measureDense (μ := e.law)
  have {Z} (m : MeasurableSet Z) : e Z ∈ closure (e '' 𝒜) := Metric.mem_closure_iff.2 fun ε pos =>
    let ⟨A, a, l⟩ := dense.approx Z m (measure_ne_top _ _) ε pos
    ⟨_, ⟨A, a, rfl⟩, by rw [dist_eq_norm, e.rank_sub m (dense.measurable A a)]; exact ENNReal.toReal_lt_of_lt_ofReal l⟩
  refine ⟨_, count.image e, Set.range_subset_iff.2 fun Z => ?_⟩
  by_cases m : MeasurableSet Z; exacts [this m, by simpa [e.junk m] using this .empty]

variable (L Γ) in
theorem exists_neutral [HasCopies L] [Motives.HasReadings L] [Countable Γ] [RamanujanBound.IsAdelic Γ H] [SMulInvariantMeasure Γ H volume] (m : MeasurableSet Z₀)
    (pos : volume Z₀ ≠ 0) (fin : volume Z₀ ≠ ⊤) :
    ∃ (𝓛 : MapLabel Γ Z₀ L) (S : Set Site), S.Countable ∧ ∀ i, Neutral (𝓛.op i).graph ∧ On S (𝓛.op i).graph := by
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite pos fin
  have := (Integers.rich (le_refl (constants L))).isRich_lin
  obtain ⟨𝓚, e, eq⟩ := exists_ringLabel Γ (FieldUltrapower (hyperfilter ℕ) (constants L).lin) m
  let 𝓛 : MapLabel Γ Z₀ _ := 𝓚.map (RamanujanBound.Labels.opEquiv _).toRingHom (RamanujanBound.Labels.rk_opEquiv _)
  have sep : IsSeparable (.range fun i => (𝓛.op i).graph) :=
    (((isSeparable_label e).union (Set.countable_range 𝓚.move).isSeparable).image Laurent.Op.continuous_graph).mono <| by
      rintro _ ⟨Z | γ, rfl⟩; exacts [⟨𝓚.cut Z, .inl ⟨Z, by rw [eq]⟩, rfl⟩, ⟨_, .inr ⟨γ, rfl⟩, rfl⟩]
  have among : AmongConstants L (constants L).lin := ⟨L, _, .id L, (constants L).incl.toEmb, fun _ _ _ _ _ _ _ _ _ => id, HasCopies.swaps, fun _ _ => (constants L).incl_mem⟩
  obtain ⟨C, φ, h⟩ := among.upow.upow.exists_copy sep
  obtain ⟨s, count, dense⟩ := (φ.continuousOn.mono fun X m => (h X m).1).isSeparable_image sep
  choose S c o using fun X : L.Sub (Unit ⊕ Unit) => exists_on X
  have mem (i) : C.HasMap (𝓛.op i) := (h _ ⟨i, rfl⟩).1
  refine ⟨𝓛.pmap φ mem, ⋃ X ∈ s, S X, count.biUnion fun X _ => c X, fun i => ?_⟩
  rw [RingLabel.graph_pmap]
  exact ⟨(h _ ⟨i, rfl⟩).2, closure_minimal (fun X m => On.mono (o X) (Set.subset_biUnion_of_mem m)) (On.closed _ _) (dense ⟨_, ⟨i, rfl⟩, rfl⟩)⟩

end SteinbergForms.Labels
