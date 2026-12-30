import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {I J ι : Type} [Finite ι] (𝒰 : Ultrafilter I) (𝒱 : Ultrafilter J) {K Ω Ω' : Lin} (L : Lin) [Tensor K] [Tensor L] [Tensor Ω] [Tensor Ω']

variable (I) in
theorem exists_boxes : ∃ 𝒲 : Ultrafilter (I → J), ∀ p : I → J → Prop, (∀ i, ∀ᶠ j in 𝒱, p i j) → ∀ᶠ v in (𝒲 : Filter (I → J)), ∀ i, p i (v i) := by
  let l : Filter (I → J) := ⟨{s | ∃ p : I → J → Prop, (∀ i, ∀ᶠ j in 𝒱, p i j) ∧ ∀ v : I → J, (∀ i, p i (v i)) → v ∈ s}, ⟨fun _ _ => True, by simp⟩,
    fun ⟨p, h, k⟩ l => ⟨p, h, fun v m => l (k v m)⟩,
    fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, fun i => (h i).and (h' i), fun v m => ⟨k v (m · |>.1), k' v (m · |>.2)⟩⟩⟩
  have : l.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, h, k⟩ => ⟨_, k _ fun i => (h i).exists.choose_spec⟩
  exact ⟨.of l, fun p h => Ultrafilter.of_le l ⟨p, h, fun _ => id⟩⟩

theorem eventually_mem (X : K.Sub ι) : ∀ᶠ s : Finset (Σ n, K.Sub (Fin n)) in atTop, ∀ F : SubField K, (∀ p ∈ s, F p.2) → F X := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  filter_upwards [eventually_ge_atTop {⟨n, X.reindex e⟩}] with s l F h
  simpa using F.reindex (e := e.symm) (h _ (l (Finset.mem_singleton_self _)))

variable {L} in
theorem exists_limit {F : I → SubField Ω} (σ : ∀ i, PartialFieldEmb (F i) L) (t : SitedFieldEmbedding K Ω) (h : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∀ᶠ i in 𝒰, F i (t X)) :
    ∃ ρ : SitedFieldEmbedding K (FieldUltrapower 𝒰 L), ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∃ Y, HasLim Y ∧ ρ X = ulim 𝒰 Y ∧ ∀ᶠ i in 𝒰, Y i = σ i (t X) := by
  have k {ι : Type} [Finite ι] (X : K.Sub ι) : ∃ Y, HasLim Y ∧ (∀ i, F i (Y i)) ∧ ulim 𝒰 Y = udiag 𝒰 Ω (t X) ∧ ∀ᶠ i in 𝒰, Y i = t X := by
    classical
    have e : ∀ᶠ i in 𝒰, (if F i (t X) then t X else ⊤) = t X := (h X).mono fun i m => by simp [m]
    exact ⟨fun i => if F i (t X) then t X else ⊤, inferInstance, fun i => by dsimp only; split <;> simp [*], (ultralimit_congr₄ e).trans (ulim_const_eq_ultrapowerDiagonal _), e⟩
  refine ⟨(PartialFieldEmb.uprod 𝒰 σ).after ((udiag 𝒰 Ω).comp t) fun _ _ X => (k X).imp fun _ m => ⟨m.1, m.2.1, m.2.2.1⟩, fun X => ?_⟩
  obtain ⟨Y, _, m, e, l⟩ := k X
  exact ⟨_, .partialFieldEmb_apply σ m, (congrArg _ e.symm).trans (PartialFieldEmb.uprod_ultralimit σ m), l.mono fun i e => by rw [e]⟩

variable [Complete K] [Complete L]

variable {L} in
theorem exists_sup [Complete Ω'] (a : SitedFieldEmbedding K Ω) (b : SitedFieldEmbedding L Ω) (a' : SitedFieldEmbedding K Ω') (b' : SitedFieldEmbedding L Ω')
    (h : ∀ {ι : Type} [Finite ι] (X : L.Sub ι) Y, rk (b' X ⊓ a' Y) = rk (b X ⊓ a Y)) : ∃ τ : PartialFieldEmb (a.range ⊔ b.range) Ω',
    (∀ {ι : Type} [Finite ι] (X : K.Sub ι), τ (a X) = a' X) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (b X) = b' X := by
  obtain ⟨τ, p, q⟩ := (a.transfer a').exists_sup (b.transfer b') (by rintro _ _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simpa using h X Y)
  exact ⟨τ, fun X => by simp [p (a.range_self X)], fun X => by simp [q (b.range_self X)]⟩

def flat : SitedFieldEmbedding (FieldUltrapower 𝒰 (FieldUltrapower 𝒱 L)) (FieldUltrapower (uiter 𝒰 fun _ => 𝒱) L) := FieldUltraproduct.flatten 𝒰 (fun _ => 𝒱) fun _ _ => L

variable {𝒰 𝒱 L} in
theorem exists_double (Y : (FieldUltrapower 𝒰 (FieldUltrapower 𝒱 L)).Sub ι) : ∃ X : I × J → L.Sub ι, HasLim X ∧ (ulim 𝒰 fun i => ulim 𝒱 fun j => X (i, j)) = Y := by
  obtain ⟨X, h, e⟩ := exists_ultralimit_eq (flat 𝒰 𝒱 L Y)
  exact ⟨X, h, (flat 𝒰 𝒱 L).eq_iff.1 ((FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun i j => X (i, j)).trans e)⟩

@[simp] theorem flat_udiag (X : L.Sub ι) : flat 𝒰 𝒱 L (udiag _ _ (udiag _ _ X)) = udiag _ _ X := by
  simpa [flat] using FieldUltraproduct.flatten_ultralimit (𝒰 := 𝒰) (𝒱 := fun _ => 𝒱) fun _ _ => X

@[simp] theorem flat_ultrapower_ultrapower (f : SitedFieldEmbedding K L) (Y : (FieldUltrapower 𝒰 (FieldUltrapower 𝒱 K)).Sub ι) : flat 𝒰 𝒱 L ((f.upow 𝒱).upow 𝒰 Y) = f.upow _ (flat 𝒰 𝒱 K Y) := by
  obtain ⟨X, _, rfl⟩ := exists_double Y
  have := HasLim.inner (M := fun _ _ => K) X; have := HasLim.outer (M := fun _ _ => K) (fun _ => 𝒱) X
  simp [flat]

theorem exists_exchange : ∃ (𝒲 : Ultrafilter (I → J)) (s : SitedFieldEmbedding (FieldUltrapower 𝒰 (FieldUltrapower 𝒱 L)) (FieldUltrapower 𝒲 (FieldUltrapower 𝒰 L))), ∀ {ι : Type} [Finite ι],
    (∀ X : (FieldUltrapower 𝒰 L).Sub ι, s ((udiag 𝒱 L).upow 𝒰 X) = udiag _ _ X) ∧
    ∀ (F : SubField L) (X : Lin.Sub _ ι), (F.upow 𝒱).upow 𝒰 X → (F.upow 𝒰).upow 𝒲 (s X) := by
  obtain ⟨𝒲, box⟩ := exists_boxes I 𝒱
  have inner {ι : Type} [Finite ι] (X : I × J → L.Sub ι) [HasLim X] (v : I → J) : HasLim fun i => X (i, v i) := .comp X _
  have outer {ι : Type} [Finite ι] (X : I × J → L.Sub ι) [HasLim X] : HasLim fun v : I → J => ulim 𝒰 fun i => X (i, v i) :=
    have ⟨_, c, o⟩ := HasLim.exists_on X; .of_on c fun v => have := inner X v; on_ultralimit (.of_forall fun _ => o _)
  obtain ⟨s, h⟩ := FieldUltraproduct.exists_fEmb (K := fun _ => L) (uiter 𝒰 fun _ => 𝒱) (fun X => ulim 𝒲 fun v => ulim 𝒰 fun i => X (i, v i))
    (fun X Y _ _ => by have := inner X; have := inner Y; have := outer X; have := outer Y; simp)
    (fun _ X _ => by have := inner X; have := outer X; simp) (fun _ X _ => by have := inner X; have := outer X; simp)
    (fun _ X _ => by have := inner X; have := outer X; simp) fun X _ => by
      have := inner X; have := outer X; have := HasLim.inner (M := fun _ _ => L) X; have := HasLim.outer (M := fun _ _ => L) (fun _ => 𝒱) X
      rw [← (FieldUltraproduct.iterate 𝒰 (fun _ => 𝒱) fun _ _ => L).rk_eq (ulim _ X), FieldUltraproduct.iterate_ultralimit]
      refine eq_of_forall_dist_le fun ε p => le_of_tendsto ((tendsto_rk_ultralimit _ _).dist tendsto_const_nhds) ?_
      filter_upwards [box _ fun i => Metric.tendsto_nhds.1 (tendsto_rk_ultralimit 𝒱 fun j => X (i, j)) ε p] with v l
      exact le_of_tendsto' ((tendsto_rk_ultralimit _ _).dist (tendsto_rk_ultralimit _ _)) fun i => (l i).le
  refine ⟨𝒲, s.comp (flat 𝒰 𝒱 L), ⟨fun X => ?_, fun F X m => ?_⟩⟩
  · obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X (Prod.fst (β := J))
    have e := FieldUltraproduct.flatten_ultralimit (𝒰 := 𝒰) (𝒱 := fun _ => 𝒱) fun i _ => X i
    simp only [ulim_const_eq_ultrapowerDiagonal] at e
    simp [flat, e, h]
  · obtain ⟨Y, _, m, e⟩ := FieldUltraproduct.uprod_flatten.2 m
    have := inner Y; have := outer Y
    rw [SitedFieldEmbedding.comp_apply, flat, ← e, h]
    exact SubField.uprod_ultralimit (.of_forall fun _ => SubField.uprod_ultralimit (.of_forall fun _ => m _))

end RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
