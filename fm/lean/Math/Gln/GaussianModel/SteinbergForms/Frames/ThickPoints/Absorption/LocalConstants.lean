import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.IrrationalConstants
import Gln.GaussianModel.SteinbergForms.Frames.RationalSystems
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.ApproximateKernel

namespace SteinbergForms.Functions

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass MeasureTheory SteinbergRankThree.Pads

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} [IsRich E] {A B C : Fn.Sub Unit} {U V T : Set Site} {ψ : Cell G} {ε δ q : ℝ}

omit [IsRich E] in
theorem Realisation.mimics (ρ : 𝓕.Realisation) : Mimics 𝓕.const.range U δ q A B → Mimics ρ.rational U δ q (ρ.emb A) (ρ.emb B) := by
  rintro ⟨e, t, h⟩
  obtain ⟨f, i⟩ := (show Function.Injective fun X : Fn.Sub Unit => ρ.emb X from fun _ _ => ρ.emb.eq_iff.1).hasLeftInverse
  replace i X : f (ρ.emb X) = X := i X
  refine ⟨fun Y => e (f Y), by simpa [show f ⊤ = ⊤ by simpa using i ⊤, show f ⊥ = ⊥ by simpa using i ⊥] using t, ?_⟩
  rintro _ _ ⟨Y, -, rfl⟩ ⟨Y', -, rfl⟩
  simpa [i] using h _ _ (SitedFieldEmbedding.range_self _ Y) (SitedFieldEmbedding.range_self _ Y')

omit [IsRich E] in
theorem Realisation.ent_emb (ρ : 𝓕.Realisation) (A) : ent ρ.rational (sys ⊤ (ρ.emb A)) = ent 𝓕.const.range (sys ⊤ A) := by
  have k Λ : rawHull ρ.rational Λ (ρ.emb ⊤) (ρ.emb A) = rawHull 𝓕.const.range Λ ⊤ A :=
    unnormalisedHull_emb (ρ.emb.toPartialFieldEmb ⊤) le_top (fun _ => ρ.image_const ▸ .rfl) trivial trivial Λ
  simp [ent, Sys.hull_sys, ← k]

variable (𝓕) in
include 𝓕 in
theorem isRich_field : IsRich Fn := ⟨Nullstellensatz.HasNoNewConstants.rich (j := 𝓕.const) 𝓕.swaps IsRich.out⟩

variable (𝓕) in
theorem exists_global : ∃ W : Weight 𝓕.const.range ⊤, ∀ X ∈ FullSys Fn, W.ent X = ent 𝓕.const.range X := by
  let W : Weight 𝓕.const.range ⊤ := ⟨𝓕.const.range, le_rfl, le_top, exc,
    fun {Y Z A B} _ _ _ _ => by linarith [excess_triangle₄ Y Z A, excess_triangle₄ Z B A], fun _ _ _ _ => Hulls.excess_submodular₄ .., fun _ _ => rfl,
    fun _ _ _ => by simp, fun _ _ _ _ => excess_inf_sup_of_on_compl₂⟩
  refine ⟨W, ?_⟩
  rintro _ ⟨A, a, -, rfl⟩
  simp only [W.ent_sys a, ent, Sys.hull_sys, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact congrArg (· / _) <| setIntegral_congr_fun measurableSet_Ioc fun τ t => le_antisymm
    (le_rawHull fun K m => (W.hull_le a m t.1).trans_eq (by rw [div_eq_inv_mul]))
    ((rawHull_le (inv_pos.2 t.1).le (W.mem_flag a τ)).trans_eq (by rw [Weight.hull, div_eq_inv_mul]))

theorem ent_le_mul (W : Weight 𝓕.const.range ⊤) {X M} (x : X ∈ FullSys Fn) (m : M ∈ FullSys Fn) : W.ent M ≤ W.ent (X * M) :=
  W.ent_le_mul 𝓕.const.rich_range (le_baseConstants_of_swaps 𝓕.swaps) x m

namespace Family

variable (R : 𝓕.Family)

def Keeps (ψ : Cell G) (δ : ℝ) (U : Set Site) (A C : Fn.Sub Unit) : Prop :=
  ∀ i, (R.v i).KeepsShares δ U (R.emb i A) (R.emb i C) fun τ => R.emb i (R.shade ψ τ (A ⊔ C))

include R in
theorem exists_stacks (n : U.Countable) : ∃ (V : Set Site) (f : (ℝ → Fn.Sub Unit) → Fn.Sub Unit), V.Countable ∧ Disjoint U V ∧
    ∀ {Z}, Monotone Z → (∀ τ, On Vᶜ (Z τ)) → (∀ {L : Lin} [Tensor L] [Complete L] (j : SitedFieldEmbedding Fn L) Y, On Vᶜ Y → exc Y (j (f Z)) = ∫ τ in 0..1, exc Y (j (Z τ))) ∧
      (∀ {T}, (∀ τ, On T (Z τ)) → On (V ∪ T) (f Z)) ∧ ∀ {X}, Monotone X → (∀ τ, On Vᶜ (X τ)) → X ≤ Z → f X ≤ f Z := by
  obtain ⟨u, V, w, -, c, d, o⟩ := 𝓕.const.rich_range.1.exists_isUniform n
  have k : u.In (⊤ : SubField Fn).toClass := fun _ => trivial
  have i {Z : ℝ → Fn.Sub Unit} (z : Monotone Z) (h : ∀ τ, On Vᶜ (Z τ)) := u.hasIntegral_of_monotone z fun τ => o.off_of_disjoint disjoint_compl_left (h τ)
  refine ⟨V, u.integral, c, d, fun z h => ⟨fun j Y y => ?_, fun t => (i z h).mem (On.closed _) (fun _ => On.inl (o _)) fun τ => On.inr (t τ),
    fun x g l => w.le (i x g) (i z h) fun τ _ => l τ⟩⟩
  have o : (u.value (.ofPEmb (j.toPartialFieldEmb ⊤).toPartialRankEmbedding le_rfl (j.toPartialFieldEmb ⊤).map_perm) k).In (On V) := fun _ => j.on (o _)
  exact (w.value _ k).exc_eq_intervalIntegral (Label.hasIntegral_const (o.off_of_disjoint disjoint_compl_left y))
    ((i z h).value (.ofPEmb (j.toPartialFieldEmb ⊤).toPartialRankEmbedding le_rfl (j.toPartialFieldEmb ⊤).map_perm) (SubField.closed _) k fun _ => trivial)

variable {R}

noncomputable def Cells.weight (e : R.Cells ψ) : Weight 𝓕.const.range ⊤ :=
  ⟨⊤, le_top, le_rfl, R.weight ψ, fun y z a b => e.cost.le_add a b y z, fun y z a b => e.cost.sup_add_inf a b y z,
    fun y a => e.cost.const_left a y, fun g _ _ => e.weight_perm g .., fun _ _ n _ => e.weight_mul n⟩

theorem exists_local (R : 𝓕.Family) (e : 0 < ε) : ∃ δ > 0, ∀ {ψ} (e : R.Cells ψ) {A C V U}, U.Countable → On Uᶜ A → On U C → 0 < exc ⊤ A → 0 < exc ⊤ C →
    V ∈ FullSys Fn → ent 𝓕.const.range (V * sys ⊤ A) ≤ ent 𝓕.const.range V + δ →
      e.weight.ent (V * sys ⊤ A * sys ⊤ C) ≤ e.weight.ent (sys ⊤ C) + δ → R.Keeps ψ ε U A C := by
  choose δ d shares using fun i => (R.ρ i).exists_shares e
  obtain ⟨η, p, one, l⟩ := ((eventually_lt_nhds one_pos).and (Filter.eventually_all.2 fun i => eventually_lt_nhds (div_pos (d i) four_pos))).exists_gt
  refine ⟨η ^ 2, by positivity, fun {ψ} e A C X U₀ c₁ oA oC pA pC x glob loc i Y y oY => ?_⟩
  have small : η ^ 2 ≤ δ i := by nlinarith [l i]
  obtain ⟨T₀, c₀, d₀, oA, oY⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint U₀ T ∧ On T A ∧ On T Y :=
    have ⟨T, l, c, h⟩ := oA
    have ⟨T', l', c', h'⟩ := oY
    ⟨_, c.union c', Set.subset_compl_iff_disjoint_left.1 (Set.union_subset l l'), ⟨T, by simp, c, h⟩, ⟨T', by simp, c', h'⟩⟩
  obtain ⟨U, f, cU, dU, oC, h⟩ : ∃ (V : Set Site) (f : Fn.Sub Unit → Fn.Sub Unit), V.Countable ∧ Disjoint V T₀ ∧ On V C ∧ ∀ {A}, On Vᶜ A →
      (∀ {L : Lin} [Tensor L] [Complete L] (j : SitedFieldEmbedding Fn L) Y, On Vᶜ Y → exc Y (j (f A)) = ∫ τ in 0..1, exc Y (j (R.shade ψ τ (C ⊔ A)))) ∧
        (∀ {T}, On T A → On (V ∪ T) (f A)) ∧ ∀ {B}, On Vᶜ B → B ≤ A → f B ≤ f A := by
    obtain ⟨V, f, c, d, h⟩ := R.exists_stacks (c₁.union c₀)
    rw [Set.disjoint_union_left] at d
    have k {B} (h : On (U₀ ∪ V)ᶜ B) := e.on_shade (Class.sup _ (On.mono oC d.1.subset_compl_right) (On.mono h (by simp)))
    exact ⟨U₀ ∪ V, fun B => f (R.shade ψ · (C ⊔ B)), c₁.union c, d₀.union_left d.2.symm, On.inl oC, fun o => have ⟨a, b, c⟩ := h (e.monotone_shade _) (k o)
      ⟨fun j Y y => a j Y (On.mono y (by simp)), fun t => On.mono (b (e.on_shade (Class.sup _ (On.inl oC) (On.inr t)))) (by grind),
        fun o l => c (e.monotone_shade _) (k o) (e.shade_mono (sup_le_sup_left l C))⟩⟩
  obtain ⟨V, T, cT, dT, -, oV, pV, rfl⟩ := exists_off x (cU.union c₀)
  have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 dT
  have mim {B} (o : On Uᶜ B) (pB : 0 < exc ⊤ B) (g : e.weight.ent (sys ⊤ B * sys ⊤ C) ≤ e.weight.ent (sys ⊤ C) + η ^ 2) :
      Mimics (R.ρ i).rational U (δ i) (exc ⊤ C) (R.emb i B) (R.emb i (f B)) :=
    have ⟨g, t, h⟩ := e.weight.mimics_of_ent (B := f B) 𝓕.const.rich_range (le_baseConstants_of_swaps 𝓕.swaps) cU trivial trivial oC o p one
      (fun Y y => ((h o).1 (.id _) Y y).trans (by simp only [e.weight.flag_eq, shade]; rfl)) pB pC g
    (R.ρ i).mimics ⟨g, t.trans (mul_le_mul_of_nonneg_right (by linarith only [l i]) (mul_pos pB pC).le), h⟩
  have oA' := On.mono oA dU.subset_compl_left
  have oV' := On.mono oV d₁.subset_compl_left
  have ⟨iA, sA, _⟩ := h oA'
  have ⟨_, _, le⟩ := h (Class.sup _ oA' oV')
  have sub := (dU.union_left d₂.symm).subset_compl_left
  have xA : sys ⊤ A ∈ FullSys Fn := ⟨A, trivial, pA, rfl⟩
  have off := On.mono oA d₂.subset_compl_right
  have t := sys_top_mul oV off
  have m (X : Fn.Sub Unit) := (R.emb i).range_self X
  rw [excess_top_embedding _ C, sup_comm, ← iA _ Y (On.mono oY dU.subset_compl_left)]
  refine shares i cU cT d₁ (m A) (m V) (m _) (m _) y ((R.emb i).on (On.mono oA sub)) (On.mono oY sub) ((R.emb i).on oV)
    ((R.emb i).on (On.mono (sA oA) dT.subset_compl_right)) ((R.emb i).on ((h oV').2.1 oV)) pC (by rwa [excess_top_embedding]) (by rwa [excess_top_embedding])
    (sup_le ((R.emb i).mono (le oA' le_sup_left)) ((R.emb i).mono (le oV' le_sup_right))) ?_ (mim oV' pV ?_) ?_ ?_
  · simp only [iA _ ⊤ (Class.top _)]
    simp only [excess_top_embedding, e.integral_excess_top_shade, excess_top_sup_mul_of_compl oC oA', mul_comm]
  · exact (ent_le_mul _ xA (mul_mem x ⟨C, trivial, pC, rfl⟩)).trans (by rwa [mul_left_comm, ← mul_assoc])
  · rw [← Hom.map_sup]
    exact mim (Class.sup _ oA' oV') (by simpa [t, sup_comm] using (over_of_full (mul_mem x xA) ⊤).pos) (by rwa [sup_comm, ← t])
  · grw [sys_top_mul ((R.emb i).on oV) ((R.emb i).on off), ← Hom.map_sup, (R.ρ i).ent_emb, (R.ρ i).ent_emb, ← t, glob, small]

theorem Keeps.near (h : R.Keeps ψ δ V B C) (e : R.Cells ψ) (oA : On U A) (oB : On U B) (oC : On Uᶜ C) (d : dist A B ≤ δ * exc ⊤ A) (p : 0 ≤ δ)
    (l : (3 + δ) * δ ≤ ε) : R.Keeps ψ ε V A C := by
  intro i Y y o
  have flags A B : ∫ τ in 0..1, exc Y (R.emb i (R.shade ψ τ B)) ≤ (∫ τ in 0..1, exc Y (R.emb i (R.shade ψ τ A))) + dist A B := by
    have k A := SteinbergRankThree.Flags.integrable (monotone_const (c := Y)) (e.isShade A i).mono 0 1
    have j := SteinbergRankThree.Flags.integrable (e.monotone_shade A) (e.monotone_shade B) 0 1
    grw [← excess_le_dist₂, ← e.integral_excess_shade_shade_le A B, ← intervalIntegral.integral_add (k A) j]
    exact intervalIntegral.integral_mono zero_le_one (k B) ((k A).add j) fun τ => (excess_triangle₄ ..).trans_eq (congrArg _ ((R.emb i).excess_hom_eq ..))
  have kernels (A B : Fn.Sub Unit) Y : exc Y (R.emb i B) ≤ exc Y (R.emb i A) + dist A B := by
    grw [← excess_le_dist₂, ← (R.emb i).excess_hom_eq A B]; exact excess_triangle₄ ..
  have := 𝓕.isRich_field
  have d' := dist_sup_le d oA oB oC
  rw [excess_top_sup_mul_of_compl oA oC] at d'
  have f := flags (A ⊔ C) (B ⊔ C)
  have g := flags (B ⊔ C) (A ⊔ C)
  have k := kernels B A Y
  rw [dist_comm] at g k
  have n := exc_nonneg ⊤ C
  have n' := exc_nonneg ⊤ A
  have ⟨lo, hi⟩ := abs_le.1 (h i Y y o)
  have k' := kernels A B
  grw [d] at k k'
  have t := k' ⊤
  simp only [excess_top_embedding] at lo hi t ⊢
  refine abs_le.2 ⟨?_, ?_⟩
  · linear_combination lo + f + d' + exc ⊤ C * (k + δ * t + exc ⊤ A * l)
  · linear_combination hi + g + d' + exc ⊤ C * (k' Y + δ * t + exc ⊤ A * l)

end Family

end SteinbergForms.Functions
