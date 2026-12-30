import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowsOfLegs
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Basic
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Maass Filter Topology

variable {L k k' K C : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} [Tensor k] [Complete k] [IsRich k] [Tensor k']
  [Complete k'] [Tensor K] [Tensor C] [Complete C] {V : ℕ → Type}

variable (k) in
structure AbsoluteExt extends Extension k where
  [rich : IsRich Ω]
  absolute : Absolute j

attribute [instance] AbsoluteExt.rich

namespace AbsoluteExt
variable (A : AbsoluteExt k)

variable (V) in
def types : Set (TypeOverField k V) := Set.range (typeOver A.j)

abbrev trans [IsRich k'] {i : SitedFieldEmbedding A.Ω k'} (a : Absolute i) : AbsoluteExt k := ⟨⟨k', i.comp A.j⟩, A.absolute.trans a⟩

variable (V) in
def Saturated : Prop := ∀ B : AbsoluteExt k, A.types V ⊆ B.types V → B.types V ⊆ A.types V

omit [Complete k] [IsRich k] in
theorem types_subset [IsRich k'] {i : SitedFieldEmbedding A.Ω k'} (a : Absolute i) : A.types V ⊆ (A.trans a).types V := by
  rintro _ ⟨B, rfl⟩; exact ⟨B.image i, typeOver_image ..⟩

variable (k V) in
theorem exists_saturated : ∃ A : AbsoluteExt k, A.Saturated V := by
  obtain ⟨_, -, ⟨A, rfl⟩, m⟩ := zorn_subset_nonempty (Set.range (types (k := k) V)) (fun c s h n => by
    choose A e using fun i : c => s i.2
    have := n.to_subtype; have : IsDirectedOrder c := h.directedOn.isDirectedOrder
    let 𝒰 := Ultrafilter.of (atTop : Filter c)
    refine ⟨_, ⟨⟨⟨_, .ulim 𝒰 fun i => (A i).j⟩, .uprod fun i => (A i).absolute⟩, rfl⟩, fun t m τ x => ?_⟩
    obtain ⟨B₀, b₀⟩ := (e ⟨t, m⟩).ge x
    have (i : c) : ∃ B : Family V (A i).Ω, (∀ n a S, On S (B₀ n a) → On S (B n a)) ∧ (⟨t, m⟩ ≤ i → typeOver (A i).j B = τ) := by
      by_cases l : ⟨t, m⟩ ≤ i
      · exact ((e i).ge (l x)).imp fun B b => ⟨fun _ _ _ => on_of_typeOver (b₀.trans b.symm), fun _ => b⟩
      · exact ⟨fun _ _ => ⊤, by simp [l]⟩
    choose B o b using this
    refine ⟨_, tendsto_nhds_unique ((FieldUltraproduct.ultra 𝒰 _).tendsto_typeOver (B := B) (fun n a => ?_) fun i => (A i).j)
      (tendsto_const_nhds.congr' (((eventually_ge_atTop _).mono fun i l => (b i l).symm).filter_mono (Ultrafilter.of_le _)))⟩
    obtain ⟨S, c, u⟩ := exists_on (B₀ n a)
    exact (HasLim.of_on c fun i => o i n a S u).out) _ ⟨⟨⟨k, .id k⟩, .refl k⟩, rfl⟩
  exact ⟨A, fun B l => m ⟨B, rfl⟩ l⟩

end AbsoluteExt

variable (N) in
abbrev GenericAt (ξ : ℕ → PartialFieldEmb N.field K) (n : ℕ) : Prop := GenericOver N (⨆ i < n, (ξ i).range) (ξ n)

theorem genericAt_comp (σ : SitedFieldEmbedding C K) {ξ : ℕ → PartialFieldEmb N.field C} {n} : GenericAt N (σ.compPartialFieldEmb <| ξ ·) n ↔ GenericAt N ξ n := by
  have e : ⨆ i < n, (σ.compPartialFieldEmb (ξ i)).range = (⨆ i < n, (ξ i).range).image σ := by
    rw [(SubField.gc σ).l_iSup₂]; congr! 4; ext; simp [PartialFieldEmb.range_apply]
  rw [GenericAt, e]
  refine ⟨fun h _ _ A X z a x => ?_, ?_⟩
  · simpa only [SitedFieldEmbedding.compPartialFieldEmb_apply, ← Hom.map_inf, Emb.rk_eq] using h (X := σ X) z a ⟨X, x, rfl⟩
  · rintro h _ _ A _ z a ⟨X, x, rfl⟩; simpa only [SitedFieldEmbedding.compPartialFieldEmb_apply, ← Hom.map_inf, Emb.rk_eq] using h z a x

theorem genericAt_congr {ξ ξ' : ℕ → PartialFieldEmb N.field K} {n} (h : GenericAt N ξ n)
    (e : ∀ i ≤ n, ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → ξ i A = ξ' i A) : GenericAt N ξ' n := fun _ _ A X z a x => by
  rw [← e n le_rfl _ _ a, ← e n le_rfl _ _ (N.act.mem z a)]
  exact h z a (SubField.mono (iSup₂_mono fun i l => (PartialFieldEmb.range_le _).2 fun _ _ A a => ⟨A, a, e i l.le _ _ a⟩) x)

theorem AbsoluteExt.Saturated.exists_successive [IsRich k'] {A : AbsoluteExt k} (h : A.Saturated (ℕ × V ·)) {i : SitedFieldEmbedding A.Ω k'} (a : Absolute i)
    {c : SitedFieldEmbedding k C} {B : Family V C} (gen : c.range ⊔ B.field = ⊤) {u : SitedFieldEmbedding C k'} (comm : u.comp c = i.comp A.j) {ξ : PartialFieldEmb N.field C}
    (g : GenericOver N i.range (u.compPartialFieldEmb ξ)) :
    ∃ (A' : AbsoluteExt k) (σ : ℕ → SitedFieldEmbedding C A'.Ω), (∀ n, (σ n).comp c = A'.j) ∧ Successive N fun n => (σ n).compPartialFieldEmb ξ := by
  have (n : ℕ) : ∃ σ : ℕ → SitedFieldEmbedding C A.Ω, (∀ m, (σ m).comp c = A.j) ∧ ∀ m < n, GenericAt N (fun m => (σ m).compPartialFieldEmb ξ) m := by
    have back {n} (τ : ℕ → SitedFieldEmbedding C k') (t : ∀ m, (τ m).comp c = i.comp A.j) (g : ∀ m < n, GenericAt N (fun m => (τ m).compPartialFieldEmb ξ) m) :
        ∃ σ : ℕ → SitedFieldEmbedding C A.Ω, (∀ m, (σ m).comp c = A.j) ∧ ∀ m < n, GenericAt N (fun m => (σ m).compPartialFieldEmb ξ) m := by
      let B' : Family (ℕ × V ·) k' := fun n p => τ p.1 (B n p.2)
      obtain ⟨_, e⟩ := h _ (A.types_subset a) ⟨B', rfl⟩
      obtain ⟨π, p, -⟩ := exists_partialFieldEmb_over e.symm
      let D := (i.comp A.j).range ⊔ B'.field
      have l (m) : ⊤ ≤ D.preimage (τ m) := gen ▸ sup_le (c.range_le.2 fun _ _ X => SubField.sup_left ⟨X, trivial, (fEmb_congr (t m) X).symm⟩)
        (Family.field_le.2 fun n a => SubField.sup_right (B'.mem_field n (m, a)))
      choose ρ r using fun m => D.incl.exists_lift (τ m) fun _ _ X => D.range_incl.ge (l m trivial)
      refine ⟨fun m => π.toSitedFieldEmbedding.comp (ρ m), fun m => SitedFieldEmbedding.ext fun _ _ X => .trans ?_ (p X), fun m l => ?_⟩
      · exact congrArg (π ·) ((r m _).trans (fEmb_congr (t m) X))
      exact (genericAt_comp π.toSitedFieldEmbedding (ξ := fun m => (ρ m).compPartialFieldEmb ξ)).2 ((genericAt_comp D.incl).1 (genericAt_congr (g m l) fun m _ _ _ _ _ => (r m _).symm))
    induction n with
    | zero => exact back (fun _ => u) (fun _ => comm) nofun
    | succ n ih =>
    obtain ⟨σ, s, k⟩ := ih
    refine back (fun m => if m < n then i.comp (σ m) else u) (fun m => by split; exacts [congrArg i.comp (s m), comm]) fun m l => ?_
    obtain l | rfl := (Nat.le_of_lt_succ l).lt_or_eq
    · exact genericAt_congr ((genericAt_comp i).2 (k m l)) fun j p => by simp [p.trans_lt l]
    simp only [GenericAt, lt_irrefl, ↓reduceIte]
    exact g.mono (iSup₂_le fun j l => (PartialFieldEmb.range_le _).2 (by simp [l]))
  choose σ s k using this
  let 𝒰 := hyperfilter ℕ
  refine ⟨A.trans (.upow A.Ω 𝒰), fun m => .ulim 𝒰 (σ · m), fun m => SitedFieldEmbedding.ext fun _ _ X => ?_, fun m ι _ Y X z y x => ?_⟩
  · simp [show ∀ n, σ n m (c X) = A.j X from fun n => fEmb_congr (s n m) X]
  obtain ⟨X, _, w, rfl⟩ := SubField.mono (F' := .uprod 𝒰 fun n => ⨆ i < m, ((σ n i).compPartialFieldEmb ξ).range) (iSup₂_le fun j l =>
    (PartialFieldEmb.range_le _).2 fun _ _ Y y => SubField.uprod_ultralimit (.of_forall fun n => SubField.mem_iSup j (SubField.mem_iSup l (((σ n j).compPartialFieldEmb ξ).range_self y)))) x
  simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, SitedFieldEmbedding.ultralimit_apply, ← ultralimit_inf]
  exact rk_ultralimit_eq ((tendsto_rk_ultralimit ..).congr' (((eventually_gt_atTop m).mono fun n l => (k n m l z y (w n)).symm).filter_mono Nat.hyperfilter_le_atTop))

end SteinbergForms.Legs
