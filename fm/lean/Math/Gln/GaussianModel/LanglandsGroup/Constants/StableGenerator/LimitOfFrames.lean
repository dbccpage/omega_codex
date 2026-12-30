import Gln.GaussianModel.Foundations.Galois.SplittingField
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Cell
import Gln.GaussianModel.Foundations.Galois.Label.Extension
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

namespace LanglandsGroupTheory.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Galois.Normal Maass Lin.Sub Filter Topology Set Metric MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι T : Type} [Finite ι] {B : T → Ω.Sub ι} {S : Set Site} {r : ℝ} {F : SubField Ω}

theorem le_rk_iSup {P : T → Ω.Sub Unit} (b : ∀ t, On Sᶜ (B t)) (p : ∀ t, On S (P t)) (rank : ∀ t, rk (B t) = r) :
    r * rk (⨆ t, P t) ≤ rk (⨆ t, B t ⊓ (P t).pow ι) := by
  classical
  refine le_of_tendsto_of_tendsto' (((continuous_rk.tendsto _).comp (Maass.tendsto_finsetSup P)).const_mul r)
    ((continuous_rk.tendsto _).comp (Maass.tendsto_finsetSup _)) fun s => ?_
  dsimp only [Function.comp]
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s _ ih =>
    have l : (s.sup fun t => B t ⊓ (P t).pow ι) ≤ (s.sup P).pow ι := Finset.sup_le fun _ h => inf_le_right.trans (pow_mono (Finset.le_sup h))
    have q : On S (s.sup P) := (On S).finsetSup fun _ _ => p _
    have := excess_mono₃ (le_refl (B t ⊓ (P t).pow ι)) l
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, ← pow_inf, rk_inf_pow (On.indep_compl (p t) (b t)).symm, rk_inf_pow (On.indep_compl ((On S).inf (p t) q) (b t)).symm,
      rank, ← mul_sub, ← excess_eq_rank_sub_rank_inf₂, exc, exc] at this
    rw [Finset.sup_insert, Finset.sup_insert]; linarith

variable [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]

theorem le_integral {u : Label Ω T} {X} (h : u.HasIntegral B X) {H : Set T → Ω.Sub ι} (empty : H ∅ = ⊥) (union : ∀ V W, H (V ∪ W) = H V ⊔ H W)
    (near : ∀ t, ∀ η > 0, ∃ O ∈ 𝓝 t, ∃ Y, (∀ V, Indep Y (u V)) ∧ (∀ s ∈ O, dist Y (B s) ≤ η) ∧ ∀ V ⊆ O, Cell u.law V → H V ≤ Y ⊓ (u V).pow ι) :
    H univ ≤ X := by
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun η p => ?_) (exc_nonneg ..))
  suffices ∃ W, univ ⊆ W ∧ Cell u.law W ∧ ∀ V ⊆ W, Cell u.law V → exc (H V) X ≤ η * u.law.real V by
    obtain ⟨W, l, -, k⟩ := this; simpa using k _ l (compl_empty ▸ Cell.empty.compl)
  refine isCompact_univ.induction_on (p := fun O => ∃ W, O ⊆ W ∧ Cell u.law W ∧ ∀ V ⊆ W, Cell u.law V → exc (H V) X ≤ η * u.law.real V)
    ⟨∅, le_rfl, .empty, fun V l _ => by simp [subset_empty_iff.1 l, empty, excess_eq_zero₂.2]⟩ (fun _ _ l ⟨W, k, h⟩ => ⟨W, l.trans k, h⟩) ?_ fun t _ => ?_
  · rintro _ _ ⟨W, l, c, k⟩ ⟨W', l', c', k'⟩
    refine ⟨_, union_subset_union l l', c.union c', fun V s v => ?_⟩
    rw [← measureReal_inter_add_sdiff c.1, mul_add]
    grw [← k _ inter_subset_right (v.inter c), ← k' (V \ W) (sdiff_subset_iff.2 s) (v.inter c.compl), ← excess_sup_le₂, ← union, inter_union_sdiff]
  obtain ⟨O, m, Y, i, d, l⟩ := near t η p
  obtain ⟨W, s, w, o, c⟩ := exists_cell u.law m
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (o.mem_nhds w), W, le_rfl, c, fun V k v => ?_⟩
  grw [excess_mono₃ (l V (k.trans s) v) (inf_le_left (b := (u V).pow ι)), excess_le_dist₂, (Label.hasIntegral_const i).dist_inf_event h v.1]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (measure_lt_top ..) fun t m => by simpa using d t (s (k m)))

variable (μ : Measure T) [IsProbabilityMeasure μ]

structure IsFrame (ε : ℝ) (P : T → Ω.Sub Unit) : Prop where
  large : ⨆ t, P t = ⊤
  small (V) : rk (⨆ t ∈ V, P t) ≤ μ.real (cthickening ε V) + ε

variable {μ} {𝒰 : Ultrafilter ℕ} {ε : ℕ → ℝ} {P : ℕ → T → Ω.Sub Unit}

theorem exists_label (frame : ∀ n, IsFrame μ (ε n) (P n)) (lim : Tendsto ε 𝒰 (𝓝 0)) :
    ∃ u : Label (FieldUltrapower 𝒰 Ω) T, u.law = μ ∧ ∀ V, Cell μ V → u V = ulim 𝒰 fun n => ⨆ t ∈ V, P n t := by
  have le {V} (c : Cell μ V) : rk (ulim 𝒰 fun n => ⨆ t ∈ V, P n t) ≤ μ.real V :=
    le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) (by simpa using (c.tendsto.comp lim).add lim) fun n => (frame n).small V
  refine Label.exists_of_algebra (𝒜 := {V | Cell μ V}) μ ⟨Cell.empty, fun _ => Cell.compl, fun _ _ => Cell.union⟩ (generateFrom_cell μ) _
    (fun V _ W _ => by simp only [iSup_union, ultralimit_sup]) fun V (c : Cell μ V) => (le c).antisymm ?_
  have := rk_sup_le (ulim 𝒰 fun n => ⨆ t ∈ V, P n t) (ulim 𝒰 fun n => ⨆ t ∈ Vᶜ, P n t)
  simp only [← ultralimit_sup, ← iSup_union, union_compl_self, iSup_univ, (frame _).large, ultralimit_top₂, rk_top, Nat.card_unique, Nat.cast_one] at this
  linarith [le c.compl, probReal_compl_eq_one_sub (μ := μ) c.1]

theorem rational (frame : ∀ n, IsFrame μ (ε n) (P n)) (lim : Tendsto ε 𝒰 (𝓝 0)) (p : ∀ n t, On S (P n t)) (b : ∀ t, On Sᶜ (B t))
    (cont : Continuous B) (rank : ∀ t, rk (B t) = r) (steady : ∀ t, ∀ η > 0, ∃ Y, rk Y ≤ r + η ∧ ∀ᶠ s in 𝓝 t, B s ≤ Y)
    (hulls : ∀ n, F (⨆ t, B t ⊓ (P n t).pow ι)) : ∃ u : Label (FieldUltrapower 𝒰 Ω) T, u.law = μ ∧ Rational (F.upow 𝒰) u fun t => udiag 𝒰 Ω (B t) := by
  obtain ⟨u, rfl, e⟩ := exists_label frame lim
  have o : u.In (On S) := by
    have {V} (c : Cell u.law V) : On S (u V) := e V c ▸ on_ultralimit (.of_forall fun n => on_iSup fun t => on_iSup fun _ => p n t)
    exact u.in_of_generators (generateFrom_cell u.law) (On.closed S) fun V c => ⟨this c, this (Cell.compl c)⟩
  have off t := (udiag 𝒰 Ω).on (b t)
  have int := Label.hasIntegral_of_continuous (A := fun t => udiag 𝒰 Ω (B t)) ((udiag 𝒰 Ω).continuous.comp cont) o off
  refine ⟨u, rfl, .of_hasIntegral o off int ?_⟩
  convert SubField.uprod_ultralimit (𝒰 := 𝒰) (F := fun _ => F) (.of_forall hulls)
  refine (eq_of_le_of_rk_le ?_ (le_rk_ultralimit (.of_forall fun n => ?_))).symm
  swap; · simpa [int.rk_eq, rank, (frame n).large] using le_rk_iSup b (p n) rank
  have := le_integral int (H := fun V => ulim 𝒰 fun n => ⨆ t ∈ V, B t ⊓ (P n t).pow ι) (by simp) (by simp only [iSup_union, ultralimit_sup, implies_true])
  simp only [iSup_univ] at this
  refine this fun t η q => ?_
  obtain ⟨Y, y, m⟩ := steady t η q
  have le {s} (h : B s ≤ Y) : B s ≤ ⨆ (s) (_ : B s ≤ Y), B s := le_iSup₂ (f := fun s _ => B s) s h
  refine ⟨_, m, udiag 𝒰 Ω (⨆ (s) (_ : B s ≤ Y), B s), fun V => (On.indep_compl (o V) (SitedFieldEmbedding.on _ (on_iSup fun s => on_iSup fun _ => b s))).symm,
    fun s h => ?_, fun V l c => ?_⟩
  · rw [Emb.dist_eq, dist_comm, dist_of_le (le h), rank]
    linarith [rk_mono (iSup₂_le fun _ h => h : ⨆ (s) (_ : B s ≤ Y), B s ≤ Y)]
  · rw [e V c, ← ultralimit_pow, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
    exact ultralimit_mono₄ (.of_forall fun n => iSup₂_le fun s h => inf_le_inf (le (l h)) (pow_mono (le_biSup _ h)))

end LanglandsGroupTheory.Powers
