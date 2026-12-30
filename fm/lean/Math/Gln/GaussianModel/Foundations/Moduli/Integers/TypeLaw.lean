import Gln.GaussianModel.Foundations.Integers.ExtensionPlaces
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Galois.Quotient

noncomputable section
namespace GaussianFoundations.Moduli.SpecZ
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Integers
variable {L₀ L : Lin} [World L₀] [World L] [Sheaves L] [Places L] {P : SubField L} {ι : Type} [Finite ι]

structure Pair (P : SubField L) where
  {ι : Type}
  [finite : Finite ι]
  {X Y : L.Sub ι}
  x : P X
  y : P Y

attribute [instance] Pair.finite

abbrev Types (P : SubField L) := ∀ a : Pair P, Icc (0 : ℝ) (Nat.card a.ι)

def typeAt (θ : PartialFieldEmb P L) : C(L.Place, Types P) where
  toFun v a := ⟨rk (val v (θ a.X) ⊓ val v (θ a.Y)), rk_nonneg _, rk_le_card _⟩
  continuous_toFun := continuous_pi fun a => .subtype_mk (((continuous_const (y := rk (θ a.X))).fun_sub (continuous_exc_val_val (θ a.X) (θ a.Y))).congr
    fun v => by simp only [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, sub_sub_cancel]) _

theorem typeAt_apply (θ : PartialFieldEmb P L) (v a) : typeAt θ v a = rk (val v (θ a.X) ⊓ val v (θ a.Y)) := rfl

theorem Pair.exists_mul (a b : Pair P) : ∃ c : Pair P, ∀ θ v, (typeAt θ v a * typeAt θ v b : ℝ) = typeAt θ v c := by
  obtain ⟨S, c, x, y, x', y'⟩ := Site.exists_large ((eventually_on a.X).and ((eventually_on a.Y).and ((eventually_on b.X).and (eventually_on b.Y))))
  obtain ⟨π, d⟩ := Site.exists_disjoint c c
  refine ⟨⟨P.tens a.x (P.perm_mem π b.x), P.tens a.y (P.perm_mem π b.y)⟩, fun θ v => ?_⟩
  replace x := θ.on a.x x
  replace y := θ.on a.y y
  replace x' := On.compl (On.image (θ.on b.x x') π) d
  replace y' := On.compl (On.image (θ.on b.y y') π) d
  simp only [typeAt_apply]
  rw [θ.map_tens a.x (P.perm_mem π b.x), θ.map_tens a.y (P.perm_mem π b.y), θ.map_perm π b.x, θ.map_perm π b.y, val_tens v ⟨S, x, x'⟩,
    val_tens v ⟨S, y, y'⟩, tens_inf_tens, Tensor.rk_tens ((On S).inf (on_val v x) (on_val v y)) ((On _).inf (on_val v x') (on_val v y')), val_perm,
    val_perm, ← Hom.map_inf, Emb.rk_eq]

def SameMeans (μ : Measure L.Place) (θ θ' : PartialFieldEmb P L) : Prop := ∀ a, ∫ v, (typeAt θ v a : ℝ) ∂μ = ∫ v, (typeAt θ' v a : ℝ) ∂μ

variable {θ θ' : PartialFieldEmb P L} {D : PrimeDivisors L Nat.Primes}

theorem SameMeans.integral_eq {μ} [IsProbabilityMeasure μ] (h : SameMeans μ θ θ') (f : C(Types P, ℝ)) :
    ∫ v, f (typeAt θ v) ∂μ = ∫ v, f (typeAt θ' v) ∂μ := by
  have int (θ : PartialFieldEmb P L) (f : C(Types P, ℝ)) : Integrable (fun v => f (typeAt θ v)) μ :=
    .of_bound (f.comp (typeAt θ)).continuous.aestronglyMeasurable ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)
  have cont (θ : PartialFieldEmb P L) : Continuous fun f : C(Types P, ℝ) => ∫ v, f (typeAt θ v) ∂μ := LipschitzWith.continuous <| .mk_one fun f g => by
    rw [dist_eq_norm, ← integral_sub (int θ f) (int θ g), dist_eq_norm]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun v => (f - g).norm_coe_le_norm (typeAt θ v))
  let x (a : Pair P) : C(Types P, ℝ) := ⟨fun t => t a, by fun_prop⟩
  refine closure_minimal (fun f m => ?_) (isClosed_eq (cont θ) (cont θ'))
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints (Algebra.adjoin ℝ (range x)) (fun s t ne => ?_) f)
  · replace m : f ∈ Submodule.span ℝ (Submonoid.closure (range x)) := (Algebra.adjoin_eq_span ℝ _).le m
    rw [mem_ofPred_eq]
    induction m using Submodule.span_induction with
    | zero => simp
    | add f g _ _ a b => simp [integral_add (int _ f) (int _ g), a, b]
    | smul c f _ a => simp [integral_const_mul, a]
    | mem f m =>
      suffices ∃ a, ∀ θ v, f (typeAt θ v) = typeAt θ v a from this.elim fun a e => by simpa only [e] using h a
      induction m using Submonoid.closure_induction with
      | mem f m => obtain ⟨a, rfl⟩ := m; exact ⟨a, fun _ _ => rfl⟩
      | one => exact ⟨⟨P.top (ι := Unit), P.top⟩, by simp [typeAt_apply]⟩
      | mul f g _ _ a b =>
        obtain ⟨a, e⟩ := a
        obtain ⟨b, e'⟩ := b
        simpa only [ContinuousMap.mul_apply, e, e'] using a.exists_mul b
  · obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
    exact ⟨_, ⟨x a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, Subtype.val_injective.ne ne⟩

theorem SameMeans.measure_le {p} (h : SameMeans (placesOver D p) θ θ') (S : Set L.Place) :
    placesOver D p {v | typeAt θ' v ∉ closure (typeAt θ '' S)} ≤ placesOver D p Sᶜ := by
  have : Nonempty {f : C(Types P, ℝ) // ∀ v ∈ S, f (typeAt θ v) = 0} := ⟨0, by simp⟩
  refine (measure_mono fun v m => ?_).trans (placesOver_iUnion_le D p 
    (U := fun f : {f : C(Types P, ℝ) // ∀ v ∈ S, f (typeAt θ v) = 0} => {v | f.1 (typeAt θ' v) ≠ 0})
    (fun f => isOpen_ne_fun (by fun_prop) continuous_const) (fun f g => ⟨⟨f.1 * f.1 + g.1 * g.1, by simp +contextual [f.2, g.2]⟩,
      by simp +contextual [mul_self_add_mul_self_eq_zero]⟩) fun ⟨f, zero⟩ => ?_)
  · obtain ⟨f, zero, one, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_singleton (disjoint_singleton_right.2 m)
    exact mem_iUnion.2 ⟨⟨f, fun v m => zero (subset_closure ⟨v, m, rfl⟩)⟩, by simp [one rfl]⟩
  have meas (θ : PartialFieldEmb P L) := (f.comp (typeAt θ)).continuous.measurable
  have law : (placesOver D p).map (f.comp (typeAt θ)) = (placesOver D p).map (f.comp (typeAt θ')) :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => by
      simp only [integral_map (meas _).aemeasurable g.continuous.aestronglyMeasurable]
      exact h.integral_eq (g.toContinuousMap.comp f)
  have := congrArg (· {0}ᶜ) law
  simp only [Measure.map_apply (meas _) (measurableSet_singleton _).compl] at this
  exact this.ge.trans (measure_mono fun v => mt (zero v))

def back (φ : Ext L₀ L) (c : Copy L L₀) (l : P.toClass ≤ c.dom) : PartialFieldEmb P L :=
  φ.toFieldEmbedding.compPartialFieldEmb ⟨c.emb.restrict l, fun g _ m => c.map_perm g (l m)⟩

theorem eventually_sameMeans (φ : Ext L₀ L) (D : PrimeDivisors L₀ Nat.Primes) (p) : ∀ᶠ c in φ.copies, ∀ (P : SubField L) (l : P.toClass ≤ c.dom),
    SameMeans (placesOver (φ.weak.primes D) p) ((SitedFieldEmbedding.id L).toPartialFieldEmb P) (back φ c l) := by
  obtain ⟨t, l⟩ := (𝓝[>] (0 : ℝ)).exists_seq_tendsto
  have key (V : L₀.Div) (n) : ∀ᶠ c : Copy L L₀ in φ.copies, ∀ A B : L.Sub (Fin n), c.dom A → c.dom B →
      distAt (φ.div V) (φ (c A)) (φ (c B)) = distAt (φ.div V) A B := by
    filter_upwards [φ.eventually_vol (Sum.elim (fun _ : Fin n ⊕ Fin n => 0) fun _ : Fin n => -V)] with c h A B a b
    refine (φ.weak.distAt_eq ..).trans ?_
    simp only [distAt, lenAt, φ.divisorDegree_div, c.emb.rk_eq a, c.emb.rk_eq b]
    rw [← c.emb.map_prod a b, ← c.emb.map_map _ (c.dom.prod a b), h _ (c.dom.map (c.dom.prod a b))]
    congr; ext1 (i | i) <;> simp
  filter_upwards [eventually_countable_forall.2 fun m => eventually_countable_forall.2 (key (t m • D.div p))] with c h P le a
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin a.ι
  have lim (X Y : L.Sub a.ι) := (tendsto_distAt ((φ.weak.primes D).div_nonneg p) (X.reindex e) (Y.reindex e)).comp l
  have same := tendsto_nhds_unique (lim a.X a.Y) ((lim (φ (c a.X)) (φ (c a.Y))).congr fun m => by
    have := h m n _ _ (c.dom.reindex (e := e) (le a.x)) (c.dom.reindex (e := e) (le a.y))
    simp only [map_smul, c.emb.map_reindex e (le a.x), c.emb.map_reindex e (le a.y), Lax.map_reindex] at this
    simp [this])
  have meet (v : L.Place) (X Y : L.Sub a.ι) :
      rk (val v X ⊓ val v Y) = (rk X + rk Y - dist (val v (X.reindex e)) (val v (Y.reindex e))) / 2 := by
    rw [Lax.map_reindex, Lax.map_reindex, dist_reindex, dist_eq_rk]; linarith [rk_sup_add_inf (val v X) (val v Y), (val v).rk_eq X, (val v).rk_eq Y]
  simp only [← integral_placesOver] at same
  simp only [typeAt_apply, meet, integral_div, integral_sub (integrable_const _) (integrable_dist_val ..), PartialRankEmbedding.rk_eq _ a.x, PartialRankEmbedding.rk_eq _ a.y]
  exact congrArg (fun x => (_ - x) / 2) same

end GaussianFoundations.Moduli.SpecZ
