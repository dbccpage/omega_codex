import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.BinaryDigitsBits
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Transport
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.ChargedBits
import Gln.GaussianModel.Foundations.Assembly.RiemannHypothesis

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter TestsBoundedBy
variable {L K : Lin} [World L] [World K] {A : Type} [Ring A]

def Transfer.comap {gen gen' : Set ℕ → Set (End L)} {tests hcircuitOfLevel} (T : Transfer gen tests K) (e : Site ↪ Site)
    (h : ∀ S, ∀ a ∈ gen' S, (move e).onEnd Unit a ∈ gen S)
    (k : ∀ a : ℕ → Placement → End L, a ∈ hcircuitOfLevel → (fun n p => (move e).onEnd Unit (a n p)) ∈ tests) :
    Transfer gen' hcircuitOfLevel K where
  To a := T.To fun p => (move e).onEnd Unit (a p)
  one := by simpa using T.one
  mul a b := by simpa using T.mul a b
  sub a b := by simpa using T.sub a b
  eq a b e := T.eq a b (e.mono fun _ => congrArg _)
  toDivHom := T.toDivHom
  exists_to l s := T.exists_to ⟨l.mem.mono fun _ => h _ _, fun f => (l.fixed f).mono fun _ => congrArg _⟩ fun p => size_move e (s p)
  test m p r := T.test (k _ m) p fun n => (r n).mono fun p l => by rw [← (move e).rk_eq, Hom.map_image] at l; simpa using l
  swap s t := T.swap s t

theorem exists_tight (R : ∀ ℓ : {ℓ // 1 < ℓ}, Loose L ℓ ℕ) (f : A →+* End L) (b : ∀ a, ∃ D, Size (f a) D) (s : Site) :
    ∃ (K : Lin) (_ : World K) (d : DivHom L K) (g : A →+* End K), (Neutral : Class K).HasSwaps ∧ (∀ ℓ > 1, Nonempty (Even K ℓ)) ∧
      (∀ a, On {s} (g a).graph) ∧ (∀ a b, f a = f b → g a = g b) ∧ ∀ a D, Size (f a) D → Size (g a) (d.div D) := by
  obtain ⟨e⟩ : Nonempty (({ℓ // 1 < ℓ} ⊕ ℕ) × Site ≃ Site) := Cardinal.eq.1 (by
    rw [← Cardinal.mul_def]; exact Cardinal.mul_eq_right (by simp) (Cardinal.mk_le_aleph0.trans (by simp)) (Cardinal.mk_ne_zero _))
  let u k : Site ↪ Site := ⟨fun s => e (k, s), fun _ => by simp⟩
  let μ k := (move (L := L) (u k)).onEnd Unit
  have far {k l} a b (n : k ≠ l) : Commute (μ k a) (μ l b) :=
    commute_of_indep (by
      simpa [μ] using On.indep (on_move (u k) a.graph) (on_move (u l) b.graph) (Set.disjoint_range_iff.2 fun _ _ h => n (congrArg Prod.fst (e.injective h))))
  let gen (S : Set ℕ) := {x | (∃ ℓ, ∃ a ∈ (R ℓ).gen S, μ (.inl ℓ) a = x) ∨ ∃ n ∈ S, ∃ a, μ (.inr n) a = x}
  have lies a : Lies gen {s} fun p => μ (.inr (p s)) a := ⟨.of_forall fun p => .inr ⟨_, by simp, a, rfl⟩, fun h => by simp [h s]⟩
  obtain ⟨K, w, swaps, ⟨T⟩⟩ := exists_transfer (gen := gen) (tests := ⋃ ℓ, (fun a n p => μ (.inl ℓ) (a n p)) '' (R ℓ).testOperatorFamilies)
    (fun _ _ l _ => Or.imp (.imp fun ℓ => .imp fun _ => .imp_left ((R ℓ).mono l ·)) (.imp fun n => .imp_left (@l n))) (by
      rintro S S' _ _ d (⟨k, a, x, rfl⟩ | ⟨k, x, a, rfl⟩) (⟨l, b, y, rfl⟩ | ⟨l, y, b, rfl⟩)
      · obtain rfl | n := eq_or_ne k l; exacts [((R k).comm d x y).map _, far _ _ (by simpa)]
      exacts [far _ _ (by simp), far _ _ (by simp), far _ _ (by simpa using d.ne_of_mem x y)])
    (Set.countable_iUnion fun _ => (Set.countable_range _).image _) (RingHom.pi fun p => μ (.inr (p s))) lies fun _ _ => size_move _
  choose D z using b
  choose g t o _ using fun a => T.exists_to (lies (f a)) fun _ => size_move _ (z a)
  refine ⟨K, w, T.toDivHom, .mk' ⟨⟨g, T.eq (t 1) T.one (by simp)⟩, fun a b => T.eq (t _) (T.mul (t a) (t b)) (by simp)⟩
    (AddMonoidHom.ofMapSub g fun a b => T.eq (t _) (T.sub (t a) (t b)) (by simp)).map_add, swaps,
    fun ℓ l => Loose.exists_even (R := R ⟨ℓ, l⟩) (T.comap (u (.inl ⟨ℓ, l⟩)) (fun _ a m => .inl ⟨_, a, m, rfl⟩) fun a m => Set.mem_iUnion.2 ⟨_, a, m, rfl⟩),
    fun a => On.mono (o a) (by simp), fun a b e => T.eq (t a) (t b) (by simp [e]), fun a D z => ?_⟩
  obtain ⟨x, v, -, k⟩ := T.exists_to (lies (f a)) fun _ => size_move _ z
  rwa [T.eq v (t a) (by simp)] at k

variable [h : Readings.HasRough]

theorem exists_extension_with_readings (swaps : (Neutral : Class L).HasSwaps) (B : Statement.BitPermutationGraphs L) (f : A →+* End L) (b : ∀ a, ∃ D, Size (f a) D) (s : Site) :
    ∃ (K : Lin) (_ : World K) (d : DivHom L K) (g : A →+* End K), (Neutral : Class K).HasSwaps ∧ (∀ ℓ > 1, Nonempty (Even K ℓ)) ∧
      (∀ a, On {s} (g a).graph) ∧ (∀ a b, f a = f b → g a = g b) ∧ ∀ a D, Size (f a) D → Size (g a) (d.div D) := by
  obtain ⟨M, _, φ, k⟩ := exists_loose swaps
  obtain ⟨K, w, d, g, swaps, R, o, e, z⟩ := exists_tight (fun ℓ => have := Fact.mk ℓ.2; (k ℓ (h.out B ℓ).some).some) ((φ.onEnd Unit).comp f)
    (fun a => ⟨_, size_ext φ (b a).choose_spec⟩) s
  exact ⟨K, w, ⟨d.div ∘ₗ φ.div, by simp [φ.div_inf, d.div_inf], by simp [φ.divisorDegree_div, d.divisorDegree_div]⟩, g, swaps, R, o,
    fun a b h => e a b (by simp [h]), fun a D h => z a _ (size_ext φ h)⟩

variable [Readings.HasEntropy]

instance : GaussianBits := ⟨⟨∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1, fun F _ _ => by
  obtain ⟨L, _, M, swaps, B, -⟩ := Fields.NumberFieldEmbedding.exists_chargedBits_fourthMomentBound F
  obtain ⟨f, e⟩ := exists_ofEnd M.act M.mem_graph
  have size {a : Large F} {D} (h : SizeLe a.1 D) : Size (f a) (Finsupp.linearCombination ℝ M.div D) :=
    size_iff.2 (e a ▸ ⟨M.bdl_graph a, (M.deg_graph h).ge⟩)
  have b a : ∃ D, Size (f a) D := ⟨_, size (exists_size a).choose_spec⟩
  obtain ⟨K, w, d, g, swaps, R, o, eq, z⟩ := exists_extension_with_readings swaps B f b M.site
  obtain ⟨E⟩ := R 2 one_lt_two
  obtain ⟨B, q⟩ := E.exists_bits
  refine ⟨K, w, ?_, B, fun ξ => q ▸ hasKurtosisBound_of_law (E.law_q ξ), swaps, hasReadings fun ℓ l I _ _ =>
    let ⟨u, inj, _⟩ := Site.exists_new I Set.countable_empty; (R ℓ l.out).map (restrict ·.toSitedCharts ⟨u, inj⟩)⟩
  exact {
    div p := d.div (M.div p)
    div_nonneg p := inf_eq_left.1 (by simpa [M.div_nonneg] using (d.div_inf 0 (M.div p)).symm)
    divisorDegree_div p := (d.divisorDegree_div _).trans (M.divisorDegree_div p)
    div_inf h := by rw [← d.div_inf, M.div_inf h, map_zero]
    site := M.site
    act := toEnd.comp g
    graph a := (g a).graph
    mem_graph _ := isGraph_toEnd _
    on_graph := o
    bdl_graph a := (z a _ (b a).choose_spec).bundle_graph₃
    act_congr h := congrArg toEnd (eq _ _ (Lin.Map.graph_injective (by ext; rw [e, e, M.mem_graph, M.mem_graph, M.act_congr h])))
    deg_graph h := by simpa [Finsupp.apply_linearCombination, Function.comp_def, deg_top] using (z _ _ (size h)).deg_eq }⟩⟩

instance : ChargedBitReadingsExist where
  existsChargedWorld F _ _ :=
    let ⟨C, h⟩ := GaussianBits.out
    let ⟨L, w, M, B, k, r⟩ := h F
    ⟨L, w, M, C, Fields.NumberFieldEmbedding.hasCharges B k, r⟩
  emb φ e n h := hasReadings fun ℓ _ I _ _ => (h.sited ℓ I).nonempty.map fun R =>
    transport R φ R.site (fun ⟨T, l, c, f⟩ => ⟨T, l, c, fun g k => by rw [← e, f g k]⟩) n
  limit Λ h := hasReadings fun ℓ _ I _ _ => exists_limit Λ fun n => ((h n).sited ℓ I).choose

end GaussianFoundations.Motives.Split
