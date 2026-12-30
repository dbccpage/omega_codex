import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AffinoidAtlas

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set SteinbergForms.Leaf.Potential MeasureTheory
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G) (Q : Problem K n G) (O : Set G) {U V Y Y' : Set (Pt n)} {𝒜 : Set (Set (Pt n))}
  {Ψ : Pt n → ℝ} {B C C₀ E M Θ θ t y : ℝ} {g : G} {z : Pt n} {N : K.Mod Unit}

theorem IsAnalytic.subset {Z} {N : V → K.Mod Unit} (h : IsAnalytic Z Θ N) (l : U ⊆ V) : IsAnalytic Z Θ (N ∘ inclusion l) := by
  obtain ⟨J, _, κ, _, _, R, ρ, A, c, f, s, hc, m, e⟩ := h
  have le : ∀ f ∈ analyticOn V, f ∘ inclusion l ∈ analyticOn U := fun _ ⟨_, a, e⟩ => e ▸ mem_analyticOn (analytic_mono₂ a l)
  have t : Tendsto (Prod.map (inclusion l) (inclusion l)) (weak (analyticOn U)) (weak (analyticOn V)) :=
    tendsto_iInf.2 fun f => tendsto_iInf.2 fun i => tendsto_comap_iff.2 (tendsto_comap.mono_left (iInf₂_le _ (le f i)))
  refine ⟨J, inferInstance, κ, inferInstance, inferInstance, R, ρ, fun y => A (inclusion l y), c, f, s, hc,
    fun j => ⟨fun y => (m j).int (inclusion l y), fun i u v => le (A · j i u v) ((m j).mem i u v), fun ε p => ?_⟩, fun y => e (inclusion l y)⟩
  obtain ⟨W, w, h⟩ := (m j).slow ε p
  exact ⟨_, t w, h.mono fun _ => .imp fun _ => .imp_right fun h y i => h (Prod.map (inclusion l) (inclusion l) y) i⟩

def Controls (𝒜 : Set (Set (Pt n))) (Y : Set (Pt n)) (C C₀ : ℝ) : Prop :=
  ∀ V ∈ 𝒜, ∀ γ, ∀ g ∈ O, ∀ z ∈ V, L.toG γ * g ∈ O → L.toSL γ • z ∈ Y → Q.Moves C C₀ V (L.toG γ) (L.toSL γ)

variable [NeZero n]

theorem finite_moves (h : Leaf.Bounded Y) (k : Leaf.Bounded Y') : {γ | ∃ g ∈ closure L.window, ∃ z ∈ Y, L.toG γ * g ∈ L.window ∧ L.toSL γ • z ∈ Y'}.Finite :=
  have := L.topGroup
  let ⟨_, c, l⟩ := h.exists_isCompact k
  (L.proper (L.isCompact_window.mul L.isCompact_window.inv) c).subset fun _ ⟨g, a, z, b, c, d⟩ =>
    ⟨⟨_, subset_closure c, g⁻¹, by simpa using a, by simp⟩, l _ z b d⟩

variable {L O} in
theorem Uniform.exists_controls {𝒟 𝒬} (h : Uniform (K := K) L.toG L.toSL 𝒟 𝒬) (o : O ⊆ L.window) (b : Leaf.Bounded Y) :
    ∃ (𝒰 : Set (Set (Pt n))) (C₀ : ℝ), 𝒰.Finite ∧ (∀ U ∈ 𝒰, Plain U) ∧ (∀ᶠ V in fine Y, ∃ U ∈ 𝒰, U ∈ around V) ∧ ∀ Y', Leaf.Bounded Y' →
      ∀ᶠ C in atTop, ∀ Q ∈ 𝒬, ∀ 𝒜, (∀ V ∈ 𝒜, V ⊆ 𝒟 ∧ ∃ U ∈ 𝒰, V ⊆ U) → Controls L Q O 𝒜 Y' C C₀ := by
  obtain ⟨t, h⟩ := h
  obtain ⟨𝒰, f, p, k⟩ := exists_plain b t
  have this (U : 𝒰) : ∃ C₀, ∀ γ, ∀ᶠ C in atTop, ∀ Q ∈ 𝒬, Q.Moves C C₀ (U ∩ 𝒟) (L.toG γ) (L.toSL γ) :=
    let ⟨a, j, c, q, l⟩ := p U U.2; h j c q _ inter_subset_right (a.affinoid.bounded.subset inter_subset_left).tame fun z m => l z m.1
  choose c h using this
  have := f.to_subtype
  obtain ⟨C₀, le⟩ := Finite.exists_le c
  refine ⟨𝒰, C₀, f, fun U m => (p U m).1, k, fun Y' b => ?_⟩
  filter_upwards [eventually_all.2 fun U : 𝒰 => (finite_moves L (p U U.2).1.affinoid.bounded b).eventually_all.2 fun γ _ => h U γ] with C h Q q 𝒜 s V v γ g i z j x y
  obtain ⟨d, U, u, l⟩ := s V v
  intro g' w Θ θ t N m
  obtain ⟨N', a, b, e⟩ := h ⟨U, u⟩ γ ⟨g, subset_closure (o i), z, l j, o x, y⟩ Q q g' ⟨w, l w.2, d w.2⟩ Θ θ t N m
  exact ⟨_, a.subset (subset_inter l d), fun y => Q.mono (le ⟨U, u⟩) (b ⟨y, l y.2, d y.2⟩), e⟩

structure Fraction (𝒜 : Set (Set (Pt n))) (Ψ : Pt n → ℝ) (B Θ E : ℝ) where
  rank : ℝ
  pos : 0 < rank
  (J a b : G → Pt n → Bop K)
  proj : ∀ {g z}, g ∈ O → z ∈ ⋃₀ 𝒜 → IsProj (J g z) ∧ (J g z).rank = rank
  «on» : ∀ {g z}, g ∈ O → z ∈ ⋃₀ 𝒜 → (J g z).On Q.sitesᶜ ∧ (a g z).On Q.freeᶜ ∧ (b g z).On Q.freeᶜ
  le : ∀ {g z}, g ∈ O → z ∈ ⋃₀ 𝒜 → (a g z).lattice ≤ (J g z).lattice ∧ twist (Ψ z) (b g z).lattice ≤ (J g z).lattice
  move : ∀ {g z γ N θ t}, g ∈ O → z ∈ ⋃₀ 𝒜 → L.toG γ * g ∈ O → L.toSL γ • z ∈ ⋃₀ 𝒜 → ball 0 ≤ N → Lies Q.sites N → θ ≤ Θ → Ψ z ≤ t →
    pair Q.new N θ t (a (L.toG γ * g) (L.toSL γ • z)) (b (L.toG γ * g) (L.toSL γ • z)) ≤ pair Q.new N θ t (a g z) (b g z) + E * rank
  fill : ∀ {g z N θ t}, g ∈ O → z ∈ ⋃₀ 𝒜 → ball 0 ≤ N → θ ≤ Θ → pair Q.new N θ t (J g z) (b g z) ≤ pair Q.new N θ t (a g z) (b g z) + E * rank
  psh : ∀ {V g θ w}, V ∈ 𝒜 → g ∈ O → θ ∈ Ioc 0 Θ → IsWeight V w → (∀ z ∈ V, -B ≤ w z) → ∃ D, ∀ N : V → K.Mod Unit, IsAnalytic Q.sites D N →
    (∀ z, ball 0 ≤ N z ∧ Lies Q.sites (N z)) → ∃ ψ, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) ψ ∧
      ∀ z, |pair Q.new (N z) θ (w z) (a g z) (b g z) + w z - ψ z| ≤ E * rank

namespace Fraction
variable {L Q O} (X : Fraction L Q O 𝒜 Ψ B Θ E)
set_option linter.unusedSectionVars false

protected def cost (θ y : ℝ) (g : G) (z : Pt n) (N : K.Mod Unit) : ℝ := pair Q.new N θ (Ψ z - y) (X.a g z) (X.b g z) / X.rank

section
variable (i : g ∈ O) (j : z ∈ ⋃₀ 𝒜)
include i j

theorem auxiliary_comparison : ((1 - Q.new) * X.a g z).lattice ≤ (X.J g z).val.act Q.old := by
  rw [Problem.old, ← Bop.lattice_mul, ((X.on i j).1.commute (.sub .one (Q.on_new.mono sdiff_subset)) disjoint_compl_left).eq, Bop.lattice_mul, Bop.lattice_mul]
  exact act_mono _ (X.le i j).1

theorem columns_le (l : y ≤ 0) : ((1 - Q.new) * X.a g z).lattice ⊔ twist (Ψ z - y) (X.b g z).lattice ≤ (X.J g z).lattice :=
  sup_le ((X.auxiliary_comparison i j).trans (act_mono _ (Bop.deep_iff.1 Q.isProj.compl.deep))) ((X.le i j).2.trans' (by gcongr; linarith))

theorem cost_colength_le_depth (m : N ∈ Q.inst C θ g z) (p : 0 ≤ θ) (l : y ≤ 0) : X.cost θ y g z N ≤ θ := by
  rw [Fraction.cost, div_le_iff₀ X.pos, ← (X.proj i j).2, ← (X.proj i j).1.len p]
  exact (len_mono_left (X.columns_le i j l) _ (((X.J g z).lattice_within.trans (Q.ball_le m).within).trans (by within))).trans
    (len_mono_right _ (by simpa using (twist θ).mono (Q.ball_le m)) ((X.J g z).lattice_within.trans (by within)))

theorem cost_colength_translate_le {γ N'} (i' : L.toG γ * g ∈ O) (j' : L.toSL γ • z ∈ ⋃₀ 𝒜) (m : N ∈ Q.inst C θ (L.toG γ * g) (L.toSL γ • z)) (h : Q.Below M θ N N')
    (e : Ψ (L.toSL γ • z) = Ψ z) (p : θ ≤ Θ) (l : y ≤ 0) : X.cost θ y (L.toG γ * g) (L.toSL γ • z) N ≤ X.cost θ y g z N' + (M + E) := by
  obtain ⟨o, a, b⟩ := X.on i j
  have u := X.move (t := Ψ z - y) i j i' j' (Q.ball_le m) (Q.lies m) p (by linarith)
  have : Q.new.On Q.freeᶜ := Q.on_new.mono fun _ => And.right
  have v := h _ (X.proj i j).1 o _ (X.columns_le i j l) (by sites)
  rw [(X.proj i j).2, ← pair, ← pair] at v
  rw [Fraction.cost, Fraction.cost, e, div_le_iff₀ X.pos, add_mul, div_mul_cancel₀ _ X.pos.ne']; linarith

end

def leafColengthSetCost (Y : Set (Pt n)) (C θ y : ℝ) (z : Pt n) : Set ℝ :=
  {x | ∃ γ, L.toSL γ • z ∈ Y ∧ ∃ g ∈ O, ∃ N ∈ Q.inst C θ g (L.toSL γ • z), X.cost θ y g (L.toSL γ • z) N = x}

def sup (Y : Set (Pt n)) (C θ y : ℝ) (z : Pt n) : ℝ := sSup (X.leafColengthSetCost Y C θ y z)

theorem sup_smul (γ) : X.sup Y C θ y (L.toSL γ • z) = X.sup Y C θ y z :=
  congrArg sSup (ext fun _ => (Equiv.mulRight γ).exists_congr fun _ => by simp [mul_smul])

theorem sup_nonneg : 0 ≤ X.sup Y C θ y z := Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, e⟩ => e ▸ div_nonneg (len_nonneg ..) X.pos.le

variable (sub : Y ⊆ ⋃₀ 𝒜) (p : θ ∈ Ioc 0 Θ)
include sub p

theorem le_of_mem_leafColengthSetCost (l : y ≤ 0) : ∀ x ∈ X.leafColengthSetCost Y C θ y z, x ≤ θ := fun _ ⟨_, j, _, i, _, m, e⟩ => e ▸ X.cost_colength_le_depth i (sub j) m p.1.le l

theorem le_sup {γ} (l : y ≤ 0) (i : g ∈ O) (j : L.toSL γ • z ∈ Y) (m : N ∈ Q.inst C θ g (L.toSL γ • z)) : X.cost θ y g (L.toSL γ • z) N ≤ X.sup Y C θ y z :=
  le_csSup ⟨θ, X.le_of_mem_leafColengthSetCost sub p l⟩ ⟨γ, j, g, i, N, m, rfl⟩

variable {ℬ : Set (Set (Pt n))} (ctl : Controls L Q O ℬ Y C C₀) (le : ℬ ⊆ 𝒜) (inv : ∀ (γ : SL(n, ℚ_[ℓ])) z, Ψ (γ • z) = Ψ z) (pC : 0 ≤ C) (pE : 0 < E)
include ctl le inv pC pE

theorem sup_le (l : y ≤ 0) (q : 0 ≤ M) (h : ∀ g, ∃ γ, L.toG γ * g ∈ O ∧ L.toSL γ • z ∈ ⋃₀ ℬ ∧
    ∀ N ∈ Q.inst C₀ θ (L.toG γ * g) (L.toSL γ • z), X.cost θ y (L.toG γ * g) (L.toSL γ • z) N ≤ M) : X.sup Y C θ y z ≤ M + (Q.scale * C + E) := by
  have := Q.scale_pos
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨δ, j, g, i, N, m, rfl⟩
  obtain ⟨g, rfl⟩ := mul_left_surjective (L.toG δ) g
  obtain ⟨γ, i', ⟨V, v, j'⟩, h⟩ := h g
  obtain ⟨δ, rfl⟩ := mul_right_surjective γ δ
  simp only [map_mul, mul_smul, mul_assoc] at i j m ⊢
  obtain ⟨N', -, a, b⟩ := ctl V v δ _ i' _ j' i j _ ⟨_, j'⟩ 0 θ p.1 N m
  grw [X.cost_colength_translate_le i' ⟨V, le v, j'⟩ i (sub j) m b (inv ..) p.2 l, h _ (a ⟨_, j'⟩)]

theorem rough {H : Pt n → ℝ} (big : ⋃₀ ℬ ⊆ Y) (l : C₀ ≤ C) (w : ∀ U ∈ ℬ, IsWeight U H ∧ ∀ z ∈ U, -B ≤ H z) (fix : ∀ (γ : SL(n, ℚ_[ℓ])) z, H (γ • z) = H z)
    (int : ∀ z ∈ V, Ψ z ≤ H z) (h : ∀ g, ∃ γ, L.toG γ * g ∈ O ∧ ∃ U ∈ ℬ, ∀ᶠ z in around V, L.toSL γ • z ∈ U) :
    Rough V (fun z => X.sup Y C θ (Ψ z - H z) z + X.rank⁻¹ * H z) (Q.scale * C + 4 * E) := by
  have := mul_nonneg Q.scale_pos.le pC
  refine (Rough.of_touch (E := E) (D := Q.scale * C + 3 * E) fun x v => ?_).mono (by linarith)
  obtain e | e := (X.leafColengthSetCost Y C θ (Ψ x - H x) x).eq_empty_or_nonempty
  · obtain ⟨γ, -, U, u, a⟩ := h 1
    have s := ((w U u).1.subnorm.const_mul (inv_pos.2 X.pos).le).smul (U := {z | L.toSL γ • z ∈ U}) (L.toSL γ) fun _ => id
    simp only [fix] at s
    exact ⟨_, psh_iff.1 (HasFlatMinorants.psh (φ := (X.rank⁻¹ * H ·)) s a) E pE, by rw [sup, e, Real.sSup_empty]; linarith,
      fun z _ => by linarith [X.sup_nonneg (Y := Y) (C := C) (θ := θ) (y := Ψ z - H z) (z := z)]⟩
  obtain ⟨_, ⟨δ, j, g, i, N, m, rfl⟩, near⟩ := exists_lt_of_lt_csSup e (sub_lt_self (X.sup Y C θ (Ψ x - H x) x) pE)
  obtain ⟨g, rfl⟩ := mul_left_surjective (L.toG δ) g
  obtain ⟨γ, i', U, u, a⟩ := h g
  obtain ⟨δ, rfl⟩ := mul_right_surjective γ δ
  simp only [map_mul, mul_smul, mul_assoc] at i j m near
  have j' {z} (v : z ∈ V) : L.toSL γ • z ∈ U := subset_of_around a v
  obtain ⟨D, psh⟩ := X.psh (le u) i' p (w U u).1 (w U u).2
  obtain ⟨N', an, mem, b⟩ := ctl U u δ _ i' _ (j' v) i j _ ⟨_, j' v⟩ D θ p.1 N m
  obtain ⟨ψ, s, d⟩ := psh N' an fun z => ⟨Q.ball_le (mem z), Q.lies (mem z)⟩
  obtain ⟨ψ, rfl⟩ := Subtype.val_injective.surjective_comp_right ψ
  replace d {z} (v : z ∈ V) : |X.cost θ (Ψ z - H z) (L.toG γ * g) (L.toSL γ • z) (N' ⟨_, j' v⟩) + X.rank⁻¹ * H z - X.rank⁻¹ * ψ (L.toSL γ • z)| ≤ E := by
    have := (div_le_iff₀ X.pos).2 (d ⟨_, j' v⟩)
    rw [← abs_of_pos X.pos, ← abs_div] at this
    convert this using 2; simp only [Fraction.cost, inv, fix, sub_sub_cancel, Function.comp]; ring
  refine ⟨_, psh_iff.1 (HasFlatMinorants.psh (φ := fun z => X.rank⁻¹ * ψ (L.toSL γ • z))
    ((s.const_mul (inv_pos.2 X.pos).le).smul (U := {z | L.toSL γ • z ∈ U}) (L.toSL γ) fun _ => id) a) E pE, ?_, fun z v => ?_⟩
  · linarith [le_of_abs_le (d v), X.cost_colength_translate_le i' ⟨U, le u, j' v⟩ i (sub j) m b (inv ..) p.2 (sub_nonpos.2 (int x v))]
  · linarith [neg_le_of_abs_le (d v), X.le_sup sub p (sub_nonpos.2 (int z v)) i' (big ⟨U, u, j' v⟩) (Q.mono l (mem ⟨_, j' v⟩))]

end Fraction
end SteinbergForms.Filling.Chow
