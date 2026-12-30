import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.NarrowSections
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.LocalSection

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Factor Factor.Koszul Filter Topology MeasureTheory Set
open SteinbergRankThree (AdicField Bop)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Set Gd} {B : Set TubeGroup} {B₀ : Set LeafGroup} {Δ : Finset D'ˣ} {R : ℕ}
  {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {j j' : Cocycle σ ProductSquare (Fin 2 → Γ)} {ι κ : Type} [Fintype ι] [Fintype κ] {w v : Fin 2 → Width} {η e : Width}

structure Piece (R : ℕ) where
  set : Set Gd
  measurable : MeasurableSet set
  sparse : Sparse 2 set
  δ : D'ˣ
  Z : Set LeafGroup
  cover : Cover (reach δ (R + 1))
  thin : Thin cover.radius Z

def Piece.Over (P : Piece R) (g : LeafGroup) : Prop := ∀ u ∈ P.set, ∃ g' ∈ P.Z, shift g g' P.δ = u

theorem Piece.Over.mem {P : Piece R} {g : TubeGroup} (h : P.Over (g 0)) (s : g ∈ sheet P.set P.δ) : g 1 ∈ P.Z := by
  obtain ⟨g', z, e⟩ := h _ s
  rwa [← LeafGroup.isOpenEmbedding_groupInclusion.injective (a₁ := g') (a₂ := g 1) (by simpa [shift] using e)]

theorem exists_thin (R) {g : LeafGroup} {S} (n : S ∈ 𝓝 g) : ∃ Z ∈ 𝓝 g, Z ⊆ S ∧ IsCompact Z ∧ Thin R Z := by
  obtain ⟨U, o, x, a⟩ := exists_apart Hs₂ Γ R g
  obtain ⟨Z, z, l, c⟩ := local_compact_nhds (inter_mem n (o.mem_nhds x))
  exact ⟨Z, z, fun _ h => (l h).1, c, c.measurableSet, c.closure, fun γ g x y => a γ g (l x).2 (l y).2⟩

theorem exists_pieces (c : IsCompact V) (R) : ∃ (κ : Type) (_ : Fintype κ) (P : κ → Piece R), ⋃ k, (P k).set = V ∧ ∀ k, ∀ᶠ g in 𝓝 1, (P k).Over g := by
  have ex (u : Gd) : ∃ O ∈ 𝓝 u, ∃ P : Piece R, P.set = V ∩ O ∧ ∀ᶠ g in 𝓝 1, P.Over g := by
    obtain ⟨δ, g, e⟩ := exists_mul_groupInclusion_eq u⁻¹
    obtain ⟨C⟩ : Nonempty (Cover (reach δ⁻¹ (R + 1))) := inferInstance
    obtain ⟨Z, z, -, -, t⟩ := exists_thin C.radius (g := g) univ_mem
    obtain ⟨A, a, O, o, h⟩ := mem_nhds_prod_iff.1 (Continuous.tendsto' (f := fun p : LeafGroup × Gd => toTranslationGroup δ⁻¹ * LeafGroup.toTranslationGroup p.1 * p.2⁻¹) (by fun_prop) (1, u) _
      (by simp [← e]) (LeafGroup.isOpenEmbedding_groupInclusion.image_mem_nhds.2 z))
    obtain ⟨S, n, s⟩ := (eventually_sparse 2).exists_mem_of_smallSets
    obtain ⟨O', l, open', x⟩ := mem_nhds_iff.1 (inter_mem o (Continuous.tendsto' (f := fun v => u⁻¹ * v * 1) (by fun_prop) u _ (by simp) n))
    refine ⟨O', open'.mem_nhds x, ⟨_, c.measurableSet.inter open'.measurableSet, (s.translate u⁻¹ 1).mono le_rfl fun _ h => (l h.2).2, δ⁻¹, Z, C, t⟩, rfl,
      mem_of_superset a fun g a v b => ?_⟩
    obtain ⟨g', z, e⟩ := h (mk_mem_prod a (l b.2).1)
    exact ⟨g', z, by simp [shift, e, mul_assoc]⟩
  choose O o P e h using ex
  obtain ⟨t, -, l⟩ := c.elim_nhds_subcover O fun u _ => o u
  exact ⟨t, inferInstance, (P ·), by simpa [e, ← inter_iUnion, iUnion_subtype] using l, (h ·)⟩

theorem same_add (a : 0 ≤ w) (b : 0 ≤ v) : (canonical₂ (σ := σ) (w + v)).Same (canonical₂ w * canonical₂ v) := by
  simp only [canonical₂, ← Cocycle.pi_mul]; exact .pi fun k => canonical_add (a k) (b k)

theorem tubes_congr (h : j.Same j') : tubes L j V = tubes L j' V := by simp only [tubes, Label.act_congr (h _)]

theorem locals_congr (h : j.Same j') : locals L B R j = locals L B R j' := by simp only [locals, Label.act_congr (h _)]

theorem nonneg_second (q : e.Pos) : 0 ≤ ![0, peakDeg m • e] := Fin.forall_fin_two.2 ⟨le_rfl, nsmul_nonneg (fun j => (q j).le) _⟩

theorem exists_locals (T : IsTube R V B Δ) (win : B ⊆ L.window) {P : κ → Piece R} (cover : ⋃ k, (P k).set = V) (b : Thin 1 B₀) (one : 1 ∈ B₀)
    (lies : ∀ g ∈ B₀, ∀ k, (P k).Over g) (sub : ∀ k, strip B₀ (P k).set (P k).δ ⊆ L.window) {c : ι → Hs₂} (s : ∀ j, Spaced (c · j)) (p : η.Pos)
    (l : ∀ j, peakDeg m * (7 * η j) ≤ w 0 j) (o : 0 ≤ w) (q : e.Pos) {G : ι → L.Fun} (h : ∀ x, G x ∈ L.sections (canonical₂ (w + ![0, peakDeg m • e])))
    (z : ∀ k x, L.only (strip B₀ (P k).set (P k).δ) (G x) ∈
      box L.toCuts (· 1) (unitMat (P k).δ • c x) fun j => (2 + (Fintype.card ι - 1) * 3 : ℕ) * η j) (u : ℤ) :
    ∃ φ : (Σ k, (P k).cover.peaks) → L.Fun, (∀ a, φ a ∈ locals L B R (canonical₂ w) ∧ L.only univ (φ a) = φ a) ∧
      ∀ x, ∃ ψ ∈ locals L B R (canonical₂ (w + ![0, peakDeg m • e])), L.only univ ψ = ψ ∧
        ψ ∈ Edge.ker ⟨.inr (1, c x), 0⟩ L.toCuts (((fun g => (LeafGroup.toTranslationGroup g)⁻¹) '' B₀) ×ˢ Iic η) ∧
          L.only B (G x - ∑ a : Σ k, (P k).cover.peaks, theta L (P a.1).Z a.2 e (φ a) - ψ) ∈ smalls L.toCuts R u 1 := by
  obtain ⟨Y, M, loc, sum⟩ := T.exists_partition win (fun k => (P k).measurable) (fun k => (P k).sparse) cover
  choose Φ tube Ψ tube' small fits using fun k => exists_solution b (P k).measurable s p l (P k).cover (P k).thin q (fun g x => (lies _ x.1 k).mem x.2)
    (G := G) (fun x => let ⟨t, l⟩ := Label.exists_le_of_mem (h x) (isMetric₂ _) (keeps₂ _)
      ⟨_, (Poly.size t).mul (poly₂ _), l.trans (mul_one _).ge⟩) (z k) u
  refine ⟨fun a => L.only (Y a.1) (∑ ε ∈ Δ, Φ a.1 a.2 ε), fun a => ⟨loc _ _ _ (tube _ _), only_univ_cut (M _) _⟩, fun x => ?_⟩
  have t (k) := sub_mem (sub_mem (only_mem_tubes (P k).measurable (h x)) (sum_mem (t := .univ) fun (a : (P k).cover.peaks) _ =>
    (tubes_congr (same_add o (nonneg_second q))).ge (form_mem_tubes (isForm_theta (P k).thin q a) (P k).measurable (tube k a)))) (tube' k)
  refine ⟨_, sum_mem (t := .univ) fun k _ => loc _ _ _ (t k), by rw [map_sum]; simp only [only_univ_cut (M _)], sum_mem fun k _ => ?_, ?_⟩
  · have := sum_mem (t := Δ) fun ε _ => mem_edgeKer (c := c x) (η := η) (P k).measurable b.1 (fun u h => (lies 1 one k u h).imp fun _ h => h.2) (t k) (sub k)
      (by simpa only [Pi.sub_apply, Finset.sum_apply, map_sub, only_only (measurable_strip b.1 (P k).measurable _) (measurable_sheet (P k).measurable _),
        inter_eq_left.2 (show strip B₀ _ _ ⊆ sheet _ _ from inter_subset_right)] using fits k x) ε
    refine Edge.mem_ker.2 fun δ τ Z z h => ?_
    rw [only_only z (M k)]; exact Edge.mem_ker.1 this δ τ _ (z.inter (M k)) fun g x => h g x.1
  have A : L.Bdd (R + 1) u (L.only B (∑ k, L.only (Y k) (∑ ε ∈ Δ, Ψ k ε))) :=
    have cut (Z) {s} (h : s ∈ L.ball (R + 1) u) : L.only Z s ∈ L.ball (R + 1) u := by
      simpa [coe_only] using Jets.Bdd.mul_left (u := 0) h (L.off_cut Z) (by simpa using L.norm_cut Z)
    cut _ (sum_mem fun k _ => cut _ (sum_mem fun ε d => small k ε ((T.meets ε d).mono R.le_succ)))
  choose f F using (L.only B (∑ k, L.only (Y k) (∑ ε ∈ Δ, Ψ k ε))).exists_bdd
  refine mem_of_eq_of_mem ?_ (mem_smalls ⟨only_univ_cut T.1 _, ⊥, leOver_stair (b := fun r => if r ≤ R then u else f (r + 1)) fun r => by
    split_ifs; exacts [A.mono (by omega) le_rfl, F _]⟩ (isMetric_stair _).1 (.const one_pos)
    (.of_forall fun _ _ _ _ r => by simp [stair, SteinbergRankThree.Lam.level_le.2 r]))
  rw [map_sub, map_sub, ← sum (G x), ← map_sub, ← map_sub]; congr 1
  simp only [Fintype.sum_sigma, ← ((isForm_theta (Piece.thin _) q _).commute_only (M _)).swap_apply, Pi.sub_apply, Finset.sum_apply, map_sum, map_sub,
    Finset.sum_sub_distrib, Finset.sum_comm (s := Δ), sub_sub_cancel]

end SteinbergForms.Lam.Tube
