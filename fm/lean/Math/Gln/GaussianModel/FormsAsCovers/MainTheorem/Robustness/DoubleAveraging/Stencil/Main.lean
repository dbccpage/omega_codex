import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.FactorSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.SheafApproximation

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (consts moveHom)
open Grand.Variety (ev od late)
open scoped ENNReal FormsAsCovers.Blur.True

set_option maxHeartbeats 800000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M)
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

local notation "𝕊" => Q.square mem

abbrev onSide (y : Bool) : M.X.Lim →ₒ (𝕊).R := (𝕊).side y

theorem eventually_splits {𝔞} (sub : 𝔞 ⊆ (sections M.X.Lim).all) (count : 𝔞.Countable) : ∀ᶠ 𝓢 in (𝕊).graded.large, ∀ ⦃ν τ Φ⦄, IsDirect Q mem false ν τ 𝓢 Φ →
    ∃ μ : ScaledLengthModel M.X, Splits (onSide Q mem true) (onSide Q mem false) 𝓢 Φ μ 𝔞 ∧ μ.ν = ν ∧ μ.τ = τ := by
  have moved (J) : Prod.map id (moveHom J) '' 𝔞 ⊆ (sections M.X.Lim).all := image_subset_iff.2 fun p m =>
    Image.move_mem (R := M.X.Lim) J (show p.2 ∈ sec M.X.Lim p.1 from sub m)
  have has (y) {𝔟} (sub : 𝔟 ⊆ (sections M.X.Lim).all) (count : 𝔟.Countable) : ∀ᶠ 𝓢 in (𝕊).graded.large, onto Q mem y 𝔟 ⊆ 𝓢.all :=
    Graded.eventually_subset (image_subset_iff.2 fun _ m => Fixed.side_mem Q mem y (sub m)) (count.image _)
  have le := Graded.closure_le.2 (moved sectionSiteEmbedding)
  filter_upwards [has true (moved even) (count.image _), has false (Graded.le_iff.1 le) (Graded.countable_closure (count.image _))] with 𝓢 fst snd ν τ Φ h
  obtain ⟨π, is, eq⟩ := h.exists_model le snd
  obtain ⟨π', is, same⟩ := is.extend sub count
  have all := subset_union_right.trans (subset_generatedRing (F := (Graded.closure (Prod.map id (moveHom sectionSiteEmbedding) '' 𝔞)).all ∪ 𝔞))
  refine ⟨⟨is, fun _ => const_mem_generatedRing⟩, ⟨h.isRep, all, fun {D s} m => ?_, fun {D s} m => ?_⟩, rfl, rfl⟩
  · have k := fst ⟨_, ⟨_, m, rfl⟩, rfl⟩
    exact ⟨k, fun E => h.other (s := ev s) (Graded.mem_sub k E) (sub_zero _)⟩
  have k := Graded.subset_closure (mem_image_of_mem (Prod.map id (moveHom sectionSiteEmbedding)) m)
  refine ⟨snd ⟨_, k, rfl⟩, fun (t, T) => ?_⟩
  rw [Prod.mk_sub_mk, sub_zero]
  exact (eq (T - D) T t _ (Graded.mem_sub k T)).trans (congrArg Subtype.val ((same _ _ _ (Graded.mem_sub k T)).symm.trans
    (Layer.model_move is (fun _ => const_mem_generatedRing) sectionSiteEmbedding (Graded.mem_sub (all m) T))))

open Fixed in
theorem exists_eqns (ratios : (𝕊).HasRatios) (U) {B : ℚ} (pB : 0 ≤ B) (𝓔 : Finset (ℚ × ℚ)) (le : ∀ D ∈ 𝓔, D.1 ≤ B) {Δ} (pos : 0 < Δ) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ℕ), ∀ ε > 0, ∃ (D : ι → ℚ × ℚ) (q c : ι → Fin (k + 1) → M.X.Lim),
      (∀ i, 0 ≤ D i ∧ ∀ l, IsDeterminedUpToDegree B (D i).1 ε (q i l) ∧ c i l ∈ (sections M.X.Lim).sec (D i).2) ∧ ∀ E ∈ 𝓔, letI I := mult 𝕊 ((𝕊).eqs (𝕊).graded U) E
        letI I' := mult 𝕊 (range fun i => (D i, eqn (onSide Q mem true) (onSide Q mem false) (q i) (c i))) E; (𝕊).G I I' + (𝕊).G I' I < Δ := by
  let S := 𝕊
  let 𝔞 : Set ((Fin 2 → ℚ) × UltraPower Q.F late) := {p | (p.2 ∈ Q.tower.𝒜 (real p.1) ∧ p.2 ∈ Q.pair.poly ∧ Q.pair.Nearly U 1 0 p.2) ∧ 0 ≤ p.1 ∧ p.1 0 ≤ B}
  have tight : IsTight Q.tower 𝔞 := ⟨fun m => m.1.1, fun c m => ⟨⟨by simpa only [zero_add] using Q.tower.mul_mem (Q.tower.const_mem c) m.1.1,
    Q.pair.poly.mul_mem (Q.const_mem c).2 m.1.2.1, m.1.2.2.mul_left (Q.const_mem c).2⟩, m.2⟩, fun m =>
      ((Steady.jump_mem Q.tower fun _ => m.1.1).and ((fastSubsequence_poly m.1.2.1).and (Steady.nearly_fastSubsequence Q.pair m.1.2.2))).mono fun _ h => ⟨h, m.2⟩⟩
  obtain ⟨ι, _, k, h⟩ := exists_settled (isProd Q mem) (hasNicePads ratios) tight pB (fun _ => And.right)
    (𝓔.image fun D => ![D.1, D.2]) pos
  refine ⟨ι, ‹_›, k, fun ε p => ?_⟩
  obtain ⟨E, q, c, good, near⟩ := h ε p
  refine ⟨fun i => (E i 0, E i 1), q, c, fun i => ⟨⟨(good i).1 0, (good i).1 1⟩, (good i).2⟩, fun D m => ?_⟩
  have deg (D : ℚ × ℚ) : HodgeSquare.deg (realDeg D) = real ![D.1, D.2] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have im (f) (E : ℚ × ℚ) : S.im f (realDeg (D - E)) = Q.tower.im f (real (![D.1, D.2] - ![E.1, E.2])) := congrArg (Q.tower.im f) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have a : mult S (range fun i => ((E i 0, E i 1), eqn (onSide Q mem true) (onSide Q mem false) (q i) (c i))) D =
      multiples Q.tower (fun i => (E i, eqn (X := M.X) (UltraPower.map late Q.y) (UltraPower.map late Q.x) (q i) (c i))) ![D.1, D.2] :=
    iSup_range.trans (iSup_congr fun i => (im _ _).trans (by rw [pair_eq (E i)]; rfl))
  have b : mult S (S.eqs S.graded U) D = multiples Q.tower (Subtype.val : 𝔞 → _) ![D.1, D.2] := by
    refine le_antisymm (iSup₂_le fun p x => ?_) (iSup_le fun p => le_iSup₂_of_le ((p.1.1 0, p.1.1 1), p.1.2)
      ⟨⟨(congrArg (p.1.2 ∈ Q.tower.𝒜 ·) ((deg (p.1.1 0, p.1.1 1)).trans (congrArg _ (pair_eq _)))).mpr p.2.1.1, p.2.1.2.1⟩, p.2.1.2.2⟩ ((im _ _).trans (by rw [pair_eq p.1.1])).ge)
    by_cases! neg : ∃ y, first y p.1 < 0
    · rintro _ ⟨ξ, -, rfl⟩
      exact Set.mem_of_eq_of_mem ((congrArg (· • ξ) (Models.graded_eq_zero (Q := Q) (mem := mem) x.1 neg.choose_spec)).trans (zero_smul ..)) (zero_mem _)
    refine (im _ _).trans_le ?_
    obtain l | l := le_or_gt p.1.1 B
    · exact le_iSup (fun p : 𝔞 => Q.tower.im p.1.2 (real (![D.1, D.2] - p.1.1)))
        ⟨(![p.1.1, p.1.2], p.2), ⟨Models.graded_mem (Q := Q) (mem := mem) x.1, x.1.2, x.2⟩, Fin.forall_fin_two.2 ⟨neg true, neg false⟩, l⟩
    exact Submodule.map_le_iff_le_comap.2 ((Q.tower.Γ_eq_bot fun h => (Rat.cast_pos.1 (h 0)).not_ge (sub_nonpos.2 ((le D m).trans l.le))).trans_le bot_le)
  exact (congrArg₂ (fun x y : Submodule S.Λ S.Amb => S.G x y + S.G y x) b a).trans_lt (near _ (Finset.mem_image_of_mem _ m))

theorem eqn_mem {κ : Type} [Fintype κ] {D : ℚ × ℚ} {q c : κ → M.X.Lim} (a : ∀ l, q l ∈ (sections _).sec D.1) (b : ∀ l, c l ∈ (sections _).sec D.2) :
    eqn (onSide Q mem true) (onSide Q mem false) q c ∈ (𝕊).graded.sec D := sum_mem fun l _ =>
  (congrArg (_ ∈ (𝕊).graded.sec ·) (show both true D.1 0 + both false D.2 0 = D from Prod.ext (add_zero _) (zero_add _))).mp
    ((𝕊).graded.mul_mem (Fixed.side_mem Q mem true (Image.move_mem even (a l))) (Fixed.side_mem Q mem false (Image.move_mem tripleEvenEmbedding (b l))))

theorem _root_.FormsAsCovers.Summit.Robustness.Second.hasStencils (c : Blur.ModuleRanks.Setup L n) : HasNearSpanningEquations c := by
  intro U 𝓓 T _ pT Δ pΔ ε pε
  obtain ⟨B, pB, top⟩ := ((eventually_ge_atTop 0).and (𝓓.eventually_all.2 fun t _ => eventually_ge_atTop t)).exists
  obtain ⟨ι, _, k, h⟩ := exists_eqns c.Q c.mem c.ratios U pB (𝓓.image (·, T)) (Finset.forall_mem_image.2 top) pΔ
  obtain ⟨ν, pν, one, small⟩ : ∃ ν > (0 : ℝ), ν ≤ 1 ∧ ν * B ^ (2 * frank n - 2) < 1 :=
    ((eventually_le_nhds one_pos).and (((continuous_mul_const _).tendsto 0).eventually_lt_const (by simp))).exists_gt
  obtain ⟨e, pe, tiny⟩ := exists_pos_mul_lt pε (𝓓.card * 12 / ν * Fintype.card ι * Fintype.card (Fin (k + 1)))
  obtain ⟨D, q, z, good, near⟩ := h e pe
  obtain ⟨μ, all, rfl, rfl⟩ := exists_of_eventually_largeModelsFilter (X := c.M.X) (τ' := B) ((eventually_all.2 fun r => eventually_all.2 fun l =>
    (roomy_mem ((good r).2 l).1.1).and ((good r).2 l).1.2).filter_mono inf_le_left) le_rfl pν pB small
  obtain ⟨F, sub, finite, tgt, N, key⟩ := exists_alphabet T (onSide c.Q c.mem true) (onSide c.Q c.mem false) (μ := μ) (q := q) (c := z) (good · |>.1)
    (fun r l => sub_zero (D r).1 ▸ (all r l).1 (sub_zero _)) top (fun r l => ((good r).2 l).2) pe.le fun t m r l => (all r l).2 one t (top t m) (top t m)
  refine ⟨range fun r => (D r, eqn (onSide c.Q c.mem true) (onSide c.Q c.mem false) (q r) (z r)),
    ⟨finite_range _, ?_⟩, fun t m => have l := (near _ (Finset.mem_image_of_mem _ m)).le; ⟨le_self_add.trans l, le_add_self.trans l⟩, F, sub, finite, fun p m => tgt p m ▸ pT, N,
    (eventually_ge_atTop T).mono fun τ l Λ Ω _ _ k G M B C ν δ fin fits pδ alike => ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨eqn_mem c.Q c.mem (fun l => ((good r).2 l).1.1) fun l => ((good r).2 l).2, (good r).1.1, ?_⟩
    dsimp only; rw [eqn_even]; exact off_of (by simp [Layer.spare]) _
  obtain ⟨𝔞, sub, count, key⟩ := key fin fits pδ alike
  filter_upwards [eventually_splits c.Q c.mem sub count] with 𝓢 h Φ direct u pu σ taut
  obtain ⟨μ₁, splits, same, rfl⟩ := h direct
  exact (key splits same l u pu σ taut).trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right tiny.le
    (Finset.sum_nonneg fun j _ => len_nonneg fin (fits j).gen (fits j).rel)) _) direct.comes.pos.le)

end FormsAsCovers.Summit.Robustness.Second.Stencils
