import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.AkinProducts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Tests.Filtration Finset Filter Topology Transport Compare
open Grand.Limit (Divisors IsConvex majorant)
open Transport.Frame (rowsOf irreg Below IsSharp)
open FormsAsCovers.Shear (tw)
open Hodge (gaugeOf)

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {f : X₀.Hom X pull} {U : P → ℝ}
variable {l : Filter ι} {L : ι → Compare.Level X pull U} {Y : ι → X.Over} {F : ∀ i, (Y i).Cx (L i).H} {Q : ∀ i, Bool → (Y i).Cx (L i).H} {T : ∀ i, Rel (rowsOf <| Q i ·)} {c η : ℝ}

set_option maxHeartbeats 1000000 in
theorem regularises [l.NeBot] (ins : X.NearlyContainsPolytopes) (big : X.IsBig U) (large : ∃ c > (0 : ℝ), majorant ≤ c • U) (pos : 0 < η) (deep : Hodge.HasDeepSizeBound l (L · |>.p) F)
    (akin : Akin f l L 1 η (fun i k => rowsOf (Q i k)) T) (even : IsEvenly l L 1 (fun i k => rowsOf (Q i k)) T) (good : ∀ᶠ i : ι in l, HasVertices f (L i) ∧ IsFine ∅ ((d + 1 : ℝ) • (L i).p) (F i) ∧ ∀ k,
      IsQuotient (frame (Y i) (ample_level (L i) (Y i))) (F i) (Q i k) ∧ Below ((Y i).all.rich (L i).H) (L i).p c 1 (Q i k) (F i) ∧ (Values.kind (Y i) (L i).H (L i).D).Has (L i).p (Q i k) ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) 1, irreg (Q i k) (t • (L i).p) ≤ η) : letI p := plan d; letI l' := (𝓝[>] (0 : ℝ)).curry l
    ∃ E : ℝ → ∀ j : ℝ × ι, Bool → (Y j.2).Cx (L j.2).H, (∀ᶠ j : ℝ × ι in l', ∀ k, (Q j.2 k).obj.chi = ∑ t ∈ p.rows, p.coef t • (E t j k).obj.chi) ∧ ∀ t ∈ p.rows,
      (∀ᶠ j : ℝ × ι in l', ∀ k, Below ((Y j.2).all.rich (L j.2).H) (L j.2).p (p.cost d) 1 (E t j k) (Q j.2 k)) ∧ ∃ (N : ∀ j : ℝ × ι, Bool → (Y j.2).Mod (L j.2).H) (R : ∀ j, Rel (N j)),
        (Akin f l' (L ·.2) (p.w / 2) (p.C * 2 * η) N R ∧ IsEvenly l' (L ·.2) (p.w / 2) N R) ∧
          ∀ k, ∀ ε > 0, IsRough l' (L ·.2) (p.w / 2) ε (E t · k) ∧ ∀ᶠ j : ℝ × ι in l', Stands ((p.w / 2) • (L j.2).p) ε (E t j k) (N j k) := by
  set p := plan d; set l' := (𝓝[>] (0 : ℝ)).curry l
  have snd : Tendsto Prod.snd l' l := tendsto_snd.mono_left curry_le_prod
  obtain ⟨K, hK⟩ : ∃ K, K = p.C * (#p.steps * (cost d 2 * ((c + 1) * (3 + cost d 1)))) := ⟨_, rfl⟩
  have key : ∀ᶠ j : ℝ × ι in l', ∃ (E : Bool → (Y j.2).Cx (L j.2).H) (N : Bool → (Y j.2).Mod (L j.2).H) (R : Rel N),
      letI h := (1 - j.1)⁻¹ • (L j.2).p; letI ε := j.1 + K * gaugeOf (L j.2).p j.1 (F j.2)
      (1 - j.1)⁻¹ ∈ Set.Icc 1 2 ∧ ((sites (Y j.2) (L j.2).H).Keeps R ∧ ∃ γ, p.Follows h γ (losses (Q j.2)) (T j.2) R ∧ ∀ x ∈ Set.Icc (-1 : ℝ) (3 / 4), γ (x • (L j.2).p) ≤ .ofReal η) ∧
        ∀ k, p.Smoothed h ((Y j.2).all.rich (L j.2).H) ε (Q j.2 k) (E k) ∧ Stands (p.w • h) ε (E k) (N k) := by
    refine eventually_curry_iff.2 (mem_of_superset (Ioc_mem_nhdsGT one_half_pos) fun ζ m => ?_)
    have z : 0 < 1 - ζ := by linarith only [m.2]
    have inv := mul_inv_cancel₀ z.ne'
    have n : (1 - ζ)⁻¹ ∈ Set.Ioc 1 2 := ⟨(one_lt_inv₀ z).2 (by linarith only [m.1]), inv_le_of_inv_le₀ two_pos (by linarith only [m.2])⟩
    dsimp only [Set.mem_ofPred_eq]
    generalize (1 - ζ)⁻¹ = y at inv n ⊢
    filter_upwards [good, akin.graph, akin.const, eventually_letters p ins big large (good.mono fun _ => And.left) akin even pos n inv]
      with i ⟨_, fine, good⟩ graph keeps ⟨κ, _, τ, w, letters, small⟩
    exact exists_smoothed (ample_level (L i) (Y i)) m inv n hK fine (fun k => (good k).imp_right (.imp_right And.right)) graph ((keeps_iff (T := T i)).2 keeps) letters small
  have _a i : Nonempty ((Y i).Cx (L i).H) := ⟨F i⟩
  have _b i : Nonempty ((Y i).Mod (L i).H) := ⟨rowsOf (F i)⟩
  obtain ⟨E, key⟩ := Filter.skolem.1 key
  obtain ⟨N, key⟩ := Filter.skolem.1 key
  obtain ⟨R, key⟩ := Filter.skolem.1 key
  have old := deep
  replace deep : Hodge.HasDeepSizeBound (Y := fun j : ℝ × ι => Y j.2) (H := fun j => (L j.2).H) l' (L ·.2 |>.p) (F ·.2) := fun ε z => (deep ε z).mono fun _ => snd.eventually
  replace good := snd.eventually good
  refine ⟨fun t j k => (tw _ _ (t • (1 - j.1)⁻¹ • (L j.2).p)).obj (E j k), key.mono fun j h k => funext fun a =>
    ((h.2.2 k).1.chi a).trans (by simp [Axes.Large.chi]), fun t row => ?_⟩
  obtain ⟨t0, t1⟩ := p.rows_mem t row
  have short {y} (m : y ∈ Set.Icc 1 2) : |t * y| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg t0 (zero_le_one.trans m.1))]; linarith only [mul_le_mul_of_nonneg_left m.2 t0, t1, p.le]
  have below : ∀ᶠ j : ℝ × ι in l', ∀ k, Below ((Y j.2).all.rich (L j.2).H) (L j.2).p (p.cost d) 1 ((tw _ _ (t • (1 - j.1)⁻¹ • (L j.2).p)).obj (E j k)) (Q j.2 k) :=
    key.mono fun j h k => (h.2.2 k).1.below h.1 ((Dom.of_abs (A := (Y j.2).all.rich (L j.2).H) (ample_level (L j.2) (Y j.2)).nef (short h.1)).congr (one_smul ..) (mul_smul ..))
  refine ⟨below, _, _, akin_of_follows (ι := ℝ × ι) (l := l') (L := (L ·.2)) (Y := (Y ·.2)) (F := (F ·.2)) (Q := (Q ·.2)) (T := (T ·.2)) (N := N) (R := R) (y := fun j => (1 - j.1)⁻¹) row
    ⟨snd.eventually akin.1, snd.eventually akin.2, snd.eventually akin.3, fun _ _ _ a b c d e δ z => (akin.4 a b c d e δ z).imp fun _ h => ⟨h.1, h.2.mono fun _ => snd.eventually⟩⟩
    (fun _ _ a b δ z => (even a b δ z).imp fun _ h => ⟨h.1, h.2.mono fun _ => snd.eventually⟩) deep
    ((key.and good).mono fun j h => ⟨h.1.1, h.2.1.2.1, h.2.2.1, (h.2.2.2 · |>.2.1), h.1.2.1⟩), fun k ε ε0 => ?_⟩
  have small : ∀ᶠ j : ℝ × ι in l', j.1 + K * gaugeOf (L j.2).p j.1 (F j.2) ≤ ε := by
    obtain ⟨δ, z, lt⟩ := exists_pos_mul_lt (half_pos ε0) |K|
    refine eventually_curry_iff.2 (((old δ z).and (Ioc_mem_nhdsGT (half_pos ε0))).mono fun ζ h => h.1.mono fun i le => ?_)
    linarith only [mul_le_mul (le_abs_self K) le (gaugeOf_nonneg h.2.1.le) (abs_nonneg K), h.2.2, lt]
  have dom {j : ℝ × ι} {y} (m : y ∈ Set.Icc (1 : ℝ) 2) : Dom ((Y j.2).all.rich (L j.2).H) (p.w • y • (L j.2).p) ((p.w / 2) • (L j.2).p + t • y • (L j.2).p) ∧
      Dom ((Y j.2).all.rich (L j.2).H) (t • y • (L j.2).p) (t • y • (L j.2).p) := by
    have := p.pos; have y0 := one_pos.trans_le m.1
    exact ⟨(Dom.of_abs (A := (Y j.2).all.rich (L j.2).H) (x := p.w / 2 + t * y) (y := p.w * y) (ample_level (L j.2) (Y j.2)).nef (by grw [abs_of_pos (by positivity), t1]; nlinarith only [this, m.1])).congr,
      .refl (Divisors.smul_mem t0 ((ample_level (L j.2) (Y j.2)).smul y0).nef)⟩
  refine ⟨⟨deeply_of_below (ι := ℝ × ι) (Y := (Y ·.2)) (H := fun j => (L j.2).H) deep
    ((below.and good).mono fun j h => ⟨(ample_level (L j.2) (Y j.2)).nef, one_mul (1 : ℝ) ▸ (h.1 k).trans (h.2.2.2 k).2.1⟩), ?_, ?_⟩, ?_⟩
  · filter_upwards [key, good, below] with j h good below
    exact ⟨(good.2.2 k).2.2.1.thick_below (A := (Y j.2).all.rich (L j.2).H) (ample_level (L j.2) (Y j.2)).nef (below k), fun y m => sec_twisted ((h.2.2 k).1.kill y ((good.2.2 k).2.2.1.kill y m)) _, nofun⟩
  · filter_upwards [key, small] with j h small g i
    exact (irreg_tw ..).trans_le (((h.2.2 k).1.regular ((dom h.1).1.trans (i.add (dom h.1).2))).trans small)
  exact (key.and small).mono fun j h => ((h.1.2.2 k).2.mono (dom h.1.1).1 h.2).twist (dom h.1.1).2

end FormsAsCovers.Summit.Robustness.Exact
