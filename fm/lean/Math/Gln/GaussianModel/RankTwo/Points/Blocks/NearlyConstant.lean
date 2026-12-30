import Gln.GaussianModel.RankTwo.Points.Blocks.Main

noncomputable section
namespace RankTwoForms.Points.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory Finset Real Grid
open Weight (isLimit_ultralimit)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {δ r : ℝ} (F : Far W)

def fibreDist (V : Samp F.K F.Pt) (z z' : F.Pt) : ℝ := dist (ValuedField.red (V.kernel z)) (ValuedField.red (V.kernel z'))

theorem fibreDist_pow (Y : Rules W) (m) (j : ℕ) (z z' X) : fibreDist F (plainMember F Y m ^ j) z z' ≤
    2 * j / 2 ^ j * (dist X (ValuedField.red (F.value Y z m)) + dist X (ValuedField.red (F.value Y z' m))) := by
  obtain ⟨g, c, o⟩ := exists_copies (Fin j) Set.countable_empty Y.countable Set.countable_empty (by simp)
  have av : Avoids g _ _ := ⟨c.pairwise, o⟩
  have o z : On Y.sites (F.value Y z m) := F.on_member ..
  have : HasLim fun z => powKer g (F.value Y z m) := by unfold powKer; infer_instance
  obtain ⟨f, -, e⟩ := Samp.exists_perm ⊤ fun z => powKer g (F.value Y z m)
  rw [← av.sampledSystem_top_pow o, card_fin] at e
  grw [← dist_triangle_left]
  simpa [fibreDist, plainMember, e, av.point _ (o _)] using
    av.dist_le (ValuedField.red.on (o z)) (ValuedField.red.on (o z')) (by simp [Far.value]) (by simp [Far.value]) univ

theorem typical_steady {Y : Coordinate W} (rate : HasRate Y.toRules) : ∀ᶠ F in typicalFar W, ∀ j : ℕ, ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, |log δ| ≤ 2 * log r → ∀ t,
    (latticeMean F fun l => slopeMean F fun y => slopeMean F fun y' => slopeMean F fun x =>
      fibreDist F (plainMember F Y.toRules ((skew δ r).turn t) ^ j) (cross F l y x) (cross F l y' x)) ≤ η * (1 / 2 ^ j) ∧
    (latticeMean F fun l => slopeMean F fun y => slopeMean F fun x => slopeMean F fun x' =>
      fibreDist F (plainMember F Y.toRules ((skew δ r).mirror.turn t) ^ j) (cross F l y x) (cross F l y x')) ≤ η * (1 / 2 ^ j) := by
  filter_upwards [eventually_all.2 rate.typical] with F h j η e
  obtain ⟨ε, o, small⟩ := exists_pos_mul_lt e (4 * j)
  filter_upwards [eventually_all.2 (h · ε o), eventually_gt_atTop 0] with r h r0 δ d le t
  let D σ (l : F.I → _) (ζ ξ : F.I → ℕ) := dist (F.fibre (fun p z => Y.val (nearAt (sidedLegs σ δ r t) p z)) fun i => (basis (l i), ζ i, 0))
    (ValuedField.red (F.value Y.toRules (bif σ then cross F l ζ ξ else cross F l ξ ζ) ((sided σ δ r).turn t)))
  have key σ : (latticeMean F fun l => slopeMean F fun y => slopeMean F fun x => D σ l (bif σ then y else x) (bif σ then x else y)) ≤ ε := by
    have h := (h σ _ (sidedLegs_ratio σ t d r0) (by rwa [sidedLegs_fst σ t d])).self_of_nhds
    have s := isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
    have k := (isLimit_ultralimit F.𝒰 fun _ => .ofMeasure volume).map₂ (s.map₂ s fun _ y x => (bif σ then y else x, bif σ then x else y)) fun _ a b => (basis a, b)
    simp only [D, red_value σ]
    refine (F.le_gap (u := ((latticeMean F).prod ((slopeMean F).prod (slopeMean F))).map fun a i =>
      (basis (a.1 i), (bif σ then a.2.1 else a.2.2) i, (bif σ then a.2.2 else a.2.1) i)) (X := fun p z => Y.val (nearAt (sidedLegs σ δ r t) p z))
        ?_ (hasLim_val _) (hasLim_val _)).trans h
    cases σ
    · convert! k using 2 with i; ext f; exact (bases.congr fun B => Weight.IsFinite.comm (slopes (F.p i)) (slopes (F.p i)) fun ζ ξ => f (B, ζ, ξ) :)
    · exact k
  let w := (latticeMean F).prod ((slopeMean F).prod ((slopeMean F).prod (slopeMean F)))
  have last {x : ℝ} (l : x ≤ ε) : 2 * j / 2 ^ j * (x + x) ≤ η * (1 / 2 ^ j) := by grw [l, ← small]; apply le_of_eq; ring
  have bound σ (l) (ζ ξ ξ') : fibreDist F (plainMember F Y.toRules ((sided σ δ r).turn t) ^ j) (bif σ then cross F l ζ ξ else cross F l ξ ζ)
      (bif σ then cross F l ζ ξ' else cross F l ξ' ζ) ≤ 2 * j / 2 ^ j * (D σ l ζ ξ + D σ l ζ ξ') := fibreDist_pow ..
  have b σ {α : Type} (l ζ ξ : α → _) : Bdd fun a => D σ (l a) (ζ a) (ξ a) := .dist ..
  clear_value D
  constructor
  · refine le_trans (w.mono (fun a => bound false a.1 a.2.2.2 a.2.1 a.2.2.1) (.dist ..) (.mul (.const _) (.add (b ..) (b ..))) :) ?_
    simpa [w] using last (key false)
  · refine le_trans (w.mono (fun a => bound true a.1 a.2.1 a.2.2.1 a.2.2.2) (.dist ..) (.mul (.const _) (.add (b ..) (b ..))) :) ?_
    simpa [w] using last (key true)

end RankTwoForms.Points.Blocks
