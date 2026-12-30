import Gln.GaussianModel.Varieties.Rounding.WholeObjectWeight
import Gln.GaussianModel.Varieties.Rounding.TelescopingInequality

noncomputable section
set_option maxHeartbeats 800000
namespace GaussianVarieties.Round.Angles
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing GaussianVarieties.Round.Graded
variable {r w n : ℕ} [NeZero r] {R : Type} [Ring R] [BigLength R] {s : Scale r} {B : Graded r} {π : CatCenter B.Space} {X Y Z : B.Space → (toric r).Mod R} {θ : ℝ}

theorem exists_core (σ : Angles n R s) (E : Whole (wide n) π X) (atom : σ.meas (X B.unit) {θ} = 0) :
    ∃ F : Whole (wide n) π fun V => σ.hi θ (X V), Commutes E F fun _ => σ.hiπ θ _ := by
  simpa only [Category.id_comp] using σ.cut (E := E) (β := θ) (i := fun V => σ.loι θ (X V)) (fun _ => 𝟙 _) (fun f => ⟨E.map f, by rw [(T _).map_id, (T _).map_id, Category.id_comp, Category.comp_id]⟩) atom
    (fun V => by rw [Category.id_comp]; exact σ.isTri ..) (fun _ => σ.below_lo ..) (by linarith)

variable [Algebra ℚ R] (σ : Angles (w + r + 2) R s) {φ : Weight (B.Window w)} {A : ℝ} {f : ∀ V, X V ⟶ Y V} {g : ∀ V, Y V ⟶ Z V}

omit [Algebra ℚ R] in
theorem commutes_hi {E : Whole (wide (w + r + 2)) π X} {F : Whole _ π Y} {E' F'} (h : Commutes E F f) (a : Commutes E E' fun V => σ.hiπ θ (X V)) (b : Commutes F F' fun V => σ.hiπ θ (Y V)) :
    Commutes E' F' fun V => σ.hiMap θ (f V) := fun u => σ.cancel_right (σ.isTri θ _) (σ.below_lo ..) (σ.above_hi ..) (by linarith) <| by
  rw [← reassoc_of% (a u), ← Functor.map_comp, ← Functor.map_comp_assoc, σ.π_hiMap, σ.π_hiMap, Functor.map_comp, Functor.map_comp_assoc, reassoc_of% (h u), b u]

theorem step (adds : Adds φ) (A0 : 0 ≤ A) (le : ∀ {α X}, σ.Inside α X → ∀ E : Whole (wide (w + r + 2)) π X, |φ (E.ranks s α)| ≤ A * σ.mass (X B.unit))
    (mem : θ ∈ Set.Ioo (-0.4) (-0.3)) (t : ∀ V, IsTri (f V) (g V)) (x : ∀ V, σ.below 0.1 (X V)) (z : ∀ V, σ.below 0.1 (Z V)) {E : Whole (wide (w + r + 2)) π _} {F G}
    (a : Commutes E F fun V => σ.hiMap θ (f V)) (b : Commutes F G fun V => σ.hiMap θ (g V)) : |φ (F.ranks s 0) - φ (E.ranks s 0) - φ (G.ranks s 0)| ≤
      3 * A * (5 * error σ.toStability θ (Z B.unit) + potential σ.toStability θ (Y B.unit) - potential σ.toStability θ (X B.unit)) := by
  obtain ⟨m, m'⟩ := mem
  have := Real.pi_gt_d2; have := Real.pi_lt_d2
  have bE (V) := (x V).between_hi θ; have bF (V) := ((t V).isExt.below₂ (x V) (z V)).between_hi θ; have bG (V) := (z V).between_hi θ
  choose C j c using fun V => IsTri.cone (σ.hiMap θ (f V))
  choose L y q cut fac using fun V => (cone_hi σ.toStability θ (t V) (c V)).1
  obtain ⟨β, ⟨l, l'⟩, atom⟩ := exists_no_atom σ.toStability (C B.unit) (a := -1.7) (b := -1.6) (by norm_num)
  choose I i tI using fun V => IsTri.cocone (j V ≫ σ.hiπ β _)
  choose e _ o ei _ using fun V => (c V).octahedral_cocone (σ.isTri β _) (tI V)
  choose k tK using fun V => (o V).inv
  choose d hd using fun V => (σ.isCut β (C V)).desc (bG V).1.mono (q V)
  choose N u tN using fun V => IsTri.cocone (d V)
  choose _ _ oN _ using fun V => (σ.isTri β _).octahedral_cocone (tN V) (hd V ▸ (cut V).1)
  have bI (V) : σ.Between θ 0.1 (I V) := ⟨(tI V).isExt.above₁ (bF V).1 (σ.above_hi ..), (o V).isExt.below₂ (bE V).2 (σ.below_lo ..).mono⟩
  have bQ (V) := ((c V).isExt.below₃ (bE V).2 (bF V).2).between_hi β
  have bK (V) : σ.Between θ 1.6 _ := ⟨(tK V).isExt.above₁ (bE V).1 (bI V).1, (σ.below_lo ..).shift (-1)⟩
  have bN (V) : σ.Between β θ (N V) := ⟨(tN V).isExt.above₁ (bQ V).1 (bG V).1, (oN V).isExt.below₃ (σ.below_lo ..) (cut V).2⟩
  obtain ⟨Q, cQ⟩ := σ.cut (E := F) j (fun u => ((c _).map (T _)).map_cone ((c _).map (T _)) _ _ (a u).symm) atom tI (bI ·|>.2) (by linarith)
  obtain ⟨J, cJ⟩ := σ.fibre cQ tI (bI ·|>.2) (bQ ·|>.1) (by linarith)
  have ce : Commutes E J e := fun u => σ.cancel_left (tI _) (bE _).2 (bQ _).1 (by linarith) <| by
    rw [Category.assoc, Category.assoc, cJ u, ← Functor.map_comp, ← Functor.map_comp_assoc, ei, ei, a u]
  have cd : Commutes Q G d := fun u => σ.cancel_right (tI _) (bI _).2 (bG _).1 (by linarith) <| by
    rw [← reassoc_of% (cQ u), ← Functor.map_comp, ← Functor.map_comp_assoc, Category.assoc, Category.assoc, hd, hd, fac, fac, b u]
  obtain ⟨K, cK⟩ := σ.fibre ce tK (bK ·|>.2) (bI ·|>.1) (by linarith)
  obtain ⟨S, cS⟩ := σ.fibre cd tN (bN ·|>.2) (bG ·|>.1) (by linarith)
  have up (α : ℝ) (l : 0.4 ≤ α ∧ α ≤ 0.8) : |φ (E.ranks s α) - φ (J.ranks s α)| ≤ A * σ.mass (σ.lo β (C B.unit)) := by
    rw [(inside bK).add (inside bI) cK ce tK adds, add_sub_cancel_right, ← σ.mass_shift _ (-1)]; exact le (inside bK) K
  have down (α : ℝ) (l : -0.8 ≤ α ∧ α ≤ -0.4) : |φ (F.ranks s α) - φ (J.ranks s α) - φ (G.ranks s α)| ≤ A * σ.mass (N B.unit) := by
    rw [(inside bI).add (inside bQ) cJ cQ tI adds, (inside bN).add (inside bG) cS cd tN adds, add_sub_cancel_left, add_sub_cancel_right]; exact le (inside bN) S
  have wave (δ : ℝ) (l : -0.4 ≤ δ ∧ δ ≤ 0.4) {X} (h : ∀ V, σ.Between θ 0.1 (X V)) (E : Whole (wide (w + r + 2)) π X) :
      φ (E.ranks s 0) = 2 * Real.cos δ * φ (E.ranks s δ) - φ (E.ranks s (δ + δ)) := by
    rw [← (inside h).add_ranks_eq_two_mul_cos_mul (δ := δ) (abs_le.2 ⟨by linarith, by linarith⟩) (inside h) (inside h) E adds, sub_self, add_sub_cancel_right]
  have three (δ) {x y e : ℝ} (a : |x| ≤ e) (b : |y| ≤ e) : |2 * Real.cos δ * x - y| ≤ 3 * e := by
    grw [abs_sub, abs_mul, abs_mul, Real.abs_cos_le_one, a, b, abs_two]; linarith only
  have h₁ := three 0.4 (up 0.4 (by norm_num)) (up (0.4 + 0.4) (by norm_num)); have h₂ := three (-0.4) (down (-0.4) (by norm_num)) (down (-0.4 + -0.4) (by norm_num))
  grw [← (cone_hi σ.toStability θ (t _) (c _)).2, σ.mass_iso (cut _).cuts.loIso, σ.mass_cuts ⟨(oN _).isExt, σ.below_lo .., (bN _).1⟩]
  refine le_of_eq_of_le (congrArg abs ?_) (((abs_sub ..).trans (add_le_add h₂ h₁)).trans_eq (by ring))
  linear_combination wave (-0.4) (by norm_num) bF F - wave (-0.4) (by norm_num) bI J - wave (-0.4) (by norm_num) bG G - wave 0.4 (by norm_num) bE E + wave 0.4 (by norm_num) bI J

end GaussianVarieties.Round.Angles
