import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.DegreeClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Volume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.BaseCoordinates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.PairFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near

open Grand Grand.Limit Filter Topology Finset Main
open Twin (π)

section

variable {P ι : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {l : Filter ι} {C c : ℝ} {u u' : ι → P → ℝ} {v v' : Fin 4 → ℝ} {A B : P → ℝ}

def IsPlus (A : P → ℝ) : Prop := IsConvex A ∧ 0 ≤ A

theorem IsPlus.add (h : IsPlus A) (k : IsPlus B) : IsPlus (A + B) := ⟨Divisors.add_mem h.1 k.1, add_nonneg h.2 k.2⟩

theorem IsPlus.smul (h : IsPlus A) (p : 0 ≤ c) : IsPlus (c • A) := ⟨Divisors.smul_mem p h.1, smul_nonneg p h.2⟩

theorem IsPlus.pull {Q : Type} [Divisors Q] {σ : Q → P} (h : IsPlus A) (k : Exact.Pulls σ) : IsPlus (A ∘ σ) := ⟨k h.1, fun _ => h.2 _⟩

theorem isPlus_point (h : A ∈ units P) : IsPlus (A ⊔ 0) := ⟨Divisors.sup_mem (Divisors.unit_mem h) (Divisors.unit_mem (zero_mem _)), le_sup_right⟩

theorem isPlus_majorant : IsPlus (majorant : P → ℝ) := ⟨Divisors.majorant_mem, (majorant_pos · |>.le)⟩

theorem exists_majorant (h : IsConvex A) : ∃ c ≥ (0 : ℝ), |A| ≤ c • majorant :=
  let ⟨c, l⟩ := Divisors.exists_le h; ⟨|c|, abs_nonneg c, fun p => (l p).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (majorant_pos p).le)⟩

variable (X) in
theorem isBig_majorant : X.IsBig majorant := ⟨isPlus_majorant.1, isPlus_majorant.2, let ⟨_, p, l⟩ := exists_majorant X.isConvex_first
  pos_of_mul_pos_right (X.vol_first.trans_le ((vol_le_of_pseudo (.of_nonneg (sub_nonneg.2 (le_sup_left.trans l))) X.isConvex_first (isPlus_majorant.smul p).1).trans_eq
    (X.vol_smul isPlus_majorant.1 p))) (by positivity)⟩

variable (X) in
theorem exists_pseudo : ∃ K > (0 : ℝ), ∀ {W Q}, X.IsBig W → IsPlus Q → X.Effective (W - Q) → X.Pseudo (K • W - Q) := by
  obtain ⟨δ, (p : 0 < δ), lt⟩ := ((eventually_mem_nhdsWithin (s := .Ioi (0 : ℝ))).and (nhdsWithin_le_nhds
    ((Continuous.tendsto (f := fun δ : ℝ => (1 + δ) ^ d) (by fun_prop) 0).eventually_lt_const (u := 2) (by simp)))).exists
  refine ⟨(d + 1) * δ⁻¹, by positivity, fun {W Q} big q eff t U z u => ?_⟩
  have w {c : ℝ} (p : 0 ≤ c := by positivity) := (IsPlus.smul ⟨big.1, big.2⟩ p).1
  have l := Model.Effective.vol_le (B := ((1 + δ) * δ⁻¹) • W) (eff.mono (le_of_eq (by rw [add_mul, mul_inv_cancel₀ p.ne']; module))) (Divisors.add_mem q.1 (w (c := δ⁻¹))) w
  refine (Model.Effective.of_vol (q.smul z.le).1 (Divisors.unit_mem (zero_mem _)) (w (c := t * δ⁻¹)) ?_).mono (le_add_of_le_of_nonneg (le_of_eq ?_) u.2)
  · have := big.pos
    grw [sup_of_le_left (q.smul z.le).2, zero_add, X.vol_smul big.1 (by positivity), mul_smul, ← smul_add, X.vol_smul (Divisors.add_mem q.1 w) z.le, l, X.vol_smul big.1 (by positivity),
      mul_pow, mul_pow]
    linarith [mul_lt_mul_of_pos_right lt (show 0 < t ^ d * δ⁻¹ ^ d * X.vol W by positivity)]
  rw [sub_zero, posPart_eq_self.2 (q.smul z.le).2]; module

def Sizes.O (S : Sizes X l e C) (u : ι → P → ℝ) (v : Fin 4 → ℝ) : Prop := ∀ᶠ c : ℝ in atTop, S.AsymptoticallyLe u (c • v)

namespace Sizes

variable {S : Sizes X l e C}

theorem self {i} (p : 0 ≤ v) (one : v i = 1) : S.O (S.D i) v := (eventually_ge_atTop 1).mono fun c l =>
  (S.le_self i).mono (update_le_iff.2 ⟨by simpa [one], fun j _ => mul_nonneg (zero_le_one.trans l) (p j)⟩)

theorem O.add (h : S.O u v) (k : S.O u' v) : S.O (fun n => u n + u' n) v :=
  ((tendsto_id.atTop_div_const two_pos).eventually (h.and k)).mono fun c k => (k.1.add k.2).mono (le_of_eq (by dsimp; module))

theorem O.of_pseudo (h : S.O u v) (k : ∀ᶠ n in l, X.Pseudo (u n - u' n)) : S.O u' v := Eventually.mono h fun _ h => h.of_pseudo k

theorem O.of_le (h : S.O u v) (k : ∀ᶠ n in l, u' n ≤ u n) : S.O u' v := Eventually.mono h fun _ h => h.of_le k

theorem O.smul (h : S.O u v) (p : 0 < c) : S.O (c • u ·) v :=
  ((tendsto_id.atTop_div_const p).eventually h).mono fun _ k => (k.smul p.le).mono (le_of_eq (by rw [smul_smul, mul_div_cancel₀ _ p.ne']; rfl))

end Sizes

end

namespace Top

structure Scales where
  (N N' w : ℝ)
  pos : 0 < N ∧ 0 < N' ∧ 0 < w

def large : Filter Scales := (atTop ×ˢ atTop ×ˢ atTop).comap fun x => (x.N, x.N' / x.N, x.w / x.N')

theorem tendsto_large {ι : Type} {l : Filter ι} {x : ι → Scales} : Tendsto x l large ↔
    Tendsto (x · |>.N) l atTop ∧ Tendsto (fun n => (x n).N' / (x n).N) l atTop ∧ Tendsto (fun n => (x n).w / (x n).N') l atTop := by
  rw [large, tendsto_comap_iff, tendsto_prod_iff', tendsto_prod_iff']; rfl

theorem eventually_large (c : ℝ) : ∀ᶠ x in large, c ≤ x.N ∧ x.N ≤ x.N' ∧ x.N' ≤ x.w := have k := tendsto_large.1 tendsto_id
  (k.1.eventually_ge_atTop c).and (((k.2.1.eventually_ge_atTop 1).and (k.2.2.eventually_ge_atTop 1)).mono fun x => .imp (one_le_div x.pos.1).1 (one_le_div x.pos.2.1).1)

variable {G : Given} (C : Choices G) (i : Fin 2)

def unit : Fin 6 → C.Top → ℝ := ![(·.2), (·.1.2), (·.1.1.2), (·.1.1.1.2), (·.1.1.1.1.2), (·.1.1.1.1.1.2)]

theorem boxes : C.top.HasBoxes C.square (fun q => C.twin (C.down q)) (unit C) := by
  suffices h : C.two.line.line.HasBoxes C.square (fun q => C.twin (C.down q)) (unit C) from ⟨h.1, h.2, h.3, h.4⟩
  convert (Model.HasBoxes.refl C.square).line.line.line.line.line.line using 1
  · rfl
  funext j; fin_cases j <;> rfl

theorem lifting : Fibres.Lifting C.total C.top (C.place i) := (C.lifting_total.andThen (C.lifting_side i)).andThen C.lifting_down

abbrev factorWithNearLine (q : C.Top) : C.T.P × ℝ := (C.place i q, C.nearLine i q)

def lines (x : Scales) : C.Top → ℝ := x.N • C.farPoints i + x.N' • (C.nearLine i ⊔ 0)

abbrev legs : C.Top → ℝ := C.fast ∘ C.place 0 + C.slow ∘ C.place 0

theorem legs_place : (C.fast + C.slow) ∘ C.place i = legs C := funext fun q => congrArg (fun c : Chain _ => c.z + c.mirror.z) (C.T.det_twin _ i 0)

theorem legs_chain : Robustness.Polytopes.legs (fun p => (C.pr p).chain) = C.fast + C.slow := funext fun p => (congrArg₂ (· + ·) (Infinity.Pole.legs_det (C.pr p)).1 (Infinity.Pole.legs_det (C.pr p)).2).symm

theorem unit_near : C.nearLine i ∈ units C.Top := by fin_cases i; exacts [(boxes C).unit 1, (boxes C).unit 0]

theorem plus_far : IsPlus (C.farPoints i) := have k j := isPlus_point ((boxes C).unit j); by fin_cases i; exacts [(k 5).add (k 4), (k 3).add (k 2)]

theorem plus_lines (x) : IsPlus (lines C i x) := ((plus_far C i).smul x.pos.1.le).add ((isPlus_point (unit_near C i)).smul x.pos.2.1.le)

theorem exists_legs : ∀ z ∈ [C.fast, C.slow], ∃ u ∈ units C.T.P, u ⊔ 0 = z ∧ u ∘ π (b := C.T.under) 0 = u ∘ π 1 :=
  have leg {c : C.T.P → Chain (Graph.base G.n)} (m : ∀ φ, (fun p => (c p).G φ) ∈ units C.T.P) (same : ∀ q : Twin C.T.under, c (π 0 q) = c (π 1 q)) :
      ∃ u ∈ units C.T.P, u ⊔ 0 = (c · |>.z) ∧ u ∘ π (b := C.T.under) 0 = u ∘ π 1 :=
    ⟨_, Submodule.smul_mem _ (Real.log 2)⁻¹ (neg_mem (show (fun p => (c p).anomaly 2) ∈ _ from m _)),
      funext fun p => by simp [Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (show 0 ≤ (Real.log 2)⁻¹ by positivity)], funext fun q => by simp [same]⟩
  List.forall_iff_forall_mem.1 ⟨leg C.T.places.dets.unit (C.T.det_twin · 0 1),
    leg (FormsAsCovers.Boundary.Good.units_mirror ⟨C.T.places.dets.unit, C.T.places.dets.bound⟩).1 fun q => congrArg Chain.mirror (C.T.det_twin q 0 1)⟩

theorem plus_legs : IsPlus (C.fast ∘ C.place 0) ∧ IsPlus (C.slow ∘ C.place 0) :=
  List.forall_iff_forall_mem (p := fun z => IsPlus (z ∘ C.place 0)) (l := [C.fast, C.slow]) |>.2 fun z m => let ⟨_, u, e, _⟩ := exists_legs C z m; e ▸ (isPlus_point u).pull (lifting C 0).pulls

def Scales.each (x : Scales) : Fin 6 → ℝ := ![x.N', x.N', x.N, x.N, x.N, x.N]

theorem Scales.each_nonneg (x : Scales) : 0 ≤ x.each := fun j => by fin_cases j <;> simp [each, x.pos.1.le, x.pos.2.1.le]

def Scales.unit (x : Scales) : ℝ := x.w * x.N' ^ 3 * x.N ^ 4

def parts : Fin 4 → Scales → C.Top → ℝ := ![(majorant ∘ C.place 0 + lines C 0 ·), (majorant ∘ C.place 1 + lines C 1 ·), (·.N' • legs C), (·.w • C.slow ∘ C.place 0)]

theorem exists_bound : ∃ c ≥ (0 : ℝ), ∀ v ≥ (0 : Fin 4 → ℝ), ∀ ε > 0, ∀ᶠ x in large,
    C.top.vol (∑ i, v i • parts C i x) ≤ (c * v 1 ^ (2 * frank G.n - 2 + 3) * v 0 ^ (2 * frank G.n - 2 + 3) * v 2 * v 3 + ε) * x.unit := by
  obtain ⟨⟨a, ha, ea, sa⟩, b, hb, eb, sb⟩ := List.forall_iff_forall_mem.2 (exists_legs C)
  refine (C.target.square.square.eventually_vol_le hb ha ⟨sb, sa⟩ isPlus_majorant.1 isPlus_majorant.1 (boxes C) C.atlases.above.over.vol {1, 4, 5} (l := large) (N := (·.N'))
    Scales.each_nonneg (tendsto_atTop.2 fun c => (eventually_large c).mono fun _ l => l.1.trans l.2.1) (tendsto_large.1 tendsto_id).2.2).imp fun c => .imp_right fun h v p ε q =>
    (h _ (p 1) _ (p 0) _ (p 2) _ (p 3) ε q).mono fun x l => le_of_eq_of_le (congrArg _ (funext fun q => ?_)) (l.trans_eq (congrArg₂ _ rfl ?_))
  · simp [ea, eb, show ({1, 4, 5} : Finset (Fin 6))ᶜ = {0, 2, 3} by decide, Fin.sum_univ_four, parts, lines, Choices.farPoints, unit, Scales.each,
      Choices.nearLine, Choices.place, Choices.fast, Choices.slow, Scene.pr, C.T.det_twin _ 1 0]; ring
  simp [Fin.prod_univ_six, Scales.each, Scales.unit]; ring

abbrev sizes : Sizes C.top large (2 * frank G.n - 2 + 3) (exists_bound C).choose := ⟨parts C, Scales.unit, fun ⟨_, _, _, _, _, _⟩ => by unfold Scales.unit; positivity, fun j x => by
  have k (i) := (isPlus_majorant.pull (lifting C i).pulls).add (plus_lines C i x)
  fin_cases j; exacts [k 0, k 1, ((plus_legs C).1.add (plus_legs C).2).smul x.pos.2.1.le, (plus_legs C).2.smul x.pos.2.2.le], (exists_bound C).choose_spec.2⟩

def half : Fin 4 → ℝ := ![![1, 0, 1, 0], ![0, 1, 1, 0]] i

theorem half_nonneg : 0 ≤ half i := fun j => by fin_cases i <;> fin_cases j <;> simp [half]

theorem size_factor : (sizes C).O (majorant ∘ C.place i + lines C i ·) (half i) := by
  fin_cases i; exacts [Sizes.self (i := 0) (half_nonneg _) rfl, Sizes.self (i := 1) (half_nonneg _) rfl]

theorem size_lines : (sizes C).O (lines C i) (half i) := (size_factor C i).of_le (.of_forall fun _ => le_add_of_nonneg_left fun _ => (majorant_pos _).le)

theorem size_round : (sizes C).O (fun _ => majorant ∘ C.place i) (half i) := (size_factor C i).of_le (.of_forall fun x => le_add_of_nonneg_right (plus_lines C i x).2)

theorem size_near : (sizes C).O (·.N' • (C.nearLine i ⊔ 0)) (half i) := (size_lines C i).of_le (.of_forall fun x => le_add_of_nonneg_left ((plus_far C i).smul x.pos.1.le).2)

theorem pseudo_abs {υ} (m : υ ∈ units C.Top) : C.top.Pseudo ((2 : ℝ) • (υ ⊔ 0) - |υ|) :=
  (pseudo_of_convex (Divisors.unit_mem m)).mono fun q => by change _ ≤ 2 * max (υ q) 0 - |υ q|; grind only [abs, max_def]

theorem size_abs : (sizes C).O (·.N' • |C.nearLine i|) (half i) :=
  ((size_near C i).smul two_pos).of_pseudo (.of_forall fun x => ((pseudo_abs C (unit_near C i)).smul x.pos.2.1.le).mono (le_of_eq (by module)))

theorem size_fixed {u} (c : IsConvex u) : (sizes C).O (fun _ => u ∘ factorWithNearLine C i) (half i) := by
  obtain ⟨k, p, le⟩ := exists_majorant c
  refine (((size_round C i).add (size_abs C i)).smul (c := k + 1) (by positivity)).of_le ((eventually_large 1).mono fun x l q => (le_of_abs_le (le _)).trans ?_)
  exact mul_le_mul (by simp) (add_le_add_right (le_mul_of_one_le_left (abs_nonneg _) (l.1.trans l.2.1)) _) (majorant_pos _).le (by positivity)

theorem size_base {A k v} (p : 0 < (k : ℝ)) (h : C.total.Pseudo (k • (C.fast + C.slow) - A)) (z : 0 ≤ v) (one : v 2 = 1) : (sizes C).O (·.N' • A ∘ C.place i) v :=
  ((Sizes.self z one).smul p).of_pseudo (.of_forall fun x => ((h.pull (lifting C i).hom.some).smul x.pos.2.1.le).mono <| le_of_eq <| by
    rw [Pi.sub_comp, Pi.smul_comp, legs_place, smul_sub, smul_comm]; rfl)

theorem le_polytope {k : ℝ} (p : 0 < k) : ∀ᶠ c : ℝ in atTop, ∀ Q, IsPlus Q → C.total.AtMost (C.fast + C.slow) Q (k • majorant) → (sizes C).AsymptoticallyLe (fun _ => Q ∘ C.place i) (c • half i) := by
  obtain ⟨K, pK, pseudo⟩ := exists_pseudo C.total
  refine Eventually.mono (((size_round C i).smul (c := K * (k + 1)) (by positivity)).add (Sizes.self (i := 2) (half_nonneg i) (by fin_cases i <;> rfl))) fun c le Q q h => ?_
  obtain ⟨N, eff, z⟩ := ((h (isBig_majorant _)).and (eventually_ge_atTop 0)).exists
  have w := (isPlus_majorant.smul p.le).add (IsPlus.smul (A := C.fast + C.slow) (legs_chain C ▸ ⟨(C.T.isShtukas C.atlases.one).convex_legs, Robustness.Polytopes.legs_nonneg _⟩) z)
  have all := isPlus_majorant.add w
  replace pseudo := pseudo ⟨all.1, all.2, (isBig_majorant _).pos.trans_le (vol_le_of_pseudo (.of_nonneg (by simpa only [add_sub_cancel_left] using w.2)) isPlus_majorant.1 all.1)⟩ q
    (eff.mono (by grw [← le_posPart]; exact le_of_eq (by abel)))
  refine le.of_pseudo ((eventually_large (K * N)).mono fun x l => (pseudo.pull (lifting C i).hom.some).mono ?_)
  have := ((plus_legs C).1.add (plus_legs C).2).2
  change K • (majorant ∘ C.place i + (k • majorant ∘ C.place i + N • (C.fast + C.slow) ∘ C.place i)) - Q ∘ C.place i ≤ _ + x.N' • legs C - _
  grw [legs_place, ← l.1.trans l.2.1]; exact le_of_eq (by module)

theorem exists_share [grids : C.HasGrids] {Q : Fin 2 → _} {k} (c : ∀ i, IsConvex (Q i)) (big : ∀ i, C.total.IsBig (Q i + (k : ℝ) • (C.fast + C.slow))) : ∃ κ > 0, ∀ᶠ x in large,
    κ * x.unit ≤ C.top.vol (Q 1 ∘ C.place 1 + lines C 1 x + (Q 0 ∘ C.place 0 + lines C 0 x) + x.N' • C.fast ∘ C.place 0 + x.w • C.slow ∘ C.place 0) := by
  obtain ⟨t, eff, (p : 0 < t)⟩ := ((eventually_all.2 fun i => (big i).eventually_smul isPlus_majorant.1).and eventually_mem_nhdsWithin).exists
  obtain ⟨κ, z, box⟩ := Model.Spans.pair grids.two.first (grids.two.segment 0) (by simpa using grids.two.spans) ((isBig_majorant _).smul p)
  refine ⟨κ / 4, by positivity, (eventually_large (4 * k)).mono fun x l => ?_⟩
  obtain ⟨_, a, b⟩ := x.pos
  have cv {U} {a b : ℝ} (c : IsConvex U) (p : 0 < a) (q : 0 < b) :=
    Divisors.add_mem (Divisors.add_mem c (Divisors.smul_mem p.le grids.two.first.convex)) (Divisors.smul_mem q.le (grids.two.segment 0).convex)
  have all := cv (Divisors.add_mem (Twin.convex (c 0) 0) (Twin.convex (c 1) 1)) a b
  refine le_trans ?_ (((boxes C).vol all x.each_nonneg).symm.trans (congrArg _ (funext fun q => by simp [Fin.sum_univ_six, lines, Choices.farPoints, unit, Scales.each, Choices.nearLine]; ring))).le
  have := prod_nonneg fun j (_ : j ∈ univ) => x.each_nonneg j
  grw [← Model.Effective.vol_le ((((eff 0).pull (C.atlases.above.over.hom 0)).add ((eff 1).pull (C.atlases.above.over.hom 1))).mono fun q => by
    have := mul_le_mul_of_nonneg_right (l.1.trans l.2.1) (C.pr (π 0 q)).det.z_nonneg
    have := mul_le_mul_of_nonneg_right (l.1.trans (l.2.1.trans l.2.2)) (C.pr (π 0 q)).det.mirror.z_nonneg
    simp [Twin.majorant_eq, Choices.fast, Choices.slow, Scene.pr, C.T.det_twin q 1 0]; linarith) (cv (isPlus_majorant.smul p.le).1 (half_pos a) (half_pos b)) all,
    ← box _ (half_pos a) _ (half_pos b)]
  exact le_of_eq (by simp [Fin.prod_univ_six, Scales.each, Scales.unit]; ring)

end Top

end FormsAsCovers.Summit.Near
