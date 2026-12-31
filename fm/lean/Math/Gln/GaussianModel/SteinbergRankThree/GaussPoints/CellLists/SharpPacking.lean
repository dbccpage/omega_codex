import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.KernelOrder
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ProfilePackings
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre RankTwoForms RankTwoForms.ValuedField Hodge Hodge.Form
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {N A C : F.Sub Unit} {ε t : ℝ} {r : ℕ}

theorem excMod_le_of_lt_ord {k : SubField F} {B : Fibre k} {w : B.Arc} {Y} {θ a : ℝ} (p : 0 < θ) (n : 0 ≤ a) (h : .ofReal (θ * a) < w.ord a A Y) :
    excMod θ (w.j Y) (w.x A) ≤ a := by
  contrapose! h
  refine w.ord_le_iff.2 fun τ q => ENNReal.ofReal_le_ofReal ?_
  obtain l | l := le_total τ θ
  · nlinarith [show 0 ≤ excMod τ (w.j Y) (w.x A) by rw [excMod_eq_excess _ _ q]; simp]
  · nlinarith [excMod_mono (w.j Y) (w.x A) l p]

theorem eventually_meet_le {α : Type} {u : Ultrafilter α} {Y D : α → F.Sub Unit} (h : ∀ᶠ y in u, exc (N ⊓ Y y) (D y) ≤ ε) (r : ℕ) :
    ∀ᶠ E in lists u r, exc (meet N Y E) (N ⊓ meet ⊤ D E) ≤ r * ε := by
  induction r with
  | zero => simp
  | succ r k =>
    refine eventually_lists_succ.2 (k.mono fun E k => h.mono fun y h => ?_)
    have : Y y ⊓ meet N Y E ≤ N ⊓ Y y ⊓ meet N Y E := le_inf (le_inf (inf_le_right.trans meet_le) inf_le_left) inf_le_right
    grw [meet_cons, meet_cons, inf_left_comm N, this, excess_inf_inf, h, k]; push_cast; linarith

theorem eventually_shorter {α : Type} {u : Ultrafilter α} {D : α → F.Sub Unit} {i} (l : i ≤ r) (h : ∀ᶠ E in lists u r, ε ≤ exc (N ⊓ meet ⊤ D E) A) :
    ∀ᶠ E in lists u i, ε ≤ exc (N ⊓ meet ⊤ D E) A := by
  induction l with
  | refl => exact h
  | step _ k => exact k ((eventually_lists_succ.1 h).mono fun E h => h.exists.elim fun y h => h.trans (excess_mono₃ (inf_le_inf_left _ inf_le_right) le_rfl))

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

structure HasStableMass [v.Pointed] (Γ : Cell F) (m : ℝ) : Prop where
  valid : Γ.Valid v.variety.toPolarised
  fills {F' : Lin} [Tensor F'] [Complete F'] [IsRich F'] {S' : Surface F' G P} {v' : S'.Var} [v'.Pointed] {e : SitedFieldEmbedding F F'} :
    Cell.Carries e v v' 1 → S.nhd ⊆ S'.nhd → ∀ M : Multiplicity v'.variety, M.Fills (Γ.map e) m

variable [SmallTileData G]

def Packed (σ : Shape F) (c : ℝ) (N A C : F.Sub Unit) (ε : ℝ) : Prop := ∀ᶠ t : Finset (Question v) in atTop, ∀ᶠ B in faithful v.const,
  (∀ y : B.Rat, Answers t y.type ⊤ → ∀ w : B.Arc, ∀ θ > 0, .ofReal θ ≤ .ofReal c * w.ord σ.a σ.A (y.x σ.C) →
    ∀ Y ≤ y.x C, excMod θ (w.j Y) (w.x (N ⊓ A)) ≤ ε * exc N A) ∧
  ∀ i ≤ σ.r, ∀ Y, NearlyGenericIntersection t C B i Y → ∀ z : B.Pt, Answers t z.type Y → (1 - ε) * exc N A ≤ z.type (N ⊓ A, B.c N ⊓ Y)

variable {v} [v.Pointed] {ζ : Profile G}

theorem exists_tends {Y} (n : v.const N) (e : 0 < ε) (p : 0 < t) (y : IsNew v.const Y) (h : (v.vanishing ζ).defect t A Y < ε)
    (k : ∀ᶠ E in lists v.rationals r, exc N (meet N Y E ⊔ A) ≤ ε / 2) : ∃ C A' D, v.field C ∧ C ≤ N ∧ v.Vanishes (t • ζ) C A' ∧ exc A' (N ⊓ A) < ε ∧
      Tends v C v.rationals D ∧ ∀ᶠ E in lists v.rationals r, exc N A - ε ≤ exc (N ⊓ meet ⊤ D E) (N ⊓ A) := by
  obtain ⟨A', -, ⟨C, Z, values, vanishes, le⟩, near⟩ := (v.vanishing ζ).exists_of_defect_lt p y h
  replace values := (v.values_const n).inf values
  obtain ⟨R, c, o⟩ := exists_on (N ⊓ C)
  obtain ⟨D, d, mem⟩ := v.exists_values (v.field_of_values values) o
  refine ⟨_, _, fun y => D y, v.field_of_values values, inf_le_left, (v.vanishes_of_le n (v.const_le n) le_rfl).inf vanishes,
    by grw [excess_inf_inf]; simpa, ⟨fun y => y.2.adjoin_eq ▸ (mem y).1, ⟨R, c, o, fun y => (mem y).2⟩,
      fun x => (v.tendsto_rk (d.inf (v.values_const x))).comp v.tendsto_rationals⟩, ?_⟩
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos e) r
  filter_upwards [k, eventually_meet_le (N := N) (Y := Y) (D := fun y => D y) (u := v.rationals) (ε := η) (by
    filter_upwards [le, v.tendsto_rationals.eventually ((v.tendsto_excess₂ values d).eventually_le_const ((excess_self₃ _).trans_lt q))] with y l h
    grw [l, h]) r] with E one two
  have := (excess_triangle₄ _ _ A).trans (add_le_add two le_rfl)
  refine le_trans ?_ (excess_mono₃ le_rfl inf_le_right)
  linarith [excess_triangle₄ N (meet N Y E ⊔ A) A, Jets.excess_sup_self₁₀ (meet N Y E) A]

variable {s : v.Stage} {Λ : Cell F} {m : ℝ}

variable (s ζ Λ ε t) in
structure Gauge where
  (A C : F.Sub Unit)
  a : ℝ
  c : ℝ≥0
  Δ : Cell F
  pos : 0 < c
  field : s.field A
  order {k : SubField F} {B : Fibre k} (y : B.Rat) (w) : Δ.order y w ≤ c * w.ord a A (y.x C)
  tube {k : SubField F} {B : Fibre k} (y : B.Rat) (w) : Δ.order y w ≠ 0 → Λ.order y w ≠ 0
  packed {r : ℕ} {N A' : F.Sub Unit} {Y} : (sys N A').Over v.const s.field → IsNew v.const Y → (v.vanishing ζ).defect t A' Y ≤ ε / 4 * exc N A' →
    (∀ᶠ E in lists v.rationals r, exc N (meet N Y E ⊔ A') ≤ ε / 4 * exc N A') → ∃ C', Packed v ⟨A, C, a, r⟩ c N A' C' ε

theorem IsCell.exists_gauge (z : IsCell s ζ) (valid : Λ.Valid v.variety.toPolarised) (vanishes : Λ.Vanishes v ζ) (e : 0 < ε) (e1 : ε ≤ 1)
    (mass : m < ζ.area) : ∃ K, ∀ t > 0, ∃ g : Gauge ε t ζ s Λ, HasStableMass v g.Δ (t ^ 2 * m) ∧ ‖g.Δ.letters.cls v.variety‖ ≤ K * t := by
  have one : Tendsto (fun η : ℝ => 1 - η) (𝓝 0) (𝓝 1) := by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub 1
  obtain ⟨η, q, lt, mass⟩ := ((one.eventually_const_lt one_pos).and
    ((one.mul ((one.pow 2).mul (tendsto_area_lower ζ))).eventually_const_lt (u := m) (by simpa))).exists_gt
  have small := z.small.trans interior_subset
  have lower (c : ℝ) := (tsupport_smul_subset c _).trans ((tsupport_subset (ζ.lower_le_self η)).trans small)
  obtain ⟨Z, valid', -, -, fills⟩ := Cell.exists_fills_map v (lower (1 - η)) q
  obtain ⟨K, norm⟩ := v.variety.exists_norm_cls_le
  refine ⟨(1 - η) * (4 / ε) * K * 3 * (S.bound * ζ.peak) + ‖Λ.letters.cls v.variety‖ + ‖Z.letters.cls v.variety‖, fun t p => ?_⟩
  lift t to ℝ≥0 using p.le
  have bound := S.bound_pos
  obtain ⟨T, mem, width⟩ := v.exists_frame (mul_pos bound (mul_pos p (peak_pos.2 z.ne_zero)))
  set φ : Profile G := (t : ℝ) • ζ.lower η
  have fits : S.Fits T φ := ⟨v.subset mem, lower t, by grw [width, peak_smul, max_eq_left p.le, ζ.lower_le_self]⟩
  have inside : φ.Inside ((t : ℝ) • ζ) := ⟨t * η, mul_pos p q, le_def.2 fun g => by
    simp [φ, q.le, (mul_pos p q).le, mul_max_of_nonneg, mul_sub]⟩
  obtain ⟨δ, d, inner⟩ := inside.exists_between
  set χ := ((t : ℝ) • ζ).lower δ
  have star : s.level.Fixes ((t : ℝ) • ζ).star := by convert z.fixes_star.smul t using 1; ext; simp
  have wide : S.Fits T χ := Frames.Fits.lower ⟨v.subset mem, (tsupport_smul_subset ..).trans small, by simp [width]⟩ δ
  obtain ⟨β, thin, ⟨thin', outer⟩, inner⟩ := ((s.thin_fits mem).and
    ((s.level.tendsto_star.eventually ((s.thin_fits mem).and (star.margin_left (inside_lower _ d)))).and
    (Level.Fixes.margin_left (U := s.level) (by convert star.lower δ using 1; ext; simp [χ]) inner))).exists
  have half := half_pos (peak_pos.2 thin.ne_zero)
  set α := β.lower (β.peak / 2)
  have pad : v.tower.Fits T α := ⟨mem, thin.fits.lower _, Level.bot_fixes, fun h => (half_lt_self (peak_pos.2 thin.ne_zero)).not_ge
    (peak_le.2 fun g => by simpa [α, half.le] using congr($h g))⟩
  have rank := excess_pos_of_lt (marked_K mem pad.fits pad.ne_zero subset_rfl χ).lt
  set a := ε / 4 * exc T.space (T.K v.pt α)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (1 - η) / a := ⟨⟨_, by positivity⟩, rfl⟩
  have pos : (0 : ℝ) < c := by rw [hc]; positivity
  have ca : c * a = 1 - η := by rw [hc]; exact div_mul_cancel₀ _ (by positivity)
  let Γ : Cell F := .inf (.smul c (.piece T.space (T.K v.pt α) (T.K v.pt χ) a)) (.smul t Λ)
  have good : Γ.Valid v.variety.toPolarised := ⟨⟨v.const_space mem, by simp, by simp, mul_le_of_le_one_left rank.le (by linarith), pad.finite⟩, valid⟩
  have zero : Γ.Vanishes v ((t : ℝ) • (1 - η) • ζ.lower η) := .inf
    (((Cell.vanishes_K mem wide pad.fits (margin_mono inner (β.lower_le_self _) le_rfl le_rfl) a).smul c).mono (le_def.2 fun g => le_of_eq (by
      simp [φ, ← ca, show 0 ≤ a by positivity, show 0 ≤ c * a by positivity, -lower_apply]; ring)))
    ((vanishes.mono (le_def.2 fun g => by
      simpa [lt.le, -lower_apply] using (mul_le_of_le_one_left ((ζ.lower η).nonneg g) (sub_le_self 1 q.le)).trans (le_def.1 (ζ.lower_le_self η) g))).smul t)
  refine ⟨⟨T.K v.pt α, T.K v.pt χ, a, c, .inf Γ (.smul t Z), pos, s.field_K mem (thin.fixes.lower _), fun y w => inf_le_left.trans inf_le_left,
    fun y w => mt fun h => by simp [Γ, Cell.order, h], fun {r N A Y} x y defect unit => ?_⟩, ⟨⟨good, valid'⟩, fun h n M B y b f l => ?_⟩, ?_⟩
  · obtain ⟨n, field, full⟩ := Sys.over_sys.1 x
    have tiny := mul_pos e full
    have same : exc N (N ⊓ A) = exc N A := by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
    replace field : v.field (N ⊓ A) := Class.inf _ (v.const_le n) (s.le_field field)
    obtain ⟨C, A', D, mem', le, vanishes, near, tends, unit⟩ := exists_tends (ε := ε / 2 * exc N A) n (by positivity) p y (defect.trans_lt (by linarith))
      (unit.mono fun _ h => h.trans (by linarith))
    refine ⟨C, ?_⟩
    filter_upwards [below_of_vanishes (ε' := ε / 4) vanishes ((tsupport_smul_subset ..).trans small) n field mem'
      (inf_lt_left.2 fun l => full.ne' (excess_eq_zero₂.2 l)) le (same ▸ near) (by positivity) mem wide thin'.fits outer
      (by simpa using inside_lower β half) pad.fits pad.ne_zero,
      (Set.finite_Iic r).eventually_all.2 fun i l => tends.le_type mem' field n (b' := (1 - ε) * exc N A) (by linarith) (eventually_shorter l unit)]
      with t below unit
    refine (below.mono fun B below y answers w θ p l Y sub => ?_).and ((Set.finite_Iic r).eventually_all.2 unit)
    have one := below y answers w θ p
    have two := excMod_le_of_lt_ord (w := w) (a := a) (A := T.K v.pt α) (Y := y.x (T.K v.pt χ)) p (by positivity) (by
      contrapose! l; grw [l, ← ENNReal.ofReal_mul pos.le, ENNReal.ofReal_lt_ofReal_iff p]; nlinarith)
    grw [same, two, mul_div_cancel_right₀ _ rank.ne', div_le_iff₀ full] at one
    rw [excMod_eq_excess _ _ p] at one ⊢
    linarith [excess_mono₃ ((redMod θ).mono (w.j.mono sub)) (le_refl (redMod θ (w.x (N ⊓ A))))]
  · have := zero.map h (subset_interior_iff_mem_nhdsSet.1 (by grw [tsupport_smul_subset, tsupport_smul_subset, tsupport_subset (ζ.lower_le_self η), z.small]))
    rw [Scaling.one_app] at this
    refine le_trans ?_ (fills h n M p (good.map h) this B y b f l)
    grw [mass, area_smul, max_eq_left lt.le]
  · have := norm _ _ (v.variety.width_mono pad.width (show _ ≤ 3 * T.width by linarith [pad.fits.wide]))
    simp only [Γ, Cell.letters, map_add, map_smul]
    rw [show Letters.cls v.variety (.single _ _) = _ from Finsupp.linearCombination_single ..]
    grw [norm_add₃_le]
    simp only [NNReal.smul_def, norm_smul, NNReal.norm_eq]
    grw [show ‖v.variety.cls (sys T.space (T.K v.pt α))‖ ≤ _ from this]
    rw [Real.coe_toNNReal _ rank.le, hc, width]; simp only [a]; field_simp; rfl

end SteinbergRankThree.Gauss.Lists
