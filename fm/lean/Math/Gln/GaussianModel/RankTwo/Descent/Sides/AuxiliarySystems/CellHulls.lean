import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.GenericHull
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanTransfer
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent MeasureTheory Finset
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K) {τ τ' e ε δ c κ C : ℝ}

def Computes (l : Filter (Sys Ω × ℝ)) (τ e C : ℝ) : Prop := letI V := (S.surf.map f).V
  ∀ X, (S.surf.map f).Fixed X → (∀ i, (S.surf.map f).degrees X i ≤ C) → ∀ Λ ∈ Set.Icc 0 C, ∀ h > V.hull X (fun _ => τ) Λ + e,
    ∀ᶠ q in l, (sysOver S f q.1 * X).hull V.const (Λ * q.2) / q.2 ≤ h

theorem computes_pads (t : 0 < τ) (C) : Computes S f (S.variety.pads τ) τ 0 C := fun _ x _ _ l _ lt =>
  ((Variety.tendsto_pads _ τ x.isOver l.1).comp (tendsto_sysOver_pads S f t)).eventually_le_const (by simpa using lt)

theorem computes_roughPads (τ e) : Computes S f (roughPads S f τ e) τ e e⁻¹ := fun X x d Λ l _ lt =>
  mem_iInf_of_mem X <| mem_iInf_of_mem x.isOver <| mem_iInf_of_mem (fun i _ l => (Change.tilt_family ..).ge.trans <|
    x.over.tilt_le_of_nat (fun n => (x.tilt_le i n).trans ((x.cls_fst i).ge.trans (d i))) l) <|
      mem_principal.2 fun _ k => (sub_le_iff_le_add'.1 (abs_le.1 (k Λ l)).2).trans lt.le

namespace Quadrics
variable {S f} (Q : Quadrics S f) {α : Type} [Fintype α] {U : α → Set Lattices.Lat} {Λ μ : α → ℝ} {X : Sys (Fun K)} {M : Samp K Q.P} {l : Filter (Sys Ω × ℝ)}

theorem hull_le_of_density {v : Weight Q.P} {c0 : 0 ≤ c} (le : v ≤ Q.w.scale c c0) (m : Q.IsLattice Q.w X M) (r : 0 < X.rank) (k : 0 ≤ κ) :
    (M.map red).hull v κ ≤ X.rank * X.hull (Fun.const K).range (v.mass * κ) := by
  obtain z | p := v.mass_nonneg.eq_or_lt
  · grw [Samp.hull_le_mul, (Samp.RankLE.of_forall (Samp.rank_le_one _)).mean_le]; simp [← z]
  have := v.isMean_normalize p
  have le : v.normalize ≤ Q.w.scale (v.mass⁻¹ * c) := fun φ a b => by
    simpa [Weight.normalize, mul_assoc] using mul_le_mul_of_nonneg_left (le φ a b) (inv_pos.2 p).le
  refine le_trans (le_of_eq ?_) ((m.of_le (Weight.ae_le_of_le_scale le)).hull_fibre_le (Q.generic.of_le le) r)
  rw [Weight.normalize, Samp.hull_scale]; congr 1; field_simp

theorem exists_separating (u : ∀ i, MeasurableSet (U i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (e : 0 < ε) : ∃ (s : _) (J : α → Samp K.Res Q.P),
    (∀ i, Member.degree s i ≤ ε) ∧ ∀ i, (J i).IsSub ((Q.plain s).map red) ∧ (Q.w fun z => |(J i).rank z - (S.prod s).rank * (U i).indicator 1 (Q.plane z)|) ≤ (S.prod s).rank * ε := by
  classical
  choose s t J sub h using fun i => Q.separate (u i) (ε := ε / (Fintype.card α + 1)) (by positivity)
  refine ⟨∑ i, s i, fun i => J i * (Q.plain (∑ j ∈ univ.erase i, s j)).map red, fun k => ?_, fun i => ?_⟩
  · have : Member.degree (∑ i, s i) k = ∑ i, Member.degree (s i) k := map_sum (⟨⟨(Member.degree · k), by simp⟩, by simp⟩ : _ →+ ℝ) ..
    grw [this, sum_le_sum fun i _ => (Member.degree_le_total _ k).trans (t i)]
    simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp; simp
  rw [← add_sum_erase _ _ (mem_univ i)]
  dsimp only
  generalize ∑ j ∈ univ.erase i, s j = s'
  refine ⟨by simpa using (sub i).mul_right _, ?_⟩
  have r := (S.over_prod (s i + s')).pos
  grw [← (h i).trans (div_le_self e.le (by simp)), ← Weight.const_mul]
  refine (congrArg Q.w (funext fun z => ?_)).le
  rw [← abs_of_pos r, ← abs_mul, abs_of_pos r]; congr 1; simp [S.rank_prod, pow_add]; field_simp

theorem exists_sum_hull_le (u : ∀ i, MeasurableSet (U i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (p : ∀ i, 0 ≤ Λ i) (e : 0 < ε) :
    ∃ s, (∀ i, Member.degree s i ≤ ε) ∧ ∀ {X M κ}, Q.IsLattice Q.w X M → 0 < X.rank → 0 ≤ κ → ∑ i, (M.map red).hull (Q.above (U i)) (κ * Λ i) ≤
      X.rank * ((X * sysOver S f (S.prod s)).hull (Fun.const K).range ((∑ i, volume.real (U i) * Λ i) * κ) + κ * ε) := by
  classical
  obtain ⟨δ, d0, d1⟩ := Degree.exists_small (fun δ => max δ ((∑ i, Λ i) * (Fintype.card α * δ))) (b := ε) (by simpa)
  rw [max_lt_iff] at d1
  obtain ⟨s, J, deg, h⟩ := Q.exists_separating u d d0
  refine ⟨s, fun i => (deg i).trans d1.1.le, fun {X M κ} m r k => ?_⟩
  set y := (S.prod s).rank with hy
  have y0 : 0 < y := (S.over_prod s).pos
  let v (i) := (Q.above (U i)).scale (Λ i) (p i)
  have le : ∑ i, v i ≤ Q.w.scale (∑ i, Λ i) (sum_nonneg fun i _ => p i) := fun φ a b => by
    simpa [v, sum_mul] using sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Q.above_le (U i) φ a b) (p i)
  have A := Samp.mul_sum_hull_le_of_separate (s := univ) (v := v) (w := ∑ i, v i) (fun i m => single_le_sum (fun j _ φ a b => (v j).nonneg (by assumption) (by assumption)) m)
    (fun i => (h i).1) (M.map red) y k
  have B := Q.hull_le_of_density le (m.mul (Q.isLattice_plain Q.w s)) (by simpa using mul_pos r y0) k
  have C (i) : (v i fun z => ((y - (J i).rank z)⁺ + ∑ j ∈ univ.erase i, (J j).rank z) * (M.map red).rank z) ≤ Λ i * (Fintype.card α * δ) * (y * X.rank) := by
    have z0 : (Q.w fun z => (M.rank z - X.rank)⁺) = 0 := (m.hasRank Q.generic).le
    rw [Weight.scale_apply, mul_assoc, Weight.restrict_apply]
    refine mul_le_mul_of_nonneg_left ((Q.w.mono (g := fun z => X.rank * ∑ j, |(J j).rank z - y * (U j).indicator 1 (Q.plane z)| + (y + Fintype.card α) * (M.rank z - X.rank)⁺)
      (fun z => ?_) (by fun_prop) (by have (j : α) := ((Bdd.const 1).indicator (U j)).comp Q.plane; exact .add (.mul (.const _) (.sum _ fun j => .abs (.sub (by fun_prop) (.mul (.const _) (this j))))) (by fun_prop))).trans ?_) (p i)
    · refine Set.indicator_apply_le' (fun (n : Q.plane z ∈ U i) => ?_) fun _ => by positivity
      have a : (y - (J i).rank z)⁺ + ∑ j ∈ univ.erase i, (J j).rank z ≤ ∑ j, |(J j).rank z - y * (U j).indicator 1 (Q.plane z)| := by
        rw [← add_sum_erase _ _ (mem_univ i)]
        exact add_le_add (by simp [n, posPart_def, abs_sub_comm _ y, le_abs_self]) (sum_le_sum fun j m => by simp [(d (ne_of_mem_erase m)).notMem_of_mem_right n, le_abs_self])
      have b : (y - (J i).rank z)⁺ + ∑ j ∈ univ.erase i, (J j).rank z ≤ y + Fintype.card α :=
        add_le_add (by simp [posPart_def, y0.le]) ((sum_le_sum fun j _ => (J j).rank_le_one z).trans (by simp))
      have c : 0 ≤ (y - (J i).rank z)⁺ + ∑ j ∈ univ.erase i, (J j).rank z := add_nonneg (posPart_nonneg _) (sum_nonneg (by simp))
      rw [Samp.rank_map]
      nlinarith [le_posPart (M.rank z - X.rank), posPart_nonneg (M.rank z - X.rank)]
    · simp only [Weight.map_add, Weight.const_mul, Weight.map_sum, z0]
      grw [sum_le_sum fun j _ => (h j).2]; simp; linarith
  grw [sum_le_sum fun i _ => C i, ← sum_mul, ← sum_mul, d1.2.le, mul_comm (Samp.map ..), ← Samp.map_mul, B] at A
  simp only [v, Samp.hull_scale, Weight.mass_sum, Weight.mass_scale, Q.mass_above (u _), mul_comm (Λ _), Sys.rank_mul, rank_sysOver, ← hy] at A
  exact le_of_mul_le_mul_left (by linarith) y0

section
variable (u : ∀ i, MeasurableSet (U i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (k : Computes S f l τ e C) (t : 0 < τ)
  (x : (S.surf.map f).Fixed X) (deg : ∀ i, (S.surf.map f).degrees X i < C)
include u d k t x deg

theorem eventually_sum_hull_le_cube {B h} (p : ∀ i, 0 ≤ Λ i) (v : (family S f).Box B fun _ => τ) (price : ∑ i, volume.real (U i) * Λ i ≤ C)
    (lt : (family S f).hull ((fun _ => X) * B) (∑ i, volume.real (U i) * Λ i) + e < h) :
    ∀ᶠ q in l, 0 < q.1.rank → 0 < q.2 → ∀ M, Q.IsLattice Q.w (X * sysOver S f q.1) M →
      ∑ i, (M.map red).hull (Q.above (U i)) (q.2 * Λ i) ≤ q.2 * (X.rank * q.1.rank) * h := by
  have L : 0 ≤ ∑ i, volume.real (U i) * Λ i := sum_nonneg fun i _ => mul_nonneg (by positivity) (p i)
  obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  obtain ⟨δ, d0, small⟩ := Varieties.hull_mul_le (x.over.mul v.even.over) L e0
  obtain ⟨η, ⟨a, b, c⟩, η0⟩ := ((((eventually_le_nhds d0).and ((eventually_le_nhds e0).and (eventually_all.2 fun i => eventually_le_nhds (sub_pos.2 (deg i))))).filter_mono
    (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨s, deg, le⟩ := Q.exists_sum_hull_le u d p η0
  have z := fixed_prod S f s
  have deg (i) := (degrees_prod_le S f s i).trans (deg i)
  have small := small _ z fun i => (z.cls_fst i).ge.trans ((deg i).trans a)
  rw [mul_right_comm] at small
  have := (Variety.hull_le_cube (x.mul z).isOver v t L).trans small
  filter_upwards [k _ (x.mul z) (fun i => by linarith [degrees_mul x z i, deg i, c i]) _ ⟨L, price⟩ (h - ε) (by linarith)] with q k r κ M m
  have := x.isOver.pos
  rw [div_le_iff₀ κ, Surf.const_eq, ← mul_assoc, mul_comm _ X] at k
  have le := le m (by simp; positivity) κ.le
  rw [Sys.rank_mul, rank_sysOver] at le
  grw [le, k, b]; exact le_of_eq (by ring)

theorem eventually_sum_hull_le {h} (p : ∀ i, 0 ≤ Λ i) (t' : τ < τ') (price : ∑ i, volume.real (U i) * Λ i ≤ C)
    (lt : (S.surf.map f).V.hull X (fun _ => τ') (∑ i, volume.real (U i) * Λ i) + e < h) :
    ∀ᶠ q in l, 0 < q.1.rank → 0 < q.2 → ∀ M, Q.IsLattice Q.w (X * sysOver S f q.1) M →
      ∑ i, (M.map red).hull (Q.above (U i)) (q.2 * Λ i) ≤ q.2 * (X.rank * q.1.rank) * h := by
  obtain ⟨B, v⟩ := (S.surf.map f).V.exists_cube t
  exact Q.eventually_sum_hull_le_cube u d k t x deg p v price (lt.trans_le' (add_le_add_left (Variety.cube_le_hull x.isOver v t' (sum_nonneg fun i _ => mul_nonneg (by positivity) (p i))) _))

variable {m : ℝ} (p : ∀ i, 0 ≤ μ i) (mean : ∑ i, volume.real (U i) * μ i = m)
include p mean

theorem eventually_bogomolov (c1 : 1 ≤ c) (p' : ∀ i, 0 ≤ Λ i) (le : ∑ i, volume.real (U i) * Λ i ≤ c ^ 2 * m) (price : c ^ 2 * m ≤ C)
    (lt : ((S.surf.map f).padVol X τ - m) / 2 + e < δ) :
    ∀ᶠ q in l, 0 < q.1.rank → 0 < q.2 → ∀ M, Q.IsLattice Q.w (X * sysOver S f q.1) M →
      ∑ i, ((M.map red).hull (Q.above (U i)) (q.2 * Λ i) - (M.map red).hull (Q.above (U i)) (q.2 * μ i)) ≤
        (c + 1) * (∑ i, (M.map red).deficit (Q.above (U i)) (q.2 * μ i) + q.2 * (X.rank * q.1.rank) * δ) := by
  obtain ⟨B, v⟩ := (S.surf.map f).V.exists_cube t
  obtain ⟨ε, ε0, e1⟩ := exists_pos_add_of_lt' lt
  have y := Varieties.Rational.mul x v.even.rational
  have m0 : 0 ≤ m := mean ▸ sum_nonneg fun i _ => mul_nonneg (by positivity) (p i)
  have b := Variety.bogomolov_two y m0 c1
  grw [x.vol_mul_cube v, ← Varieties.hull_mono y.over (sum_nonneg fun i _ => mul_nonneg (by positivity) (p' i)) le] at b
  filter_upwards [Q.eventually_sum_hull_le_cube u d k t x deg p v (mean ▸ (le_mul_of_one_le_left m0 (one_le_pow₀ c1)).trans price) (lt_add_of_pos_right _ ε0),
    Q.eventually_sum_hull_le_cube u d k t x deg p' v (le.trans price) (lt_add_of_pos_right _ ε0)] with q h h' r κ M lat
  have h := h r κ M lat
  have := x.isOver.pos
  have : ∑ i, q.2 * μ i * (volume.real (U i) * (X.rank * q.1.rank)) = q.2 * (X.rank * q.1.rank) * m := by rw [← mean, mul_sum]; congr! 1; ring
  simp only [deficit_above lat.fibreRank (u _), sum_sub_distrib, Sys.rank_mul, rank_sysOver, this, mean, ← e1] at h ⊢
  linear_combination c * h + h' r κ M lat + q.2 * (X.rank * q.1.rank) * b

theorem le_padVol (price : m ≤ C) (h : ∃ᶠ q in l, 0 < q.1.rank ∧ 0 < q.2 ∧ ∃ M, Q.IsLattice Q.w (X * sysOver S f q.1) M ∧
    ∑ i, (M.map red).deficit (Q.above (U i)) (q.2 * μ i) ≤ q.2 * (X.rank * q.1.rank) * δ) : m ≤ (S.surf.map f).padVol X τ + 2 * (δ + e) := by
  refine le_of_forall_pos_lt_add fun ε ε0 => not_le.1 fun le => ?_
  obtain ⟨q, ⟨r, κ, M, lat, h⟩, b⟩ := (h.and_eventually (Q.eventually_bogomolov u d k t x deg p mean (δ := -δ - ε / 4) le_rfl p (by simp [mean]) (by simpa) (by linarith))).exists
  have := b r κ M lat
  simp only [sub_self, sum_const_zero] at this
  linarith [mul_pos (mul_pos κ (mul_pos x.isOver.pos r)) ε0]

theorem eventually_sharp (c1 : 1 ≤ c) (price : c ^ 2 * m ≤ C) (lt : ((S.surf.map f).padVol X τ - m) / 2 + e < δ) :
    ∀ᶠ q in l, 0 < q.1.rank → 0 < q.2 → ∀ M ε, Q.IsLattice Q.w (X * sysOver S f q.1) M →
      ∑ i, (M.map red).deficit (Q.above (U i)) (q.2 * μ i) ≤ q.2 * (X.rank * q.1.rank) * ε → ∀ i,
        (M.map red).hull (Q.above (U i)) (q.2 * (c ^ 2 * μ i)) ≤ q.2 * (X.rank * q.1.rank) * (volume.real (U i) * μ i + (c + 1) * (ε + δ)) ∧
        (1 < c → 0 < μ i → (M.map red).MultLE (Q.above (U i)) (q.2 * (c ^ 2 * μ i)) (X.rank * q.1.rank * ((ε + δ) / ((c - 1) * μ i)))) := by
  filter_upwards [Q.eventually_bogomolov u d k t x deg p mean (Λ := fun i => c ^ 2 * μ i) c1 (fun i => mul_nonneg (sq_nonneg c) (p i))
    (by simp [← mean, mul_sum, mul_left_comm]) price lt] with q h r κ M ε lat le i
  have h := (single_le_sum (fun j _ => sub_nonneg.2 (Samp.hull_mono _ _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (p j) (one_le_pow₀ c1)) κ.le))) (mem_univ i)).trans (h r κ M lat)
  grw [le] at h
  refine ⟨?_, fun c1 m0 => Samp.multLE_of_hull (Λ := q.2 * μ i) ?_ (by gcongr; exact lt_mul_of_one_lt_left m0 (one_lt_pow₀ c1 two_ne_zero))⟩
  · have := (M.map red).deficit_nonneg (Q.above (U i)) (q.2 * μ i)
    rw [deficit_above lat.fibreRank (u i), Sys.rank_mul, rank_sysOver] at this; linarith
  · have := sub_pos.2 c1
    rw [← sub_le_iff_le_add']; refine h.trans_eq ?_; field_simp; ring

end
end Quadrics
end RankTwoForms.Points
