import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.SharpPacking
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.LetterProducts
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericTubes
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate.Basic
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre RankTwoForms RankTwoForms.ValuedField Hodge Hodge.Variety
open Cell (image)
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {A : F.Sub Unit} {δ : ℝ} {Λ : Cell F}

def Near (Γ : Cell F) (A : F.Sub Unit) (δ : ℝ) : Prop := ∀ ⦃k : SubField F⦄ ⦃B : Fibre k⦄ (y : B.Rat) (w), Γ.order y w ≠ 0 → w.centre.gap y A ≤ δ

theorem Near.smul (h : Near Λ A δ) (t) : Near (.smul t Λ) A δ := fun _ _ y w n => h y w fun z => n (by simp [Cell.order, z])

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} [v.Pointed] {s : v.Stage} {ζ : Profile G}

theorem exists_near (top : v.field = ⊤) {𝒜 : Set (F.Sub Unit)} (f : 𝒜.Finite) (a : ∀ A ∈ 𝒜, s.field A) (d : 0 < δ) :
    ∃ (ζ : _) (Λ : Cell F), IsCell s ζ ∧ Λ.Valid v.variety.toPolarised ∧ Λ.Vanishes v ζ ∧ ∀ A ∈ 𝒜, Near Λ A δ := by
  have : ∀ᶠ u in 𝓝ˢ (s.level : Set G), ∀ A ∈ 𝒜, dist (v.act u A) A < δ / 2 := eventually_nhdsSet_iff_forall.2 fun u m => f.eventually_all.2 fun A k =>
    Metric.tendsto_nhds.1 ((v.act.continuous (s.le_field (a A k))).tendsto' u A (v.act_of_mem m (s.field_eq.le (a A k)))) _ (half_pos d)
  obtain ⟨ζ, z, small⟩ := ((thin_isCell s).and (s.level.thin_support this)).exists
  obtain ⟨Λ, valid, vanishes, C, c, h⟩ := Cell.exists_local v top (subset_interior_iff_mem_nhdsSet.1 z.small) f.isCompact (half_pos d)
  refine ⟨ζ, Λ, z, valid, vanishes, fun A m k B y w n => ?_⟩
  obtain ⟨θ, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 n)
  replace p := div_pos (ENNReal.ofReal_pos.1 p) c
  obtain ⟨u, mem, h⟩ := h y w _ p (by rw [mul_div_cancel₀ _ c.ne']; exact l.le)
  have one : w.centre.type (A, y.x (v.act u A)) ≤ δ / 2 := (red_le_excMod _ _ p).trans (h A m)
  grw [Pt.gap, w.centre.type_le A A _ (y.x (v.act u A)), one, excess_self₃, y.x.excess_spec_le, excess_le_dist₂, dist_comm, small mem A m]; simp

variable [SmallTileData G]

variable (v) in
def HasLists (Δ : Cell F) (r : ℕ) (a : Letters F) : Prop := ∃ (t : Finset (Question v)), ∃ 𝓑 ∈ faithful v.const,
  ∀ {F' : Lin} [Tensor F'] {k' : SubField F'} (e : SitedFieldEmbedding F F') (h) (B : Fibre k') [KeepsPackings (B.c.comp (e.toPoint.toPPoint v.const) h)],
    B.restrict e h ∈ 𝓑 → ∀ p : B.Rat → Prop,
    (∀ Y, ∃ y, p y ∧ Answers t (y.restrict e h).type ⊤ ∧ Answers t (y.restrict e h).type Y) →
      ∃ y : ℕ → B.Rat, (∀ i, p (y i)) ∧ B.Triangular (a.mapDomain (image e)) r fun i => (Δ.map e).order (y i)

theorem Packed.hasLists {σ : Shape F} {c : ℝ≥0} {N A' C} {ε : ℝ} {Δ : Cell F} {a b : Letters F} {x : ℝ≥0} (h : Packed v σ c N A' C ε) (pos : 0 ≤ ε)
    (tame : Tame v A δ) (near : Near Δ A δ) (order : ∀ {B : Fibre v.const} (y : B.Rat) (w), Δ.order y w ≤ c * w.ord σ.a σ.A (y.x σ.C))
    (spells : Spells v.variety (sys N A') b) {n : ℝ≥0} (big : n ≤ x * (1 - 2 * ε)) (le : x • b ≤ a) : HasLists v (.smul n Δ) σ.r a := by
  obtain ⟨t, h⟩ := h.exists
  obtain ⟨t', tame, sub⟩ := ((tame t).and (eventually_ge_atTop t)).exists
  obtain ⟨const, -, rank⟩ := Sys.over_sys.1 spells.finite.over
  refine ⟨t', _, h.and tame, fun e old B _ ⟨⟨vanish, unit⟩, tame⟩ p points => ?_⟩
  choose f mem top answers using points
  let Y (i : ℕ) : B.κ.Sub Unit := i.rec ⊤ fun _ Y => (f Y).x (e C) ⊓ Y
  have fair (i) : NearlyGenericIntersection t C (B.restrict e old) i (Y i) := by
    induction i with
    | zero => exact .nil
    | succ i h => exact h.cons ((f (Y i)).restrict e old) fun q m => answers _ q (sub m)
  refine ⟨fun i => f (Y i), fun _ => mem _, fun i lt => ⟨(x / (exc N A').toNNReal) • fun w => w.ord ((1 - ε) * exc N A') (e (N ⊓ A')) (B.c (e N) ⊓ Y i),
    ?_, inf_eq_zero_iff.2 fun w z => ?_, fun j l w => ?_⟩⟩
  · refine (spells.split e (a := 0) (t := x) old ?_).mono (by rw [zero_add, ← Finsupp.mapDomain_smul]; exact Finsupp.mapDomain_mono le)
    simpa [rank.not_ge] using (Order.sub (B := B) (N := e N) (A := e A') (r := (1 - ε) * exc N A') (old const) (inf_le_left (b := Y i))
      (by rw [e.excess_hom_eq]; nlinarith)).smul (x / (exc N A').toNNReal)
  · replace z := (order_map e old ..).symm.trans_ne z
    exact smul_eq_zero_of_right (x / (exc N A').toNNReal) ((w.restrict e old).ord_eq_zero.2 (unit i lt.le _ (fair i) _
      (tame _ _ _ (near.smul n _ _ z) (answers _))))
  have key := Upper.mul_le_ord (r := (1 - ε) * exc N A') fun θ p k => 
    vanish ((f (Y j)).restrict e old) (fun q m => top _ q (sub m)) (w.restrict e old) θ p k (B.c (e N) ⊓ Y i)
      (inf_le_right.trans ((antitone_nat_of_succ_le (f := Y) (fun _ => inf_le_right) l).trans inf_le_left))
  refine (order_map e old ..).trans_le (le_trans ?_ (mul_le_mul_right key ((x / (exc N A').toNNReal : ℝ≥0) : ℝ≥0∞)))
  rw [← mul_assoc, ENNReal.ofReal_coe_nnreal]
  refine mul_le_mul' ?_ (order ..)
  rw [← ENNReal.ofReal_coe_nnreal (p := x / _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (big.trans_eq (by simp only [NNReal.coe_div, Real.coe_toNNReal _ rank.le]; field_simp; ring)))

variable (v) in
structure Room (Λ : Cell F) (a₁ : Letters F) (m₁ : ℝ) where
  Δ : Cell F
  m : ℝ
  r : ℕ
  (a b : Letters F)
  heavy : HasStableMass v Δ m
  near {A : F.Sub Unit} {δ : ℝ} : Near Λ A δ → Near Δ A δ
  finite : a.Finite v.variety
  le₁ : a₁ ≤ a
  apart : b + Δ.letters ≤ a
  volume : a.cls v.variety ⬝ a.cls v.variety < r * m + m₁
  lists : HasLists v Δ r b

theorem Room.apart_map {a₁ m₁} (R : Room v Λ a₁ m₁) {F' : Lin} [Tensor F'] (e : SitedFieldEmbedding F F') :
    R.b.mapDomain (image e) + (R.Δ.map e).letters ≤ R.a.mapDomain (image e) := by
  rw [Cell.letters_map, ← Finsupp.mapDomain_add]; exact Finsupp.mapDomain_mono R.apart

theorem dist_room_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ q d : E} {x n a b : ℝ} (p : 0 ≤ x) (pos : 0 < n) (h : ‖q‖ ≤ n * a)
    (k : ‖d‖ ≤ n * b) : dist (x • ξ + (x / n) • q + n⁻¹ • d) ξ ≤ dist (x • ξ) ξ + x * a + b := by
  grw [dist_triangle _ (x • ξ), add_assoc (x • ξ), dist_self_add_left, norm_add_le, norm_smul_of_nonneg (by positivity),
    norm_smul_of_nonneg (by positivity), h, k]
  field_simp; linarith

theorem IsCell.room (z : IsCell v.tower ζ) (valid : Λ.Valid v.variety.toPolarised) (vanishes : Λ.Vanishes v ζ) (tame : Tame v A δ) (near : Near Λ A δ)
    {a₁ : Letters F} (finite : a₁.Finite v.variety) {m₁ : ℝ} (pos : 0 < m₁) : Nonempty (Room v Λ a₁ m₁) := by
  obtain ⟨X, b, spells, le, big⟩ := exists_spells finite
  have area := area_pos.2 z.ne_zero
  obtain ⟨η, e, close⟩ := Metric.eventually_nhds_iff.1 (((continuous_id.hodgeDot continuous_id).tendsto (v.variety.cls X)).eventually_lt_const
    (lt_add_of_pos_right _ (half_pos pos)))
  obtain ⟨D, d, norm⟩ := v.tower.exists_norm_le
  have limit : ContinuousAt (fun ε : ℝ => dist ((1 - 2 * ε)⁻¹ • v.variety.cls X) (v.variety.cls X) + (1 - 2 * ε)⁻¹ * (D * ε)) 0 := by fun_prop (disch := simp)
  obtain ⟨ε, p, small, half⟩ := ((limit.eventually_lt_const (u := η / 2) (by simpa)).and (eventually_lt_nhds one_half_pos)).exists_gt
  have packing := z.exists_packing spells.finite (show 0 < ε / 4 by positivity)
  dsimp only [id] at close
  generalize v.tower.variety.cls X ⬝ v.tower.variety.cls X = V at big close packing
  obtain ⟨K, gauge⟩ := z.exists_gauge valid vanishes p (by linarith) (sub_lt_self _ (show 0 < m₁ / 2 * ζ.area / V by positivity))
  have thin := ((tendsto_const_div_atTop_nhds_zero_nat (V / ζ.area)).sqrt.const_mul K).eventually_lt_const (u := η / 2) (by simpa)
  obtain ⟨r, packing, thin, many⟩ := (packing.and (thin.and (eventually_gt_atTop 0))).exists
  have τ : 0 < √(V / ζ.area / r) := by positivity
  have square : r * √(V / ζ.area / r) ^ 2 = V / ζ.area := by rw [Real.sq_sqrt (by positivity)]; field_simp
  generalize √(V / ζ.area / r) = t at τ square thin
  obtain ⟨n, packing, high⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const τ).eventually packing).and (eventually_gt_atTop 0)).exists
  obtain ⟨Q, N, A', Y, q, narrow, eq, new, defect, unit⟩ := packing n (le_of_eq (by field_simp at square ⊢; linarith))
  obtain ⟨g, heavy, light⟩ := gauge (n * t) (by positivity)
  have spelt := eq ▸ (spells.pow high).mul (.single q)
  obtain ⟨C, packed⟩ := g.packed spelt.finite.over new defect unit
  obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, (x : ℝ) = (1 - 2 * ε)⁻¹ := ⟨⟨_, inv_nonneg.2 (by linarith)⟩, rfl⟩
  have tube {A δ} (h : Near Λ A δ) : Near g.Δ A δ := fun _ _ y w n => h y w (g.tube y w n)
  have fin := ((spells.letters.smul x).add (Letters.Finite.single q (x / n))).add (heavy.valid.finite_letters.smul (n : ℝ≥0)⁻¹)
  refine ⟨.smul (n : ℝ≥0)⁻¹ g.Δ, _, r, x • b + Finsupp.single Q (x / n) + (n : ℝ≥0)⁻¹ • g.Δ.letters, x • b + Finsupp.single Q (x / n),
    ⟨heavy.valid, fun c l M => (heavy.fills c l M).scale (heavy.valid.map c) (by positivity)⟩, fun h => (tube h).smul _,
    fin, le_add_right (le_add_right (le.trans fun Y =>
      le_mul_of_one_le_left zero_le (by rw [← NNReal.coe_le_coe, hx]; exact (one_le_inv₀ (by linarith)).2 (by linarith)))), le_rfl,
    (close ?_).trans_eq ?_, packed.hasLists (x := x / n) p.le tame (tube near) g.order spelt (le_of_eq ?_) (le_of_eq ?_)⟩
  · have : ‖v.variety.cls Q‖ ≤ D * (n * ε) := (norm Q).trans (by grw [v.tower.nef_H.dot_le narrow, dot_smul, dot_smul, v.tower.H_dot_H]; gcongr; linarith)
    rw [map_add, map_add, map_smul, map_smul, cls_single, spells.cls]
    exact (dist_room_le (a := D * ε) (b := K * t) x.coe_nonneg (Nat.cast_pos.2 high) (by linarith) (by linarith)).trans_lt (by rw [← hx] at small; linarith)
  · push_cast; field_simp at square ⊢; linear_combination (m₁ - 2 * V) * square
  · have : 1 - 2 * ε ≠ 0 := by linarith
    push_cast [hx]; field_simp
  · simp [smul_smul, high.ne']

end SteinbergRankThree.Gauss.Lists
