import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.Theorems
import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {E B B' R R' ι ι' κ J : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {y : Pt B} {K : Set (Pt B)} {U V : Set (Pt R)} {t u f h ψ ψ' : Pt R → ℝ≥0∞} {n m c ε : ℝ≥0} {r : ℝ} {x : Pt R}

namespace Pt

theorem Anchored.isAnchored (h : Anchored K) (m : y ∈ K) : y.IsAnchored := ⟨h.mono (singleton_subset_iff.2 m)⟩
instance isAnchored_ground : (ground E).IsAnchored := (anchored_above (.id (𝒪 E))).isAnchored (comap_id _)
theorem IsAnchored.of_comap {φ : B →ᵣ R} [h : y.IsAnchored] (e : x.comap φ = y) : x.IsAnchored := (h.out.preimage φ).isAnchored e

theorem isAnchored_scale (y : Pt B) [h : y.IsAnchored] (p : 0 < r) : (y.scale r).IsAnchored :=
  ⟨fun s s' q l => (h.out (s / r) (s' / r) (by positivity) (by gcongr)).imp fun _ w _ e => e ▸ (within_scale p).2 (w y rfl)⟩

end Pt

namespace Precedes

variable {a b : E} {s : ℝ}

theorem rks_le (h : Precedes a b) (s) : rks s b ≤ rks s a := by obtain e | e := h s <;> simp [e]
theorem rks_eq_one (h : Precedes a b) (l : len b < .ofReal s) : rks s a = 1 := (h s).resolve_right fun e => l.not_ge (le_len (le_v_of_rks e))

theorem rks_eq_zero (h : Precedes a b) (p : 0 ≤ s) (l : .ofReal s < len a) : rks s b = 0 :=
  (h s).resolve_left fun e => l.not_ge (len_eq_lenTo e ▸ ENNReal.ofReal_le_ofReal (lenTo_le p a))

theorem le_v (h : Precedes a b) (i : 0 ≤ v b) (l : .ofReal s ≤ len a) : s ≤ v b := le_v_iff_rks.2 fun r k =>
  (lt_or_ge r 0).elim (rks_eq_zero_of_le (r := 0) i) fun p => h.rks_eq_zero p (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 k).trans_le l)

theorem len_le {a b : R} (h : Precedes (x a) (x b)) : x.len a ≤ x.len b := by simpa using len_le_of_rks fun s _ => h.rks_le s

theorem of_within (w : Within r s a) (l : s ≤ v b) : Precedes a b := fun t => (le_or_gt s t).imp w.rks_eq_one (rks_eq_zero_of_le l)

end Precedes

namespace Variety

section
variable (Z : Variety B R ι) (y) (i : ι)

include Z in
theorem hasConst : HasConst R := have := Z.hasConst_base; Z.serves.hasConst

theorem exists_depth_eq : ∃ (c : ℝ≥0) (ξ : R), Z.depth i = fun x : Pt R => c * x.len ξ := by
  obtain ⟨ξ, n, -, h⟩ := Z.exists_params i
  refine ⟨(n 0)⁻¹, ξ 0, funext fun x => ?_⟩
  rw [(h 0).1.len_eq, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (h 0).1.pos.ne', ENNReal.coe_one, one_mul]

theorem isPot_depth : IsPot U (Z.depth i) := let ⟨_, _, e⟩ := Z.exists_depth_eq i; e ▸ (IsPot.len _).const_mul ENNReal.coe_ne_top

@[fun_prop] theorem continuous_depth : Continuous (Z.depth i) := by
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨(Z.isPot_depth i).lowerSemicontinuous, fun x b l => ?_⟩
  obtain ⟨r, l, b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 l
  obtain ⟨d, e, l⟩ := ENNReal.lt_iff_exists_coe.1 l
  obtain ⟨ξ, n, t, h⟩ := Z.exists_params i
  obtain ⟨j, k⟩ := (((t.comp (tendsto_add_atTop_nat 1)).mul_const d).eventually_lt (t.mul_const r) (by simpa using l)).exists
  have : x.lenTo (n j * r : ℝ≥0) (ξ (j + 1)) < (n j * r : ℝ≥0) := by
    have := x.lenTo_le_len (n j * r : ℝ≥0) (ξ (j + 1))
    rw [(h _).1.len_eq, e, ← ENNReal.coe_mul, ENNReal.ofReal_le_coe] at this
    exact this.trans_lt k
  filter_upwards [(Pt.continuous_lenTo _ _).continuousAt.eventually (gt_mem_nhds this)] with z w
  refine lt_trans (not_le.1 fun q => w.ne ?_) b
  rw [← Pt.lenTo_hom]
  refine lenTo_eq_self (by positivity) (((h j).2.2 z).le_v (by simp) ?_)
  rw [Pt.len_hom, (h j).1.len_eq, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]; gcongr

@[fun_prop] theorem measurable_depth : Measurable (Z.depth i) := (Z.continuous_depth i).measurable

theorem measurableSet_space : MeasurableSet (Z.space y) :=
  measurableSet_setOfPred.2 <| (Pt.measurable_comap Z.alg (measurableSet_singleton y)).mem.and (.forall fun i => by fun_prop)

theorem depth_scale (p : 0 < r) (x : Pt R) : Z.depth i (x.scale r) = .ofReal r * Z.depth i x := by
  obtain ⟨c, ξ, e⟩ := Z.exists_depth_eq i
  simp only [e, x.len_scale p, mul_left_comm]

theorem scale_mem_space (p : 0 < r) : x.scale r ∈ Z.space (y.scale r) ↔ x ∈ Z.space y := by
  have : LeftInverse (Pt.scale r⁻¹) (Pt.scale r : Pt B → Pt B) := fun y => by simp [y.scale_scale (inv_pos.2 p) p, p.ne']
  simp [mem_space, Z.depth_scale _ p, x.comap_scale p, this.injective.eq_iff, p]

theorem mapsTo_scale (p : 0 < c) : MapsTo (Pt.scale c⁻¹) (Z.space (y.scale c)) (Z.space y) := fun x m =>
  (Z.scale_mem_space y (r := c) p).1 (by simpa [x.scale_scale (c := c) (c' := (c : ℝ)⁻¹) p (by positivity), p.ne'] using m)

end

variable {Z : Variety B R ι} {i : ι}

namespace Coord

protected theorem depth (i) : Z.Coord y (Z.depth i) := by
  obtain ⟨ξ, n, t, h⟩ := Z.exists_params i
  refine (divisor (b := ξ) ⟨fun j => (h j).2.1 y, fun j x _ => (h j).2.2 x⟩).congr fun x _ =>
    iSup_eq_of_tendsto (monotone_nat_of_le_succ fun j => ((h j).2.2 x).len_le) ?_
  simpa [(h _).1.len_eq] using ENNReal.Tendsto.mul_const (b := Z.depth i x) (ENNReal.tendsto_coe.2 t) (by simp)

theorem scalar {a : R} (h : ∀ g : 𝔖, g • a = a) : Z.Coord y fun x => x.len a := by
  refine (divisor (b := fun _ => a) ⟨fun _ => .of_dvd (.of_fixed h) (.of_fixed h) (.of_fixed h) dvd_rfl, fun _ x _ => ?_⟩).congr fun _ _ => iSup_const
  by_cases z : x a = 0
  · exact fun s => .inr (by rw [z, rks_zero])
  obtain ⟨s, w⟩ := exists_within_of_divides z fun g => by simp only [← 𝒪.coe_smul, ← map_smul, h]; rfl
  exact .of_within w w.le

protected theorem zero : Z.Coord y fun _ => 0 := by simpa using scalar (Z := Z) (y := y) smul_one

protected theorem const [k : y.IsAnchored] (c : ℝ≥0) : Z.Coord y fun _ => c := by
  obtain ⟨s, m, i, t⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  choose b w using fun n => k.out _ _ (i n).1.le (m n.lt_succ_self)
  have w' n x (h : x ∈ Z.space y) := (Pt.within_comap _ x).1 (w n _ h.1)
  refine ((divisor (b := fun n => Z.alg (b n)) ⟨fun n => .alg (w n y rfl) (w _ y rfl).le,
    fun n x h => .of_within (w' n x h) (w' _ x h).le⟩).const_mul c).congr fun x h => ?_
  suffices ⨆ n, x.len (Z.alg (b n)) = 1 by simp [this]
  simp only [← Pt.len_hom, ← ENNReal.ofReal_one]
  exact le_antisymm (iSup_le fun n => (w' n x h).len_le.trans (ENNReal.ofReal_le_ofReal (i _).2.le))
    (le_of_tendsto' (ENNReal.tendsto_ofReal t) fun n => le_iSup_of_le n (le_len (w' n x h).le))

theorem sum {s : Finset J} {h : J → Pt R → ℝ≥0∞} (k : ∀ j ∈ s, Z.Coord y (h j)) : Z.Coord y fun x => ∑ j ∈ s, h j x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction h (Z.Coord y) (fun _ _ => add) Coord.zero k

theorem isPot (k : Z.Coord y h) : IsPot (Z.space y) h := by
  induction k with
  | @divisor b d =>
    refine (IsPot.iSup (K := ⋂ (n) (s), {x | x.lenTo s (b n) ≤ x.lenTo s (b (n + 1))}) ?_ (fun _ => .len _) fun x m => ?_).mono fun x m => ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    · exact monotone_nat_of_le_succ fun n => iSup_mono fun s => ENNReal.ofReal_le_ofReal (mem_iInter₂.1 m n s)
    · exact mem_iInter₂.2 fun n s => by simpa using lenTo_le_of_rks (s := s) fun r _ _ => (d.precedes n x m).rks_le r
  | add _ _ a b => exact a.add b
  | const_mul _ c a => exact a.const_mul ENNReal.coe_ne_top
  | congr _ e a => exact a.congr e

theorem scale (k : Z.Coord y h) (p : 0 < c) : Z.Coord (y.scale c) fun x => c * h (x.scale c⁻¹) := by
  have q : 0 < (c : ℝ)⁻¹ := by positivity
  induction k with
  | @divisor b d =>
    refine (divisor (b := b) ⟨fun n => (d.divides n).scale p, fun n x m s => ?_⟩).congr fun x _ => ?_
    · simpa [x.rks_scale q, p.ne'] using d.precedes n _ (Z.mapsTo_scale y p m) (s / c)
    · simp [x.len_scale q, ENNReal.mul_iSup, ENNReal.ofReal_inv_of_pos (x := c) p, ENNReal.mul_inv_cancel_left, p.ne']
  | add _ _ a b => simpa only [mul_add] using a.add b
  | const_mul _ d a => simpa only [mul_left_comm (d : ℝ≥0∞)] using a.const_mul d
  | congr _ e a => exact a.congr fun x m => congrArg _ (e (Z.mapsTo_scale y p m))

end Coord
end Variety
end QuaternionForms
