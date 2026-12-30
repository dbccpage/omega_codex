import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.HammingSubspaces
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.ExactSequencesOfPowers
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Basic

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology SubsystemClass
variable {Ω : Lin} [Tensor Ω] {ι : Type} [Fintype ι] {V : Variety Ω ι} {S : Multiset (SubsystemClass Ω)} {u k : ℕ → ℕ} {t β γ ε : ℝ} {m l : ℕ} {Z : Sys Ω}

local notation "d" => Fintype.card ι
local notation "𝒩" => (Ultrafilter.toFilter (hyperfilter ℕ))

def around (S : Multiset (SubsystemClass Ω)) (β : ℝ) (m : ℕ) : SubsystemClass Ω := among (m • S) ⌈β * m⌉₊

@[simp] theorem whole_around : (around S β m).whole = (S.map whole).prod ^ m := by simp [around, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem around_anti (l : γ ≤ β) : around S β m ≤ around S γ m := among_anti _ (by gcongr)

theorem around_smul : around (l • S) (β * l) m = around S β (l * m) := by simp [around, mul_assoc, mul_nsmul]

theorem share_among_zero (h : ∀ X ∈ S, X.Over V.const V.field) : (among S 0).share = 1 := by
  have := (over_among h 0).whole.pos
  obtain ⟨α, _, X, L, s, -, -, rfl, -⟩ := exists_layout S 0
  simpa [L.among_eq, Layout.words] using this.ne'

variable (V S β) in
structure Seed : Prop where
  isOver : ∀ X ∈ S, X.Over V.const V.field
  fixed : V.family.Rational fun _ => (S.map whole).prod
  pos : 0 < β
  share : Tendsto (fun m => (around S (3 * β) m).share) atTop (𝓝 1)

theorem over_around (h : ∀ X ∈ S, X.Over V.const V.field) (γ m) : (around S γ m).Over V.const V.field :=
  over_among (fun X x => h X (Multiset.mem_of_mem_nsmul x)) _

theorem tendsto_share_around (h : ∀ X ∈ S, X.Over V.const V.field) {X} (x : X ∈ S) (p : 0 ≤ γ) (l : γ < X.share) :
    Tendsto (fun m => (around S γ m).share) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_binTail_one X.share_nonneg (h X x).share_le_one l
    (.of_forall fun m => (Nat.ceil_lt_add_one (a := γ * m) (by positivity)).le)) tendsto_const_nhds (fun m => ?_) fun _ => (over_around h ..).share_le_one
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem x
  have := share_mono (among_mul_le (m • {X}) (m • S) ⌈γ * m⌉₊ 0)
  rwa [← smul_add, SubsystemClass.share_mul, share_among_zero (V := V) fun Y y => h Y (Multiset.mem_cons_of_mem (Multiset.mem_of_mem_nsmul y)), mul_one,
    Multiset.nsmul_singleton, among_replicate, (h X x).share_hamming] at this

namespace Seed
variable (h : Seed V S β)
include h

theorem smul (p : 0 < l) : Seed V (l • S) (β * l) :=
  ⟨fun X x => h.1 X (Multiset.mem_of_mem_nsmul x), by simpa only [Multiset.map_nsmul, Multiset.prod_nsmul] using! h.fixed.pow l, mul_pos h.pos (by positivity),
    by simpa only [← mul_assoc, around_smul] using! h.share.comp (tendsto_id.const_mul_atTop' p)⟩

theorem tendsto_share (l : γ ≤ 3 * β) : Tendsto (fun m => (around S γ m).share) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h.share tendsto_const_nhds (fun _ => share_mono (around_anti l)) fun _ => (over_around h.1 ..).share_le_one

theorem le : β ≤ 3 * β := by linarith [h.pos]

variable [Complete Ω]

theorem covers (t0 : 0 < t) (m0 : 0 < m) (big : t < (around S β m).share) (l : γ ≤ β * (1 + (1 - t) ^ 2)) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Sys.Covers V.const ε (around S γ k).sub ((around S β m).sub ^ ⌈t ^ 2 / m * k⌉₊) := by
  have o := over_around h.1
  have t1 := big.trans_le (o ..).share_le_one
  have b := h.pos
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨q, lo, hi⟩ : ∃ q : ℕ → ℕ, (∀ k : ℕ, t * k ≤ q k * m) ∧ ∀ k, q k * m ≤ t * k + m :=
    ⟨fun k => ⌈t * k / m⌉₊, fun k => (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), fun k => by
      grw [Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field_simp)⟩
  have tq : Tendsto q atTop atTop := tendsto_natCast_atTop_iff.1 ((tendsto_atTop_mono lo (cast.const_mul_atTop t0)).atTop_of_mul_const₀ (by positivity))
  have rest : ∀ᶠ k : ℕ in atTop, q k * m ≤ k ∧ 2 * (1 - t) / 3 * k ≤ (k - q k * m : ℕ) := by
    filter_upwards [(cast.const_mul_atTop (sub_pos.2 t1)).eventually_ge_atTop (3 * m)] with k l
    have : q k * m ≤ k := by rify; linarith [hi k, m.cast_nonneg (α := ℝ)]
    exact ⟨this, by push_cast [this]; linarith [hi k]⟩
  have tr : Tendsto (fun k => k - q k * m) atTop atTop :=
    tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ (rest.mono fun _ h => h.2) (cast.const_mul_atTop (by linarith)))
  have ts := (tendsto_binTail_one (share_nonneg _) (o ..).share_le_one big (.of_forall fun m => (Nat.ceil_lt_add_one (a := t * m) (by positivity)).le)).comp tq
  simp only [← (o ..).share_hamming] at ts
  filter_upwards [rest, ts.eventually_const_lt one_pos, (h.share.comp tr).eventually_const_lt one_pos,
    (ts.mul (h.share.comp tr)).eventually_const_lt (u := 1 - ε) (by simpa)] with k ⟨le, rest⟩ p p' share
  have x := (o β m).hamming (q k) ⌈t * q k⌉₊
  have y := o (3 * β) (k - q k * m)
  have c := Blocks.covers_of_le (x.mul y) (o γ k) <| (SubsystemClass.mul_le_mul (hamming_among_le ..) le_rfl).trans <| (among_mul_le ..).trans <| by
    rw [← mul_smul, ← add_smul, Nat.add_sub_cancel' le]
    refine among_anti _ (Nat.ceil_le.2 ?_)
    rw [Nat.cast_add, Nat.cast_mul]
    grw [← Nat.le_ceil, ← Nat.le_ceil, ← Nat.le_ceil, ← rest, l]
    nlinarith [mul_le_mul_of_nonneg_left (lo k) (mul_pos t0 b).le]
  rw [SubsystemClass.sub_mul] at c
  refine (((c.trans (Sys.covers_mul V.rich (Blocks.over_sub x p) (Blocks.over_sub y p'))).trans ((o β m).covers_hamming V.rich (t0.trans big) p)).trans
    (Powers.covers (Blocks.over_sub (o β m) (t0.trans big)) (Nat.ceil_mono ?_))).mono (by simp at share ⊢; linarith)
  field_simp; linarith [lo k]

variable [Nonempty ι]

theorem eventually_fixed : ∀ᶠ m : ℕ in atTop, (V.family.Rational fun _ => (around S β m).sub) ∧
    ∀ i, V.family.deg (fun _ => (around S β m).sub) i ≤ 2 * V.family.deg (fun _ => (S.map whole).prod) i * m := by
  filter_upwards [(h.tendsto_share h.le).eventually_const_lt one_half_lt_one] with m l
  have o := over_around h.1 β m
  refine ((h.fixed.pow m).of_share one_half_pos (.of_forall fun _ => ?_)).imp_right fun e i => (e i).trans_eq (by rw [deg_pow h.fixed]; ring)
  rw [Pi.pow_apply, ← whole_around (β := β)]
  exact ⟨⟨_, _, _, o.part, o.le, rfl, rfl⟩, (le_div_iff₀ o.whole.pos).1 l.le⟩

variable (top : Tendsto u 𝒩 atTop)
include top

theorem isPart (γ) : IsPart (V.family.scale u) fun i => around S γ (u i) :=
  ⟨.of_forall fun _ => over_around h.1 .., by simpa only [whole_around] using Powers.rational top h.fixed (Powers.tendsto_self top)⟩

theorem isIdeal (l : γ ≤ 3 * β) : IsIdeal (V.family.scale u) fun i => around S γ (u i) := ⟨h.isPart top γ, limShare_eq ((h.tendsto_share l).comp top)⟩

theorem exists_exact (t0 : 0 < t) (t1 : t < 1) (l : γ ≤ β * (1 + (1 - t) ^ 2)) : ∀ᶠ m : ℕ in atTop, ∃ Y, Exact V u Y ∧
    (V.family.scale u).Covers (fun i => (around S γ (u i)).sub) Y ∧ t ^ 2 • (m : ℝ)⁻¹ • (NS.cls (V.family.scale u) fun i => (around S β m).sub ^ u i) = NS.cls _ Y := by
  filter_upwards [h.eventually_fixed, (h.tendsto_share h.le).eventually_const_lt t1, eventually_gt_atTop 0] with m ⟨w, _⟩ big m0
  have r := (tendsto_nat_ceil_mul_div_atTop (a := t ^ 2 / m) (by positivity)).comp (tendsto_natCast_atTop_atTop.comp top)
  exact ⟨_, .pow top w r, fun ε e => top.eventually (h.covers t0 m0 big l e), (mul_smul ..).symm.trans (Powers.cls_eq top w r).symm⟩

theorem terms_le (t0 : 0 < t) (t1 : t < 1) (l : γ ≤ β * (1 + (1 - t) ^ 2)) : ∀ᶠ m : ℕ in atTop,
    t ^ 2 • (m : ℝ)⁻¹ • (NS.cls (V.family.scale u) fun i => (around S β m).sub ^ u i) ≤ NS.cls _ fun i => (around S γ (u i)).sub :=
  (h.exists_exact top t0 t1 l).mono fun _ ⟨_, y, c, e⟩ => e ▸ NS.mk_mono (c.cls_le (h.isIdeal top (l.trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by nlinarith) h.pos.le))).sub y.1)

theorem terms_le_add (e : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    (m : ℝ)⁻¹ • (NS.cls (V.family.scale u) fun i => (around S β m).sub ^ u i) ≤ (NS.cls _ fun i => (around S β (u i)).sub) + ε • NS.H _ := by
  set c := NS.cls (V.family.scale u) fun i => (around S β (u i)).sub
  have : ContinuousAt (fun t : ℝ => ‖(t ^ 2)⁻¹ • c - c‖) 1 := by fun_prop (disch := simp)
  obtain ⟨t, near, t0, t1⟩ := ((eventually_nhdsWithin_of_eventually_nhds (this.eventually_lt_const (u := ε) (by simpa))).and (Ioo_mem_nhdsLT one_pos)).exists
  filter_upwards [h.terms_le top t0 t1 (le_mul_of_one_le_right h.pos.le (by simp [sq_nonneg]))] with m l
  exact ((le_inv_smul_iff_of_pos (by positivity)).2 l).trans (sub_le_iff_le_add'.1 (NS.norm_le_iff.1 near.le).2)

variable (pos : ∀ i, 0 < u i) (z : V.family.Rational fun _ => Z)
include z

theorem vol_terms : ∀ᶠ m : ℕ in atTop, ((m : ℝ)⁻¹ • (NS.cls (V.family.scale u) fun i => (around S β m).sub ^ u i) + NS.cls _ fun i => Z ^ u i).vol =
    V.family.vol (V.family.cls fun _ => (around S β m).sub * Z ^ m) / m ^ d := by
  filter_upwards [h.eventually_fixed, eventually_gt_atTop 0] with m ⟨w, _⟩ m0
  rw [← Growth.vol_line (X := (around S β m).sub * Z ^ m) (w.mul (z.pow m)) (top.eventually_ge_atTop 1), div_eq_inv_mul, ← inv_pow, ← NS.vol_smul]
  simp only [mul_pow, pow_right_comm Z m]
  erw [NS.cls_mul (rational_line w u) ((rational_line z u).pow m)]
  rw [NS.cls_pow (rational_line z u), smul_add, inv_smul_smul₀ (by positivity)]

theorem eventually_vol_lt {v : ℝ} (l : ((NS.cls (V.family.scale u) fun i => (around S β (u i)).sub) + NS.cls _ fun i => Z ^ u i).vol < v) :
    ∀ᶠ m : ℕ in atTop, V.family.vol (V.family.cls fun _ => (around S β m).sub * Z ^ m) / m ^ d < v := by
  obtain ⟨ε, e, l⟩ := Degree.exists_small (fun ε => ((NS.cls (V.family.scale u) fun i => (around S β (u i)).sub) + (NS.cls _ fun i => Z ^ u i) + ε • NS.H _).vol)
    (b := v) (by rwa [zero_smul, add_zero]) (NS.continuous_vol_line ..)
  filter_upwards [h.vol_terms top z, h.terms_le_add top e] with m eq le
  refine eq ▸ lt_of_le_of_lt (NS.Nef.vol_mono (((NS.nef_cls _).smul (by positivity)).add (NS.nef_cls _))
    (((NS.nef_cls _).add (NS.nef_cls _)).add (NS.nef_H.smul e.le)) ?_) l
  grw [le, add_right_comm]

include pos

theorem vol_le {v : ℝ} (l : ∀ᶠ i in 𝒩, V.family.vol (V.family.cls fun _ => (around S β (u i)).sub * Z ^ u i) / u i ^ d ≤ v) :
    ((NS.cls (V.family.scale u) fun i => (around S β (u i)).sub) + NS.cls _ fun i => Z ^ u i).vol ≤ v := by
  have x := (h.isIdeal top h.le).sub
  obtain ⟨C, c⟩ := Finite.exists_le fun i => 2 * V.family.deg (fun _ => (S.map whole).prod) i + V.family.deg (fun _ => Z) i
  rw [← NS.cls_mul x (rational_line z u), NS.vol_mk]
  refine vol_le_of_terms (C := C) (x.mul (rational_line z u)) ?_
  filter_upwards [l, top.eventually h.eventually_fixed] with i l ⟨w, le⟩
  have := pos i
  rw [unit_scale _ pos, Variety.family_unit, one_mul]
  refine ⟨w.mul (z.pow _), fun j => (deg_mul w (z.pow (u i)) j).trans_le ?_, (div_le_iff₀ (by positivity)).1 l⟩
  grw [deg_pow z, le, ← c j]; linarith

theorem tendsto_terms (big : 0 < (NS.cls (V.family.scale u) fun i => Z ^ u i).vol) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • NS.cls (V.family.scale u) fun i => (around S β m).sub ^ u i) atTop (𝓝 (NS.cls _ fun i => (around S β (u i)).sub)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  have nef := (NS.nef_cls (𝓕 := V.family.scale u) fun i => (around S β (u i)).sub).add (NS.nef_cls fun i => Z ^ u i)
  obtain ⟨δ, d0, near⟩ := NS.diskant nef (big.trans_le ((NS.nef_cls _).vol_mono nef (le_add_of_nonneg_left (NS.cls_nonneg _)))) e
  have lo {v : ℝ} (l : v < ((NS.cls (V.family.scale u) fun i => (around S β (u i)).sub) + NS.cls _ fun i => Z ^ u i).vol) :
      ∀ᶠ m : ℕ in atTop, v < V.family.vol (V.family.cls fun _ => (around S β m).sub * Z ^ m) / m ^ d := by
    by_contra! no
    obtain ⟨u', mono, le⟩ := extraction_of_frequently_atTop (no.and_eventually (eventually_gt_atTop 0))
    have top' := mono.tendsto_atTop.mono_left Nat.hyperfilter_le_atTop
    obtain ⟨w, a, b⟩ := exists_between l
    exact b.not_ge (h.vol_le top pos z (top.eventually ((h.eventually_vol_lt top' z
      ((h.vol_le top' (le · |>.2) z (.of_forall (le · |>.1))).trans_lt a)).mono fun _ => le_of_lt)))
  filter_upwards [h.vol_terms top z, h.terms_le_add top d0, lo (sub_lt_self _ d0)] with m eq le lo
  simpa [dist_eq_norm] using near _ (((NS.nef_cls _).smul (by positivity)).add (NS.nef_cls _)) (by grw [le, add_right_comm]) (lo.le.trans eq.ge)

end Seed
end RankTwoForms.Hybrid
