import Gln.GaussianModel.FormsAsCovers.NearClass.CycleDegrees.PowerSums
import Gln.GaussianModel.FormsAsCovers.NearClass.CycleDegrees.Cycles

namespace FormsAsCovers.Near.Number

open Filter Tests Tests.Space Tests.Global Tests.Global.StructureSheafExamples Tests.Box Grand Grand.Limit FormsAsCovers.Tube NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step PairPlaces pair Realises Joined tropical)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open FormsAsCovers.Near.Cross (IsProfile)

variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {v : HeightOneSpectrum (𝓞 (Fld n))} {ψ ψ' : ℝ → ℝ} {σ : ℝ} {P : Type}

section

variable {m : ℕ} [Divisors P] {S : Set P} {c : P → Chain n} {d : P → Chain m} [HasField m] [FormsAsCovers.Graph.RankOne m] [FormsAsCovers.Graph.IsGauss (Fld m)]
  [IsPrincipalIdealRing (𝓞 (Fld m))] (h : AtPrime N S c d v) (K : Charts S c (fun p => graph (d p)) N)

def IsCycles (B : S → ℝ) (G : ℕ → Fin (frank n) × Fin (frank n) → S → ℝ) : Prop :=
  ∀ l, (K.patch (K.net.chart l)).IsSplit (B ⊓ (K.patch (K.net.chart l)).e) (G l)

include h

theorem exists_cycles (far : IsProfile ψ σ) : ∃ G, IsCycles K (strict N S c d ψ) G := Classical.skolem.1 fun l =>
  have e := (K.patch (K.net.chart l)).isLabel
  have pos : 0 ≤ strict N S c d ψ ⊓ _ := le_inf (fun _ => le_max_right ..) e.nonneg
  Patch.exists_split _ (inf_div (strict_concave K.units h.dets (fun p m => (h.finite p m).2) far.smooth far.compact).1 e.div) pos (.of_le pos inf_le_right)

theorem admits_far (pos : j ≠ 0) (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) :
    K.atlas.Admits {x | |spot x - (σ - j * step v)| ≤ 1 / 5} (strict N S c d ψ ⊓ Global.fibre S c v) 1 := by
  obtain ⟨_, -, O⟩ := h.isGood
  have two := Real.log_two_gt_d9
  have sp := FormsAsCovers.Graph.GraphBandOrders.step_pos (v := v)
  have long : Real.log 2 ≤ j * step v := O.two.trans (le_mul_of_one_le_left sp.le (Nat.one_le_cast_iff_ne_zero.2 pos))
  refine ⟨inf_div (strict_concave K.units h.dets (fun p m => (h.finite p m).2) near.smooth near.compact).1 (mem_div O.flat.1),
    le_inf (fun _ => le_max_right ..) O.nonneg, one_pos, fun o p (e : 0 < (K.patch o).e p) k (m : |spot (K.point o p) - _| ≤ _) => ?_⟩
  have le : duration (K.sees o p) ≤ graph (d p) (spot (K.point o p)) :=
    h.duration_le (x := K.basis o p) (mul_mem o.2 ((K.isChart o).linear e)) ((K.isChart o).stays e)
  have main : (K.patch o).main p = graph (d p) (spot (K.point o p)) - duration (K.sees o p) := (K.isChart o).main e
  have core : (K.patch o).e p = duration (K.sees o p) - (c p).zp N := by rw [(K.of_core e k).1, view_zParameter]
  change min _ _ ≤ 1 * ((K.patch o).e p + (K.patch o).main p)
  obtain q | q := le_or_gt (min (strict N S c d ψ p) (Global.fibre S c v p)) 0
  · linarith
  rw [lt_min_iff] at q
  have zero := O.level p q.2
  have eq : strict N S c d ψ p = band (d p) ψ := by have := q.1; simp only [strict, zero] at this ⊢; clear * - this; grind
  obtain ⟨t, n⟩ : ∃ t, graph (d p) t * ψ t ≠ 0 := not_forall.1 fun z => by simp [eq, band, z] at q
  obtain ⟨n, n'⟩ := mul_ne_zero_iff.1 n
  have single : band (d p) ψ = graph (d p) t * ψ t := tsum_eq_single t fun r => not_imp_comm.1 fun o => graph_apart (h.dets.fixed p) (left_ne_zero_of_mul o) n
    (by rw [abs_lt]; constructor <;> linarith [abs_le.1 (near.near t n'), abs_le.1 (near.near r (right_ne_zero_of_mul o))])
  have e₁ := single.trans_le (mul_le_of_le_one_right (FormsAsCovers.Graph.graph_nonneg ..) (mem t).2)
  have e₂ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show -t ≤ -spot (K.point o p) by linarith [abs_le.1 m, abs_le.1 (near.near t n')]))
    (mul_nonneg ((c p).fieldMirror.zFin_nonneg v) sp.le)
  have e₃ := (h.mass n).2
  rw [core, main, zero, eq, sub_zero, add_sub_cancel, one_mul]
  refine le_trans ?_ (h.mass (((K.isChart o).stays e).duration_pos.trans_le le).ne').1
  generalize Real.exp (-t) * _ = a, Real.exp (-spot _) * _ = b at e₂ e₃
  clear * - e₁ e₂ e₃; grind

theorem hasSum_bands (pos : j ≠ 0) (near : IsProfile ψ σ) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) (far : IsProfile ψ' (σ - j * step v)) (mem' : ∀ t, ψ' t ∈ Set.Icc 0 1)
    {f g : Lattices n N → ℝ} (rf : K.net.Rapid {x | |spot x - σ| ≤ 1 / 5} f) (rg : K.net.Rapid {x | |spot x - (σ - j * step v)| ≤ 1 / 5} g) {G}
    (split : IsCycles K (strict N S c d ψ') G) :
    letI Z := strict N S c d ψ ⊓ Global.fibre S c v
    letI B (p : S) := band (d p) ψ'
    ∀ᶠ T in (space S).rich, ∀ F : T.Formal (Global.fibre S c v + B), F.In (T.LiesOn Z) → ∀ a χ x, T.IsTest (T.LiesOn Z) a χ →
      HasSum (fun l => degree F (K.patch (K.net.chart l)) (K.atlas.weight (K.net.chart l) (K.net.part l * g)) (G l) (T.act x (K.net.test T f Z χ)))
        (F.signed B (T.act x (K.net.test T g Z (K.net.test T f Z χ)))) := by
  obtain ⟨⟨H, _, bounded⟩, _, -, O⟩ := And.intro K.net_bounded h.isGood
  have fin (p m) := (h.finite p m).2
  have short {ψ σ} (near : IsProfile ψ σ) (t) (m : t ∈ {t | |t - σ| ≤ 1 / 5}) (r) (n : ψ r ≠ 0) : |r - t| < Real.log 2 := by
    rw [abs_lt]; constructor <;> linarith [abs_le.1 m.out, abs_le.1 (near.near r n), Real.log_two_gt_d9]
  have b := K.admits h.dets fin h.tropical near.smooth near.compact (fun t => (mem t).2) (short near)
  have b₂ := K.admits h.dets fin h.tropical far.smooth far.compact (fun t => (mem' t).2) (short far)
  have b' := admits_far h K pos near mem
  obtain ⟨-, a, cv, ea⟩ := strict_concave (N := N) K.units h.dets fin near.smooth near.compact
  replace cv : (space S).ConvexOn {p | 0 < (strict N S c d ψ ⊓ Global.fibre S c v) p} (-(strict N S c d ψ ⊓ Global.fibre S c v)) :=
    ⟨_, (space S).sup_mem cv O.flat.2, fun p q => by simp [← @ea p (lt_min_iff.1 q.out).1, neg_inf]⟩
  have pB (p : S) : 0 ≤ band (d p) ψ' := tsum_nonneg fun t => mul_nonneg (FormsAsCovers.Graph.graph_nonneg ..) (mem' t).1
  have := hasSum_cycles K.net (Ω := Global.fibre S c v + fun p : S => band (d p) ψ') bounded b' cv rg (band_mem_div h.dets fin far.smooth far.compact).1 b₂.nonneg
    (fun p => max_le (sub_le_self _ ((c p).fibreWeight_nonneg N)) (pB p)) (fun p q => le_max_of_le_left (by rw [O.level p (lt_min_iff.1 q).2, sub_zero]))
    ⟨1, zero_le_one, fun p => (abs_of_nonneg (pB p)).trans_le ((le_add_of_nonneg_left (O.nonneg p)).trans (one_mul _).ge)⟩ split
    fun l => ⟨b₂.div, inf_le_left, 1, zero_le_one, fun p e ne => by
      rw [Atlas.weight_eq (K.net.part_smooth l rg.smooth) e] at ne
      have m := rg.support (right_ne_zero_of_mul ne)
      have x := b₂.le _ p e (K.net.part_core l _ ne) m
      have y := (K.band_eq_graph_mul₂ h.dets h.tropical e (short far _ m)).2.1
      change _ ≤ 1 * ((K.patch _).e p + (K.patch _).main p) at x
      change _ - min _ ((K.patch _).e p) ≤ 1 * (K.patch _).main p
      clear * - x y; grind⟩
  filter_upwards [this, K.net.isTest bounded ⟨b'.div, b'.nonneg, b.pos, fun i p e c s => inf_le_left.trans (b.le i p e c s)⟩ cv rf] with T k ⟨_, t⟩ F on a χ x test
  exact k F on _ _ x (t a χ test).2

end

variable [FormsAsCovers.Graph.IsGauss (Fld n)] [PairPlaces n P] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n}

theorem main (h : Realises P J.numbers (tropical n)) (K : Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N)
    (three : 3 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ) (ne : φ ≠ 0) :
    ∃ (σ I : ℝ), I ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 (Fld n))) (α : Fin (frank n) → ℂ) (j : ℕ), (N : 𝓞 (Fld n)) ∉ v.asIdeal → HasSatake v φ α → j ≠ 0 →
      letI S := {p : P | (pair p).chain.z = 0}
      letI W := strict N S (fun p => (pair p).chain) (fun p => (pair p).det) (wide σ)
      letI ψ (t) := wide σ (t + j * step v)
      letI z := Global.fibre S (fun p => (pair p).chain) v
      ∃ G, IsCycles K (strict N S (fun p => (pair p).chain) (fun p => (pair p).det) ψ) G ∧ ∀ Q : Sheaves S → Prop, (∀ᶠ T in (space S).rich, Q T) →
        ∃ (T : Sheaves S) (χ : _) (O : T.Formal z) (F : T.Formal (z + fun p : S => band (pair p.1).det ψ)), Q T ∧ IsTrue χ v W O F ∧
          HasSum (fun l => ∑ c ∈ {1, Complex.I}, degree F (K.patch (K.net.chart l))
              (K.atlas.weight (K.net.chart l) (K.net.part l * weight N φ fun t => c * narrow σ (t + j * step v))) (G l)
              (T.act (T.todd W) (K.net.test T (weight N φ fun t => c * narrow σ t) (W ⊓ z) χ)))
            (I * step v * √v.asIdeal.absNorm ^ ((frank n - 1) * j) * (∑ i, α i ^ j).re) := by
  obtain ⟨σ, I, big, number⟩ := exists_number h K three tame cusp ne
  refine ⟨σ, I, big, fun v α j good satake pos => ?_⟩
  have A := Cross.atPrime (S := {p : P | (pair p).chain.z = 0}) (fun _ => id) (fun p _ => h.mem p) good
  have near := isProfile_bump (wide σ) le_rfl
  have far := isProfile_shift near (j * step v)
  have r := isProfile_bump (narrow σ) (by norm_num [narrow])
  have mem (t) : wide σ t ∈ Set.Icc 0 1 := ⟨(wide σ).nonneg, (wide σ).le_one⟩
  have rapid {ρ σ} (r : IsProfile ρ σ) (c : ℂ) := (Cross.isWeight_turn tame (r.smooth.of_le (by simp)).locallyLipschitz r.compact c).rapid K
    (Z := {x | |spot x - σ| ≤ 1 / 5}) (Cusp.support_weight.trans fun x (n : c * ρ _ ≠ 0) => r.near _ (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul n)))
  obtain ⟨G, split⟩ := exists_cycles A K far
  have each (c) := hasSum_bands A K pos near mem far (fun _ => mem _) (rapid r c) (rapid (isProfile_shift r _) c) split
  refine ⟨G, split, fun Q q => ?_⟩
  obtain ⟨T, χ, O, F, ⟨q, k⟩, t, e⟩ := number v α j good satake pos _ (q.and ((eventually_all_finset {1, Complex.I}).2 fun c _ => each c))
  exact ⟨T, χ, O, F, q, t, e ▸ hasSum_sum fun c m => k c m F t.liesOn 1 χ _ (t.complexes.isTest _)⟩

end FormsAsCovers.Near.Number
