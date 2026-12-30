import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.NearTestBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.NodeSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Fitting

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Finset
open RamanujanBound.Statement (IsCuspForm HasSatake)
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss base)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place DegOne pnorm)

variable {P : Type} [Divisors P] {n N : ℕ} (d : ℕ) [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)]
  {pr : P → Pair n} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Place (Fld n) → Fin (frank n) → ℂ} {f : Lattices n N → ℝ} {η c : ℝ} {V W D : P → ℝ}
  {s S : Finset (Place (Fld n))} {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} (G : Summit.Cover.Graphs (n := base n) Fr fun p => (pr p).det)

set_option linter.unusedSectionVars false

structure IsFarBandMeetingOverPrimes (s : Finset (Place (Fld n))) (θ : Y → ℝ) (L w : ℝ) (V D : P → ℝ) : Prop where
  div : D ∈ (whole P).Div
  nonneg : 0 ≤ D
  le : ∃ c ≥ 0, ∀ p, 0 < V p → D p ≤ c * ∑ 𝔭 ∈ s, leg pr 𝔭 p
  node {𝔭 : Place (Fld n)} {j : ℕ} : |j * step 𝔭 - L| ≤ w → 𝔭 ∈ s ∧ (whole P).FlatOn {p | 0 < V p ∧ 0 < special pr 𝔭 p} D ∧
    ∀ p, 0 < V p → 0 < leg pr 𝔭 p → D p = G.order p (Y.shift (Y.real L) θ)

theorem inf_leg {p 𝔭} (le : D p ≤ c * ∑ 𝔭 ∈ s, leg pr 𝔭 p) (m : 𝔭 ∈ s) (q : 0 < leg pr 𝔭 p) : (D ⊓ c • leg pr 𝔭) p = D p :=
  min_eq_left (le.trans_eq (congrArg _ (sum_legs_eq m q)))

theorem isPart_inf (h : IsFamily pr) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (hc : 0 ≤ c) (𝔭) : Period.IsPart (whole P) (D ⊓ c • leg pr 𝔭) (leg pr 𝔭) :=
  have n : 0 ≤ D ⊓ c • leg pr 𝔭 := le_inf pos (smul_nonneg hc leg_nonneg)
  ⟨inf_div div (Submodule.smul_mem _ c (isInside_leg h 𝔭).div), n, below_of_le n c fun _ => min_le_right ..⟩

theorem OnBand.res_glued (band : OnBand pr η W) (h : IsFamily pr) (v : V ∈ (whole P).Div) (sub : V ≤ W) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (hc : 0 ≤ c)
    (le : ∀ p, 0 < V p → D p ≤ c * ∑ 𝔭 ∈ s, leg pr 𝔭 p) : ∀ᶠ T in (whole P).rich, ∀ ⦃t u M⦄, Glues pr T s t u → T.LiesOn V M →
      T.res D u M = ∑ 𝔭 ∈ s, T.res (D ⊓ c • leg pr 𝔭) (t 𝔭) M := by
  have part := isPart_inf h div pos hc
  have legs 𝔭 := (isInside_leg h 𝔭).div
  obtain ⟨k, hk, meets⟩ : ∃ k ≥ 0, ∀ 𝔭 ∈ s, ∀ p, min (V p) (leg pr 𝔭 p) ≤ k * special pr 𝔭 p := ((eventually_ge_atTop 0).and <| s.eventually_all.2 fun 𝔭 _ =>
    have ⟨k, _, le⟩ := band.meets 𝔭
    (eventually_ge_atTop k).mono fun _ l p => (min_le_min_right _ (sub p)).trans ((le p).trans (mul_le_mul_of_nonneg_right l (special_nonneg p)))).exists
  have cases p : (∃ 𝔭 ∈ s, 0 < leg pr 𝔭 p) ∨ ∀ 𝔭 ∈ s, leg pr 𝔭 p ≤ 0 := by grind
  have eq p (q : 0 < V p) : D p = (∑ 𝔭 ∈ s, D ⊓ c • leg pr 𝔭) p := by
    rw [Finset.sum_apply]
    obtain ⟨𝔭, m, l⟩ | zero := cases p
    · rw [sum_eq_single_of_mem 𝔭 m fun 𝔮 _ ne => zero_of_below (part 𝔮).below (not_lt.1 fun k => ne (eq_of_legs k l)), inf_leg (le p q) m l]
    · rw [sum_eq_zero fun 𝔭 m => zero_of_below (part 𝔭).below (zero 𝔭 m)]
      exact ((le p q).trans (mul_nonpos_of_nonneg_of_nonpos hc (sum_nonpos zero))).antisymm (pos p)
  filter_upwards [s.eventually_all.2 fun 𝔭 _ => eventually_div (part 𝔭).div,
    eventually_res_congr v div (sum_mem fun 𝔭 _ => (part 𝔭).div) pos (sum_nonneg fun 𝔭 _ => (part 𝔭).nonneg) eq,
    FormsAsCovers.Near.eventually_liesOn (S := ∑ 𝔭 ∈ s, leg pr 𝔭) v div c hc fun p q _ => min_le_of_right_le (by simpa using le p q),
    s.eventually_all.2 fun 𝔭 m => FormsAsCovers.Near.eventually_liesOn v (legs 𝔭) k hk fun p _ _ => meets 𝔭 m p,
    FormsAsCovers.Near.eventually_liesOn (S := ∑ 𝔭 ∈ s, special pr 𝔭) v (sum_mem (t := s) fun 𝔭 _ => legs 𝔭) k hk fun p _ q => by
      simp only [Finset.sum_apply] at q ⊢
      obtain ⟨𝔭, m, l⟩ := (cases p).resolve_right fun z => (sum_nonpos z).not_gt q
      grw [sum_legs_eq m l, meets 𝔭 m, single_le_sum (f := (special pr · p)) (fun _ _ => special_nonneg p) m]] with T div congr lies each meet t u M glues on
  have small {r} (sub : r ⊆ s) : T.Eff (∑ 𝔭 ∈ r, D ⊓ c • leg pr 𝔭) ∧ Below (∑ 𝔭 ∈ r, D ⊓ c • leg pr 𝔭) (∑ 𝔭 ∈ s, leg pr 𝔭) :=
    have n := sum_nonneg (s := r) fun 𝔭 _ => (part 𝔭).nonneg
    ⟨⟨sum_mem fun 𝔭 m => div 𝔭 (sub m), n⟩, below_of_le n c <| show _ ≤ c • ∑ 𝔭 ∈ s, leg pr 𝔭 from
      (sum_le_sum_of_subset_of_nonneg sub fun 𝔭 _ _ => (part 𝔭).nonneg).trans ((sum_le_sum fun _ _ => inf_le_right).trans smul_sum.ge)⟩
  have add {A B} := MeetOn.res_add (D := A) (D' := B) meet glues.additive on
  have sum r (sub : r ⊆ s) : T.res (∑ 𝔭 ∈ r, D ⊓ c • leg pr 𝔭) u M = ∑ 𝔭 ∈ r, T.res (D ⊓ c • leg pr 𝔭) u M := by
    induction r using Finset.cons_induction with
    | empty => simpa using add (small sub) (small sub)
    | cons 𝔭 r out ih =>
      rw [cons_subset] at sub
      rw [sum_cons, sum_cons, add (by simpa only [sum_singleton] using small (singleton_subset_iff.2 sub.1)) (small sub.2), ih sub.2]
  rw [congr (glues.additive.mono fun N n => meet N n.1 (lies N n.1 n.2)) on, sum s subset_rfl]
  exact sum_congr rfl fun 𝔭 m => (thick_liesOn V).res_congr ⟨div 𝔭 m, (part 𝔭).nonneg⟩ (fun N x y => glues.eq m (each 𝔭 m N x (y.of_isBelow (part 𝔭).below))) on

variable {G} in
theorem Squeezes.exists_sandwich {O Q} (h : Squeezes G s O Q) (fam : IsFamily pr) (band : OnBand pr η W) (v : V ∈ (whole P).Div) (sub : V ≤ W)
    {D : Place (Fld n) → P → ℝ} (eq : ∀ 𝔭 ∈ s, ∀ p, 0 < V p → 0 < leg pr 𝔭 p → D 𝔭 p = O p) {δ} (pos : 0 < δ) :
    ∃ S : Sandwich s V (leg pr) D G.fibres δ, ∀ i, ∃ σ, |Y.pos σ| ≤ 1 ∧ ∀ 𝔭 ∈ s, Q σ 𝔭 (S.J i 𝔭).2 := by
  obtain ⟨ι, _, σ, U, k, hk, each, h⟩ := h δ pos
  obtain ⟨c, hc, le⟩ := band.le
  choose! J m J' m' close q between using fun i (𝔭 : Place (Fld n)) (m : 𝔭 ∈ s) => (h 𝔭 m).2 i
  have deep {𝔭 p} (q : 0 < leg pr 𝔭 p) (l : c * (k * leg pr 𝔭 p) < V p) : ∃ t, V p ≤ c * graph (pr p).det t ∧ |t| ≤ 1 / 10 ∧ k * leg pr 𝔭 p < graph (pr p).det t :=
    have ⟨t, a, b⟩ := le p (sharp_of_leg q) (lt_of_le_of_lt (by positivity) (l.trans_le (sub p)))
    ⟨t, (sub p).trans b, a.trans band.small, lt_of_mul_lt_mul_left (l.trans_le ((sub p).trans b)) hc.le⟩
  obtain ⟨X, x, value⟩ : ∃ X ∈ (whole P).Div, ∀ 𝔭 ∈ s, ∀ p, 0 < leg pr 𝔭 p → X p = leg pr 𝔭 p :=
    ⟨_, sum_mem (t := s) fun 𝔭 _ => (isInside_leg fam 𝔭).div, fun 𝔭 m p q => (Finset.sum_apply ..).trans (sum_legs_eq m q)⟩
  replace x := Submodule.smul_mem _ c (Submodule.smul_mem _ k x)
  refine ⟨⟨ι, fun i p => 2 * (min (c * U i p) (V p) - c * (k * X p)), fun i => (whole P).Div.smul_mem 2 (sub_mem (inf_div ((whole P).Div.smul_mem c (each i).2) v) x),
    ⟨2 * c * k, by positivity, fun 𝔭 m p z l => ?_⟩, J, J', fun i 𝔭 x => ⟨m i 𝔭 x, m' i 𝔭 x, close i 𝔭 x⟩, fun i 𝔭 m p z on l => ?_⟩, fun i => ⟨σ i, (each i).1, q i⟩⟩
  · obtain ⟨t, a, b⟩ := deep z (by linarith [mul_pos hc (mul_pos hk z)])
    obtain ⟨i, u⟩ := (h 𝔭 m).1 p t ⟨z, b⟩
    exact ⟨i, by rw [min_eq_right (a.trans (mul_le_mul_of_nonneg_left u hc.le)), value 𝔭 m p z]; linarith⟩
  · rw [mul_pos_iff_of_pos_left two_pos, sub_pos, lt_min_iff, value 𝔭 m p z] at l
    obtain ⟨t, -, b⟩ := deep z l.2
    exact eq 𝔭 m p on z ▸ between i 𝔭 m p t ⟨z, b⟩ (lt_of_mul_lt_mul_left l.1 hc.le)

theorem crossed_mem {𝔭 : Place (Fld n)} {α} {j : ℕ} {ρ} (lip : LocallyLipschitz ρ) (supp : ∀ t, ρ t ≠ 0 → |t + j * step 𝔭| ≤ 1 / 5) : crossed 𝔭 α j ρ ∈ shorts :=
  ⟨(lipschitzWith_smul (_ : ℂ)).locallyLipschitz.comp (lip.comp (LocallyLipschitz.id.sub (.const _))),
    fun t l => mul_eq_zero_of_right _ (not_imp_comm.1 (supp _) (by rw [sub_add_cancel]; linarith))⟩

theorem crossed_shift (𝔭 : Place (Fld n)) (α : Fin (frank n) → ℂ) (j : ℕ) (γ : ℝ → ℂ) (κ L t : ℝ) (rank : 1 ≤ frank n) :
    crossed 𝔭 α j (fun t => κ * γ (t + L)) t = (κ * Real.exp ((frank n - 1) / 2 * L) : ℝ) *
      ((∑ i, α i ^ j) * (Real.exp ((frank n - 1) / 2 * (j * step 𝔭 - L)) / frank n * γ (t - (j * step 𝔭 - L)))) := by
  have q : (0 : ℝ) < pnorm 𝔭 := mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm 𝔭)
  have : √(𝔭.asIdeal.absNorm) ^ ((frank n - 1) * j) = Real.exp ((frank n - 1) / 2 * L) * Real.exp ((frank n - 1) / 2 * (j * step 𝔭 - L)) := by
    rw [← Real.exp_log q, ← Real.exp_half, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_mul, Nat.cast_sub rank, step]
    congr 1; push_cast; ring
  rw [crossed, ← Complex.ofReal_pow, this, sub_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring

theorem HasNodes.res_le {θ : Y → ℝ} (nodes : HasNodes G θ) (cont : Continuous θ) (h : IsFamily pr) (rank : 2 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ)
    (good : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ ∀ i, ‖α 𝔭 i‖ = 1) (pos : ∀ v, Y.pos (Fr v) = Real.log (pnorm v.1))
    (re : Close.Spreads Fr (fun v => (∑ i, α v i).re) 0) (im : Close.Spreads Fr (fun v => (∑ i, α v i).im) 0)
    (w : Cusp.IsWeight f) (near : ∀ z, f z ≠ 0 → |spot z| ≤ 1 / 5) {γ : ℝ → ℂ} (lip : LocallyLipschitz γ) {r : ℝ} (narrow : r ≤ 1 / 20) (supp : ∀ t, γ t ≠ 0 → |t| ≤ r) :
    ∃ H, IsConvex H ∧ ∀ R ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ κ > (0 : ℝ), ∀ ⦃s η V W D⦄, OnBand pr η W → 0 ≤ η → V ≤ W → IsConvex (-V) → Disjoint s S →
      IsFarBandMeetingOverPrimes G s θ L (r + η) V D → ∀ᶠ T in theories P d, R • T.H - H ∈ T.Nef → ∀ a ∈ Set.Ioc (0 : ℝ) 1, T.Dom a (fastPencil pr) →
        ∀ ⦃χ u M⦄, T.IsTest (fun _ => True) 1 χ → (∀ Z, HasParts T Z χ) → Glues pr T s (profileNearTestProduct pr φ f · (fun t => κ * γ (t + L)) T χ) u → T.LiesOn V M →
          |T.res D u M| ≤ ε * (κ * Real.exp ((frank n - 1) / 2 * L)) * a * T.mass M := by
  classical
  obtain ⟨𝔮, out⟩ := S.exists_notMem
  have short : IsShort f 0 := ⟨w, fun z => by rw [sub_zero]; exact (near _ z).trans (by norm_num)⟩
  obtain ⟨H, convex, bound⟩ := exists_near_le d tame h rank (good 𝔮 out).1 (G.areFibres 𝔮) short
  refine ⟨H, convex, fun R one ε hε => ?_⟩
  obtain ⟨⟨C, bound⟩, K, nodes⟩ := And.intro (bound R one) nodes
  have ℓ := Graph.GraphBandOrders.step_pos (v := 𝔮)
  obtain ⟨b, hb, rfl⟩ : ∃ b > 0, b * ((2 * 1) ^ Cox.const d 0) ^ 2 = ε := ⟨ε / ((2 * 1) ^ Cox.const d 0) ^ 2, by positivity, by field_simp⟩
  obtain ⟨e, he, small⟩ := exists_pos_mul_lt (mul_pos hb ℓ) C
  have power {𝔭} (o : 𝔭 ∉ S) (j : ℕ) : ‖∑ i, α 𝔭 i ^ j‖ ≤ frank n := (norm_sum_le ..).trans (by simp [(good 𝔭 o).2.2])
  obtain ⟨B, hB, le⟩ := (bddAbove_iff_exists_ge (frank n : ℝ)).1 <| IsBoundedUnder.bddAbove_range_of_cofinite (f := fun 𝔭 => ‖∑ i, α 𝔭 i‖)
    ⟨frank n, eventually_map.2 (S.eventually_cofinite_notMem.mono fun 𝔭 o => by simpa using power o 1)⟩
  have := lip.continuous
  obtain ⟨δ, hδ, sums⟩ := eventually_sum pos re im ((Nat.cast_nonneg _).trans hB) (fun v => le _ ⟨v, rfl⟩) (fdeg n) K cont
    (g := fun x => Real.exp ((frank n - 1) / 2 * x.2) / frank n * γ (x.1 - x.2)) (by fun_prop)
    (fun t x a l => mul_eq_zero_of_right _ (not_imp_comm.1 (supp _) (not_le.2 (by linarith [abs_sub_abs_le_abs_sub x t, abs_sub_comm x t])))) he
  filter_upwards [sums, nodes δ hδ, eventually_ge_atTop 1] with L sums nodes large κ hκ s η V W D band hη sub concave apart far
  replace apart := disjoint_left.1 apart
  have thin := band.small
  have v : V ∈ (whole P).Div := (whole P).Div.neg_mem_iff.1 (Space.mem_div concave)
  obtain ⟨c, hc, below⟩ := far.le
  have part := isPart_inf h far.div far.nonneg hc
  let ρ (t : ℝ) : ℂ := κ * γ (t + L)
  have smooth : LocallyLipschitz ρ := (lipschitzWith_smul (κ : ℂ)).locallyLipschitz.comp (lip.comp (LocallyLipschitz.id.add (.const L)))
  have within {t} (ne : ρ t ≠ 0) := abs_le.1 (supp _ (right_ne_zero_of_mul ne))
  have weighs : IsShort (weight N φ ρ) (-L) := isShort_weight tame smooth fun t ne => abs_le.2 (by constructor <;> linarith [within ne])
  let seen := s.filter fun 𝔭 => ∃ j : ℕ, |j * step 𝔭 - L| ≤ r + η
  choose! mem j period using fun 𝔭 (m : 𝔭 ∈ seen) => mem_filter.1 m
  have fine {𝔭} (m : 𝔭 ∈ seen) := good 𝔭 (apart (mem 𝔭 m))
  have close {𝔭} (m : 𝔭 ∈ seen) t (ne : ρ t ≠ 0) : |t + j 𝔭 * step 𝔭| ≤ 1 / 5 := abs_le.2 (by constructor <;> linarith [within ne, abs_le.1 (period 𝔭 m)])
  have legs (𝔭 : Place (Fld n)) := (band.isLeg h (G.areFibres 𝔭)).mono v sub
  have flat 𝔭 (m : 𝔭 ∈ seen) : IsFlatPart (special pr 𝔭) (leg pr 𝔭) V (D ⊓ c • leg pr 𝔭) := by
    obtain ⟨⟨x, a, e⟩, y, b, e'⟩ := (far.node (period 𝔭 m)).2.1
    have eq {p} (q : 0 < V p ∧ 0 < special pr 𝔭 p) := inf_leg (below p q.1) (mem 𝔭 m) (lt_min_iff.1 q.2).1
    exact ⟨part 𝔭, ⟨x, a, fun p q => (eq q).trans (e q)⟩, y, b, fun p q => (congrArg Neg.neg (eq q)).trans (e' q)⟩
  choose X degrees using fun k : ℕ => (nodes seen).exists_sandwich (n := n) (s := seen) h band v sub (D := (D ⊓ c • leg pr ·)) (δ := 1 / (k + 1))
    (fun 𝔭 m p x y => (inf_leg (below p x) (mem 𝔭 m) y).trans ((far.node (period 𝔭 m)).2.2 p x y)) (by positivity)
  have mean k i t (l : |t| ≤ η) : ‖∑ 𝔭 ∈ seen, ((X k).J i 𝔭).2 * crossed 𝔭 (α 𝔭) (j 𝔭) ρ t‖ ≤ κ * Real.exp ((frank n - 1) / 2 * L) * e := by
    obtain ⟨σ, hσ, q⟩ := degrees k i
    rw [sum_congr rfl fun 𝔭 _ => (congrArg _ (crossed_shift 𝔭 _ _ γ κ L t (by omega))).trans (mul_left_comm ..), ← mul_sum, norm_mul, Complex.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (sums (t := t) (by linarith) hσ seen j _ _
      (fun 𝔭 m => ⟨(power (apart (mem 𝔭 m)) _).trans hB, (period 𝔭 m).trans (by linarith), (q 𝔭 m).1⟩)
      (fun v m one => ⟨by simp [one], (q v m).2 v rfl ?_⟩) fun v ne => ?_) (by positivity)
    · have := period v m
      rw [one, Nat.cast_one, one_mul] at this
      exact this.trans (by linarith)
    have a : |t - (step v.1 - L)| ≤ r := supp _ (right_ne_zero_of_mul ne)
    rw [abs_le] at a l
    have x : |(1 : ℕ) * step v.1 - L| ≤ r + η := abs_le.2 (by push_cast; constructor <;> linarith)
    have m : v.1 ∈ seen := mem_filter.2 ⟨(far.node x).1, 1, x⟩
    have y := abs_le.1 (period _ m)
    have z := Graph.GraphBandOrders.step_pos (v := v.1)
    refine ⟨m, le_antisymm (Nat.le_of_lt_succ ?_) (Nat.succ_le_of_lt ?_)⟩ <;> refine Nat.cast_lt.1 (lt_of_mul_lt_mul_right ?_ z.le) <;> push_cast <;> linarith
  have idle 𝔭 (m : 𝔭 ∈ s \ seen) := band.profile_congr (d := d) h rank (good 𝔭 (apart (mem_sdiff.1 m).1)).1 weighs (isShort_of_mem tame (zero_mem _)) fun t i l => by
    by_contra ne
    have a := within ne
    rw [abs_le] at l
    lift i to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (by linarith) (Graph.GraphBandOrders.step_pos (v := 𝔭)))
    exact (mem_sdiff.1 m).2 (mem_filter.2 ⟨(mem_sdiff.1 m).1, i, abs_le.2 (by push_cast at a; constructor <;> linarith)⟩)
  have sp {𝔭} (m : 𝔭 ∈ s) := isSpecial h rank (good 𝔭 (apart m)).1
  filter_upwards [eventually_true, eventually_theories_of_rich (band.res_glued h v sub far.div far.nonneg hc below),
    res_squeezed (fun 𝔭 _ => legs 𝔭) flat concave (fun _ _ _ => eq_of_legs) X, (s \ seen).eventually_all.2 idle,
    s.eventually_all.2 fun 𝔭 m => test_shorts d tame (sp m) (∅ : Finset ℕ) 0 (ρ := 0) (by simp),
    s.eventually_all.2 fun 𝔭 _ => eventually_theories_of_rich ((legs 𝔭).meetOn.and (eventually_div (part 𝔭).div)),
    s.eventually_all.2 fun 𝔭 m => (((sp m).isLocal weighs).comp ((sp m).isLocal short) (legs 𝔭).special).bound,
    s.eventually_all.2 fun 𝔭 m => ((sp m).isLocal short).bound,
    seen.eventually_all.2 fun 𝔭 m => band.res_crossed h rank (fine m).1 (G.areFibres 𝔭) (G.areFibres 𝔮) (good 𝔮 out).1 tame cusp (fine m).2.1 (j := j 𝔭)
      (fun z => by have := (abs_le.1 (period 𝔭 m)).1; rw [z, Nat.cast_zero] at this; linarith) smooth (close m) w near,
    eventually_countable_forall.2 fun k => eventually_all.2 fun i => bound band hη seen _ _ (fun 𝔭 m => crossed_mem smooth (close m)) _ (by positivity) (mean k i)]
    with T real glued squeeze_valid idle zero meet tests first cross bound nef a ha dom χ u M k parts glues on
  have on' {M} (m : T.LiesOn V M) : T.LiesOn W M := m.mono fun p _ => sub p
  have any {Q} := k.mono (Q' := Q) fun _ _ => trivial
  have := ha.1
  rw [glued glues on, ← sum_subset_zero_on_sdiff (s₁ := seen) mem (fun 𝔭 m => ?_) fun _ _ => rfl]
  · refine (squeeze_valid (b := b * (κ * Real.exp ((frank n - 1) / 2 * L)) * a) (by positivity) (fun 𝔭 m => ⟨_, (tests 𝔭 (mem 𝔭 m)).choose_spec any⟩)
      (fun 𝔭 m M on => cross 𝔭 m k (parts _) M (on' on)) (fun i l M on => ?_) dom.div M on).trans_eq ?_
    · have := T.mass_nonneg M
      simp only [← mul_div_assoc, ← sum_div]
      rw [abs_div, abs_of_pos ℓ, div_le_iff₀ ℓ]
      refine (bound i l nef a ha dom any (on' on)).trans ?_
      convert mul_le_mul_of_nonneg_right small.le (by positivity : 0 ≤ κ * Real.exp ((frank n - 1) / 2 * L) * a * T.mass M) using 1 <;> ring
    · rw [Objects.cost, show T.C = Cox.const d 0 by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := real; rfl]; ring
  have x := (mem_sdiff.1 m).1
  refine ((thick_liesOn V).res_congr (s := 0) ⟨(meet 𝔭 x).2, (part 𝔭).nonneg⟩ (fun A y z => ?_) on).trans (by simp)
  replace z := (meet 𝔭 x).1 A y (z.of_isBelow (part 𝔭).below)
  have t := (first 𝔭 x).choose_spec any
  exact (idle 𝔭 m t A z (on' y)).trans (zero 𝔭 x t A z)

end FormsAsCovers.Summit.Near
