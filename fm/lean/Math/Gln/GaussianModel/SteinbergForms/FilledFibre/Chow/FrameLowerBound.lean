import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SchwarzLemma
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.FractionConstruction
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.IncreasingWeights

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {Q : Problem K (m + 1) G} {R : Room L} {Y : Set (Pt (m + 1))}

namespace HoldsForStageData
variable {p q : ∀ {R Y}, AffinoidFractionData b R A Y → Prop}

theorem of (h : ∀ Y, Interior A (coords m) Y → ∀ R, Disjoint Q.sites (R.all ∪ R.far) → ∀ᶠ t in affinoidFractionFilter b R A Y, p t) : HoldsForStageData b A Q p :=
  ⟨1, one_pos, .of_forall fun _ Y _ i R _ _ => h Y i R⟩

theorem and : HoldsForStageData b A Q p → HoldsForStageData b A Q q → HoldsForStageData b A Q fun t => p t ∧ q t
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, lt_min a b, (h.and k).mono fun _ h Y l i R s r d => (h.1 Y l i R s (le_min_iff.1 r).1 d).and (h.2 Y l i R s (le_min_iff.1 r).2 d)⟩

theorem mono (h : HoldsForStageData b A Q p) (k : ∀ {R Y} (t : AffinoidFractionData b R A Y), Disjoint Q.sites (R.all ∪ R.far) → p t → q t) : HoldsForStageData b A Q q :=
  h.imp fun _ => .imp_right (.mono · fun _ h Y l i R s r d => (h Y l i R s r d).mono (k · d))

theorem all {ι : Type*} {s : Set ι} (f : s.Finite) {p : ι → ∀ {R Y}, AffinoidFractionData b R A Y → Prop} (h : ∀ i ∈ s, HoldsForStageData b A Q (p i)) : HoldsForStageData b A Q fun t => ∀ i ∈ s, p i t := by
  induction s, f using Finite.induction_on with
  | empty => exact .of (by simp)
  | insert _ _ k => simp only [forall_mem_insert] at h ⊢; exact h.1.and (k h.2)

end HoldsForStageData

omit [SteinbergRankThree.Datum] in
theorem exists_into {T W U : Set Site} (t : T.Countable) (w : W.Countable) (i : (U \ T).Infinite) : ∃ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) ∧ g '' W ⊆ T ∪ U := by
  obtain ⟨N, l, n, inf⟩ := i.exists_subset_countable_infinite
  have d : Disjoint T N := disjoint_sdiff_right.mono_right l
  obtain ⟨g, C, far⟩ := exists_copies Unit t n w d
  obtain ⟨p, h⟩ := Stage.exists_swap ((w.image ⇑(g ())⁻¹).mono (sdiff_subset (t := T))) n inf
    (disjoint_left.2 fun _ ⟨⟨s, m, e⟩, _⟩ r => (far ()).notMem_of_mem_left m ⟨_, r, by simp [← e]⟩)
  have fix (s) (i : s ∈ T) : p s = s := h.fix s (·.2 i) fun k => d.notMem_of_mem_left i (h.invol s ▸ h.maps _ k)
  refine ⟨p * (g ())⁻¹, fun s i => by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 (C.fix () s i).symm, fix s i], image_subset_iff.2 fun s i => ?_⟩
  by_cases k : (g ())⁻¹ s ∈ T; exacts [.inl (by rwa [Equiv.Perm.mul_apply, fix _ k]), .inr (l (h.maps _ ⟨mem_image_of_mem _ i, k⟩)).1]

theorem generic_mem (c : Rim) (x) : ∀ᶠ y in generic c, ‖y - x‖₊ = c.size x := mem_iInf_of_mem x (mem_principal_self _)

theorem tendsto_generic (c : Rim) : Tendsto (fun z : Pt (m + 1) => z.base) ((gauss m).over c).generic (generic c) :=
  tendsto_iInf.2 fun x => tendsto_principal.2 <| (Leaf.Grids.same_base ((gauss m).over c) x).2.2.mono fun _ h => h

theorem generic_holds (h : A.Holds μ c) : A.set μ ∈ generic c := by
  filter_upwards [generic_mem c A.centre, A.holes.eventually_all.2 fun x _ => generic_mem c x.1] with y a b using ⟨a ▸ h.1, fun x i => b x i ▸ h.2 x i⟩

theorem on_pieces {p : Pt (m + 1) → Prop} (h : ∀ᶠ z in ((gauss m).over c).generic, p z) : ∀ᶠ X in L.long (gauss m) {c}, ∀ j, ∀ z ∈ X.piece j, p z :=
  Setting.eventually_generic (p := fun _ => p) (by simpa only [Finset.mem_singleton, forall_eq])

theorem generic_zone (h : A.Holds μ c) : A.zone μ (coords m) 1 ∈ ((gauss m).over c).generic := by
  classical
  filter_upwards [tendsto_generic c (generic_holds h), Leaf.Grids.piece_mem (F := 1) (by simp [Leaf.Grids.Primitive])] with z e i
  exact ⟨e, Finset.forall_mem_image.2 fun _ _ => (wall_piece i ..).ge⟩

theorem generic_level {w β a} (h : ∀ᶠ y in generic c, baseWeightValuation y β + a = 0) : ∀ᶠ z in ((gauss m).over c).generic, level w β a z = 0 := by
  filter_upwards [tendsto_generic c h, Leaf.Grids.piece_mem (F := 1) (by simp [Leaf.Grids.Primitive])] with z e i
  simpa [level, pole, low, Wall.coord, wall_piece i] using e

theorem eventually_stocked {s : Stock L b.home} {p : {X : L.Listing (gauss m) {c} // ∀ j, X.piece j ⊆ Y} → Prop}
    (h : ∀ᶠ X in lists L {c}, ∀ mem, X.unit = s.unit → (∀ j, X.leaves j ⊆ b.home) → p ⟨X, mem⟩) : ∀ᶠ X in stocked Y s c, p X :=
  eventually_comap.2 (eventually_inf_principal.2 (h.mono (by rintro _ h k X rfl; exact h _ k.1 k.2)))

def girth (s w x : ℝ) : Leaf.Side → ℝ := Sum.elim (fun _ => s * w) fun _ => s * x

theorem girth_pos {s w x : ℝ} (a : 0 < s) (b : 0 < w) (c : 0 < x) (k) : 0 < girth s w x k := by cases k <;> exact mul_pos a ‹_›

@[simp] theorem volume_girth (s w x) : c.volume m (girth s w x) = s ^ (2 * m + 1) * (w ^ (2 * m) * x) := by simp [Rim.volume, girth]; ring

set_option maxHeartbeats 600000 in
theorem exists_lower {A₀ : Leaf.Annulus} (two : 2 ≤ m) (s : Stock L b.home) (pμ : 0 < μ) (holds : A₀.Holds (2 * μ) c) (e : 0 < ε) : ∃ g ∈ Ioc 1 2, ∃ M > 0,
    ∀ {A : Leaf.Annulus} {ν : ℝ}, 0 < ν → A.Holds ν c → A₀.set 0 ⊆ A.set ν → ∀ (Q : Problem K (m + 1) G) {w θ β a}, 0 < w → 0 < θ → M * θ ≤ β c → (∀ r, β r < 0 → A.Misses r) →
      (∀ r ≠ c, β r ≠ 0 → A₀.Misses r ∨ ∀ y ∈ A₀.set 0, ‖y - r.centre‖₊ ≤ Leaf.pw r.depth) → (∀ᶠ y in generic c, baseWeightValuation y β + a = 0) →
      HoldsForStageData b A Q fun {R Y} t => ∀ q ≥ t.quality, ∀ᶠ X in stocked Y s c, ∃ J : Rack X.1 (girth g w (β c)) R.all R.cut, letI v := R.cut.rank * s.unit * (w ^ (2 * m) * β c)
        (∑ j, J.block j).rank ≤ (1 + ε) * v ∧
        (∃ F : L.Fun, Ripe A (coords m) q (level w β a) F ∧ F.On R.all ∧ L.left R.cut F = F ∧ (1 - ε) * v ≤ (J.read F).count (ε * θ)) ∧
        ∀ S : L.Fun, Ripe A (coords m) t.quality (level w β a) S → L.left R.cut S = S → (J.read S).len θ ≤ (1 + ε) * v * (mean t X.1 X.2 S θ + ε * θ) := by
  classical
  have tiny (a : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ x in 𝓝 0, a * x < e := ((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_lt_const p
  obtain ⟨δ, d0, d1, d2⟩ := ((tiny 14 e).and (tiny 4 one_pos)).exists_gt
  obtain ⟨f, f0, f1, f2⟩ := ((tiny (4 * (m + 1)) d0).and (gt_mem_nhds one_pos)).exists_gt
  have up : Tendsto (fun x : ℝ => (1 + x) ^ (2 * m + 1)) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have down : Tendsto (fun x : ℝ => (1 - x) ^ (2 * m + 1)) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨η, n0, n1, n2, n3⟩ := ((gt_mem_nhds one_pos).and ((up.eventually_lt_const (lt_add_of_pos_right _ e)).and ((up.const_mul (1 - δ)).eventually_lt down (by simpa)))).exists_gt
  obtain ⟨β', a', miss, pos, slope⟩ := exists_slope pμ holds
  refine ⟨1 + η, ⟨by linarith, by linarith⟩, 18 / (f * μ) * (β' c + 1) / η, by positivity, fun {A ν} pν wide inside Q w θ β a w0 t0 big nef flat zero => ?_⟩
  have b0 : 0 < β c := big.trans_lt' (by positivity)
  obtain ⟨k, k0, ek⟩ : ∃ k > 0, k = 18 / (f * μ) * θ := ⟨_, by positivity, rfl⟩
  replace big : k * (β' c + 1) ≤ η * β c := by grw [← big, ek]; exact le_of_eq (by field_simp)
  have pd := girth_pos (show 0 < 1 + η by positivity) w0 b0; have u0 := s.pos; have pv := volume_pos (m := m) pd c
  have spare : Spare A₀ (pole m w) μ (girth (1 + η) w (β c)) {c} (level w β a) (k • β') (k * a') (k * μ) := ⟨pμ, by simp, pole_mem, fun _ => by simp [w0.le], pd, fun y i => by
      simp only [map_smul, smul_eq_mul, ← mul_add, ← mul_neg]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos k0.le (slope y i).1, fun n => by grw [(slope y i).2.1 n]⟩,
    _, _, fun _ => rfl, ⟨.inl ⟨rfl, rfl⟩, by simp, by
      simpa using ⟨⟨holds.1.trans (by simp; linarith), fun h k => (holds.2 h k).trans' (by simp; linarith)⟩, by positivity⟩,
      fun x i => or_iff_not_imp_left.2 fun n => (em (β' x = 0)).elim (fun z => flat x (by simpa using n) (by simpa [z] using i)) (.inl <| miss x (by simpa using n) ·)⟩,
    by rintro (x | x) i; exacts [by simp [girth]; nlinarith, by simp [girth, show x = c by simpa [Leaf.sides] using i]; linarith]⟩
  refine ⟨(s.unit * c.volume m (girth (1 + η) w (β c)))⁻¹, by positivity, .of_forall fun _ Y _ hY R ⟨T, t₁, t₂, t₃, t₄⟩ small _ => ?_⟩
  have r0 := R.pos; have cT := R.isSwap.left.mono t₁; have dθ := mul_pos d0 t0
  filter_upwards [eventually_lower two spare pν inside hY ⟨f0, f2⟩ f1.le (by linarith) t0 (by rw [ek]; exact le_of_eq (by field_simp)), eventually_region hY 0] with t H reg q lq
  obtain ⟨ξ, pξ, inner⟩ := interior_region (A := A) (W := coords m) q
  refine eventually_stocked ?_
  filter_upwards [H, eventually_rack pd u0, spare.zone, eventually_circle A₀,
    lists_le (on_pieces (generic_level (w := w) zero)),
    eventually_frame (W := coords m) (A := A) (V := {c}) (β := β) (d := girth (1 + η) w (β c)) (d' := girth (1 - η) w (β c)) two (lt_min pξ pν)
      (by simpa using ⟨wide.1.trans (by simp), fun h k => (wide.2 h k).trans' (Leaf.negPower_le_negPower.2 (by gcongr; simp))⟩) (pole_mem (w := w)) nef
      (fun k => ⟨girth_pos (by linarith) w0 b0 k, by cases k <;> simp only [girth, Sum.elim] <;> gcongr <;> linarith⟩)
      (by rintro (x | x) i; exacts [by simp [girth]; nlinarith, by simp [girth, show x = c by simpa [Leaf.sides] using i]; nlinarith]) dθ a]
    with X H rack zone circle zero frame mem unit home
  have := R.sites; have := R.subset
  obtain ⟨J⟩ := rack unit (L.sites ∪ T \ R.cells) T R.cut subset_union_left (by sites) cT (R.infinite.mono (by sites)) R.proj ((R.on_cut.inter t₃).mono (by sites))
    (by grw [Finset.sum_singleton, small]; exact le_of_eq (by field_simp))
  have all := J.rank_sum; rw [Finset.sum_singleton, unit, volume_girth] at all
  have v0 : 0 < R.cut.rank * s.unit * (w ^ (2 * m) * β c) := by positivity
  obtain ⟨F, on, cut, sec, bd, count⟩ := frame J _ q _ (mul_pos v0 (sub_pos.2 n3)) cT (inner_mono inner inf_le_left)
    fun j => ⟨region_mono lq (reg.1 (mem j (X.point_mem j).2)), (zero j _ (X.point_mem j).2).le⟩
  have ripe := Ripe.smul (χ := level w β a) ⟨sec, bd⟩ (.power (K := K) (δ * θ)) dθ.le (by simp [level])
  have pure : t.Pure (level w β a) _ := ⟨⟨ripe.1.mono (region_mono lq) (by simpa), ripe.2.onto (region_mono lq)⟩,
    (on.smul (Bop.on_power ..)).mono (t₁.trans le_sup_left), by rw [map_smul, cut]⟩
  replace count : (1 - δ) * (∑ j, J.block j).rank ≤ (J.read (MulOpposite.op (Bop.power K (δ * θ)).1 • F)).count (δ * θ) := by
    rw [map_smul, op_smul_eq_mul, count_mul_power, sub_self, all]
    rw [unit, Finset.sum_singleton, volume_girth] at count; linarith only [count]
  have hi : (∑ j, J.block j).rank ≤ (1 + ε) * (R.cut.rank * s.unit * (w ^ (2 * m) * β c)) := by grw [all, n2]; linarith only
  have lo : R.cut.rank * s.unit * (w ^ (2 * m) * β c) ≤ (∑ j, J.block j).rank := by grw [all, ← one_le_pow₀ (a := 1 + η) (by linarith)]; linarith only
  refine ⟨J.mono t₁, hi, ⟨_, ripe, pure.on, pure.cut, le_trans (by nlinarith) (count.trans (Bop.count_mono _ (by gcongr; linarith)))⟩, fun S ripe cut => ?_⟩
  obtain ⟨W, cW, oW⟩ := S.exists_on
  obtain ⟨g, fix, into⟩ := exists_into cT cW t₄
  have k (s) (i : s ∈ L.sites) := fix s (t₂ (R.sites i))
  have oc : R.cut.On L.sitesᶜ := R.on_cut.mono (by sites)
  replace H : R.cut.rank * t.fractionData.rank * ((J.read ((L.copy g k).map S) * 1).len θ - 14 * δ * θ * (∑ j, J.block j).rank) ≤ ∑ j, (J.block j).rank * _ :=
    H mem home (fun j z i => by simpa [zero j z i, ← mul_add, k0] using (slope _ (set_anti _ pμ.le (zone j z i).1.1)).2.2 (circle j z i).1.le (circle j z i).2) (J.mono t₁)
      ⟨⟨(Setting.isSection_copy k).2 ripe.1, (Setting.le_copy k).2 ripe.2⟩, ((L.copy g k).on_iff.2 oW).mono (into.trans (by sites)), by
        rw [← t₃.fixed fix, ← (L.copy g k).left _ oc, cut]⟩ pure
      (show (∑ j, J.block j).rank - (J.read _).count _ ≤ δ * (∑ j, J.block j).rank by linarith only [count]) .one .one
  have eq : J.read ((L.copy g k).map S) = g • J.read S := by simp only [J.read_apply, (J.jets _).read_copy k S (fix · <| J.subset.2 ·), Finset.smul_sum]
  have p := mul_pos r0 t.fractionData.rank_pos
  replace H := le_of_mul_le_mul_left (H.trans_eq (c := _ * ((∑ j, J.block j).rank * mean t X mem S θ)) (by
    rw [all, mean, Finset.mul_sum, Finset.mul_sum]
    congr! 1 with j; have := t.fractionData.rank_pos
    simp only [J.rank, unit, volume_girth, mul_one, read_copy _ k fun s i => fix s (t₂ (t.sites_eq ▸ i)), Bop.len_perm]; field_simp)) p
  rw [mul_one, eq, Bop.len_perm] at H
  have : 0 ≤ mean t X mem S θ := Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (by have := X.covolume_pos; rw [Setting.Listing.share]; positivity) (Bop.len_nonneg ..)) p.le
  have := (∑ j, J.block j).rank_nonneg
  grw [← hi, ← d1]; exact (sub_le_iff_le_add.1 H).trans_eq (by ring)

end SteinbergForms.Filling.Chow
