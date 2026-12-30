import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Tile
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Main

noncomputable section
namespace SteinbergForms.Canonical.Share
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Cover SteinbergForms.Atom
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open MeasureTheory (volume)
open scoped MatrixGroups Pointwise

variable {H : DimGroup} {𝓣 : Filter ℝ}

def IsTile (ψ : Cell H) : Prop := ∃ B, IsCompact B ∧ 0 < volume.real B ∧ ψ.area ≤ 2 * volume.real B ∧
  ∃ M ∈ 𝓝 1, ∀ g ∈ B * M * M, ∀ u ∈ M, ∀ a : Width, a.Pos → (∀ i, a i < 1) → (u * g⁻¹, a) ∈ ψ

variable (H) in
def shapes : Filter (Cell H) := (𝓝 1).smallSets.comap Cell.supp ⊓ 𝓟 {ψ | IsTile ψ}

variable (H 𝓣) in
def tiles : Filter (Cell H) := ((shapes H).curry 𝓣).map fun p => p.2 • p.1

theorem volume_pos {B : Set H} (c : IsCompact B) (m : B ∈ 𝓝 1) : volume B ≠ 0 ∧ 0 < volume.real B :=
  have := (MeasureTheory.Measure.measure_pos_of_mem_nhds volume m).ne'; ⟨this, ENNReal.toReal_pos this c.measure_ne_top⟩

instance : (shapes H).NeBot := frequently_iff_neBot.1 <| ((nhds_basis_opens (1 : H)).smallSets.comap _).frequently_iff.2 fun _ ⟨i, o⟩ =>
  let ⟨B, m, l, c⟩ := local_compact_nhds (inv_mem_nhds_one _ (o.mem_nhds i))
  (exists_plateau c (volume_pos c m).2 o (Set.inv_subset.2 l)).imp fun _ h => ⟨h.1, B, c, (volume_pos c m).2, h.2⟩

instance [𝓣.NeBot] : (tiles H 𝓣).NeBot := .map ((frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (by simpa))) _

theorem IsTile.area_pos {ψ : Cell H} : IsTile ψ → 0 < ψ.area := fun ⟨_, _, p, _, _, m, h⟩ =>
  let ⟨_, b⟩ := MeasureTheory.nonempty_of_measureReal_ne_zero p.ne'; have m := mem_of_mem_nhds m
  Cell.area_pos.2 fun z => Cell.notMem_zero (z ▸ h _ (Set.mul_mem_mul (Set.mul_mem_mul b m) m) _ m (fun _ => 2⁻¹) (fun _ => by simp) fun _ => two_inv_lt_one)

theorem tiles_le (zero : 𝓣 ≤ 𝓝[>] 0) : tiles H 𝓣 ≤ H.thin := by
  refine Cell.tendsto_thin_iff.2 ⟨?_, fun M m δ p => ?_⟩ <;> refine eventually_curry_iff.2 (eventually_inf_principal.2 ?_)
  · exact .of_forall fun ψ h => mem_of_superset (zero self_mem_nhdsWithin) fun τ (q : 0 < τ) => Cell.area_pos.1 (by have := IsTile.area_pos h; rw [Cell.area_smul]; positivity)
  refine (tendsto_comap.eventually (eventually_smallSets_subset.2 m)).mono fun ψ l _ => zero (nhdsWithin_le_nhds ?_)
  filter_upwards [eventually_all.2 fun i => ((by fun_prop : Continuous fun τ : ℝ => max τ 0 * ψ.peak i).tendsto' 0 0 (by simp)).eventually_le_const p] with τ h
  exact ⟨(Cell.supp_smul_subset ..).trans l, by rwa [Cell.peak_smul]⟩

variable [SteinbergRankThree.Datum] {n j : ℕ} [n.AtLeastTwo]

theorem act_narrow {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a} {δ s t : ℝ} (h : Y.gauss.Integral (wt n (t - s)) a) (o : Off Y.sites a) (l : δ ≤ s) :
    (Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ))) ≤ (Y.act _ (wt n t) a).act (lat (Y.frame (wt n s))) := by
  have i : Y.gauss.Integral (wt n s - wt n δ) 1 := integral_const (c := 1) (by simp) l
  have k := Y.gauss.act_le_lattice i .one
  simp only [Y.gauss_lattice] at k
  conv_lhs => rw [← mul_one a, Frames.Acts.act_mul (E := wt n s) ⟨map_sub (wt n) t s ▸ h.1, o⟩ ⟨i.1, .one⟩, act_comp]
  exact act_mono _ k

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace (G × SL(n, ℚ_[ℓ]))]
  {act : G × SL(n, ℚ_[ℓ]) →* H} (op : (𝓝 1).map act = 𝓝 1)
include op

theorem exists_share {N} (hN : N ∈ 𝓝 1) : ∃ N₀ ∈ 𝓝 1, ∃ c > 0, ∀ᶠ ψ in shapes H, ∃ Ω W, IsCompact Ω ∧ IsOpen W ∧ Ω ⊆ W ∧ W ⊆ N ∧ Graph.HasShare N₀ Ω (c * ψ.area) ∧
    ∃ M ∈ 𝓝 1, ∀ g ∈ W, ∀ u ∈ M, ∀ a : Width, a.Pos → (∀ i, a i < 1) → (u * (act g)⁻¹, a) ∈ ψ := by
  classical
  have cont : Continuous act := continuous_of_tendsto_nhds_one act op.le
  obtain ⟨N₂, h₂, l₂, c₂⟩ := local_compact_nhds (interior_mem_nhds.2 hN)
  obtain ⟨N₁, h₁, mul⟩ := exists_nhds_one_split h₂
  obtain ⟨C, hC, image, cC⟩ := local_compact_nhds (op ▸ image_mem_map (inter_mem h₁ integral_mem))
  obtain ⟨U, hU, two⟩ := exists_nhds_one_split hC
  obtain ⟨ne, pC⟩ := volume_pos cC hC
  refine ⟨_, inter_mem h₁ (op.le (inv_mem_nhds_one _ hU)), (2 * volume.real C)⁻¹, by positivity, eventually_inf_principal.2 ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_smallSets_subset.2 (inv_mem_nhds_one _ hU))] with ψ supp ⟨B, cB, pB, area, M, hM, flat⟩
  obtain ⟨M', h', l', c'⟩ := local_compact_nhds hM
  obtain ⟨A, w, hA, sum, dense⟩ := exists_sample act cC ne image h'
  have one := mem_of_mem_nhds hM
  refine ⟨N₂ ∩ act ⁻¹' (B * M'), interior N ∩ act ⁻¹' (B * M * interior M), c₂.inter_right ((cB.mul c').isClosed.preimage cont),
    isOpen_interior.inter (isOpen_interior.mul_left.preimage cont), Set.inter_subset_inter l₂ fun _ h => ⟨_, Set.mul_subset_mul_left l' h, 1, mem_interior_iff_mem_nhds.2 hM, mul_one _⟩,
    fun _ h => interior_subset h.1, ⟨A, w, fun _ m => (hA m).2, sum, fun v i => ?_⟩, M, hM, fun _ h => flat _ (Set.mul_subset_mul_left interior_subset h.2)⟩
  refine le_trans ?_ ((dense ((act v)⁻¹ • B) ?_ (cB.smul _).measurableSet).trans (Finset.sum_le_sum fun g m => ?_))
  · rw [show volume.real ((act v)⁻¹ • B) = volume.real B from congrArg ENNReal.toReal (MeasureTheory.measure_smul ..)]; grw [area]; apply le_of_eq; field_simp
  · rintro _ ⟨x, h, rfl⟩
    exact two _ i.2 _ (by simpa using supp (Cell.mem_supp (flat _ (Set.mul_mem_mul (Set.mul_mem_mul h one) one) _ one (fun _ => 2⁻¹) (fun _ => by simp) fun _ => two_inv_lt_one)))
  split; swap; · positivity
  obtain ⟨_, ⟨x, h, rfl⟩, k⟩ := ‹∃ x ∈ _, _›
  exact (ite_eq_left ⟨mul _ i.1 _ (hA m).1, x, h, _, k, by simp [mul_assoc]⟩).ge

variable {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {I O P : Λ → Type} {𝒰 : ∀ i, Ultrafilter (I i)} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))}
  {V : ∀ i, ValuedPow (𝒰 i) 1 (K i)} {out : ∀ i, I i → O i} {b : ∀ i, O i → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : ∀ i, Filled Γ (V i) (out i) (b i)} [∀ i, MulAction H (P i)]
  {S : ∀ i, Variety (V i).K H (P i)} {pt : ∀ i, (Y i).Pt → P i} (F : ∀ i, Framed (Y i).toFibre (S i) (pt i)) {M : Λ → ℝ}

variable (𝓣 j act l M) in
structure Rules : Prop where
  zero : 𝓣 ≤ 𝓝[>] 0
  level (i) : Level (Y i)
  unit : ∃ u > 0, ∀ i, (Y i).unit = u
  move (i g) : ∀ᶠ y in (Y i).gauss.mean.ae, pt i ((Y i).toric.move g y) = (act g)⁻¹ • pt i y
  tubes : ∃ N ∈ 𝓝 1, ∀ N₀ ∈ 𝓝 1, ∃ C ≥ 1, ∀ Ω W σ, IsCompact Ω → IsOpen W → Ω ⊆ W → W ⊆ N → 0 < σ → Graph.HasShare N₀ Ω σ → ∀ᶠ i in l, Nonempty (Graph.Tubes j (Y i) (M i) W σ C)
  slow : ∀ ε > 0, ∃ κ > 0, ∀ N ∈ 𝓝 (1 : H), ∀ t > 0, ∀ᶠ τ in 𝓣, ∃ β : Cell H, (∀ p ∈ β, p.1 ∈ N ∧ ∀ k, p.2 k < τ) ∧
    ∀ᶠ i in l, Controls (Y i) (τ * κ) ε t fun y => (F i).Z _ (pt i y) β

variable {F}

theorem Rules.local (h : Rules 𝓣 j act l F M) : ∃ g > 0, ∃ η > 0, ∃ C, ∀ᶠ ψ in shapes H, ∃ W σ, (∀ u ∈ W, (act u)⁻¹ ∈ ψ.supp) ∧ ∀ s > 0, ∀ t > 0, ∀ᶠ τ in 𝓣,
    ∀ᶠ i in l, ∃ T : Graph.Tubes j (Y i) (M i) W σ C, ∀ {u w} {D : ℚ}, 1 ≤ D → (Y i).gauss.Integral (wt n w) u → D / 2 * (1 - η) ≤ (Y i).gauss.length 0 (D / 2) u →
      (Y i).gauss.mean.prob {y | ∃ a, (Y i).gauss.Integral (wt n (t - s)) a ∧ Off (Y i).sites a ∧ (∀ᶠ x in (Y i).large, x ∈ T.T y 1 → (u x).len D ≤ (a x).len D) ∧
        len (((Y i).act _ (wt n t) a).act (lat ((Y i).frame (wt n s)))) (ball (2 * D) ⊔ sub ((F i).Z _ (pt i y) (τ • ψ))) < g * (τ • ψ).area * D} ≤ 2⁻¹ := by
  obtain ⟨zero, lv, ⟨v, pv, unit⟩, move, ⟨N, hN, tubes⟩, slow⟩ := h
  obtain ⟨N₀, h₀, c, pc, share⟩ := exists_share op (inter_mem hN integral_mem)
  obtain ⟨C, C₁, tubes⟩ := tubes N₀ h₀
  have pC := one_pos.trans_le C₁
  obtain ⟨κ, pκ, slow⟩ := slow ((128 * C)⁻¹ / 12) (by positivity)
  have one := (ample_wt (n := n) one_pos).volume_pos
  refine ⟨c / (32 * C) * ((κ / (16 * C ^ 2)) ^ (2 * H.m) * (v * (wt n 1).volume)), by positivity, (128 * C)⁻¹, by positivity, C, ?_⟩
  filter_upwards [share, mem_inf_of_right (mem_principal_self _)] with ψ ⟨Ω, W, cΩ, oW, sub, small, share, U, hU, flat⟩ tile
  have area := IsTile.area_pos tile
  refine ⟨W, c * ψ.area, fun u m => by
    simpa using Cell.mem_supp (flat u m _ (mem_of_mem_nhds hU) (fun _ => 2⁻¹) (fun _ => by simp) fun _ => two_inv_lt_one), fun s ps t pt' => ?_⟩
  filter_upwards [slow U hU t pt', zero (Ioo_mem_nhdsGT (show 0 < s / (κ / (16 * C ^ 2)) by positivity)), zero (Ioo_mem_nhdsGT (div_pos pC pκ))]
    with τ ⟨β, hβ, gov⟩ ⟨q, narrow⟩ ⟨_, low⟩
  replace narrow := ((lt_div_iff₀ (by positivity)).1 narrow).le
  filter_upwards [gov, tubes Ω W _ cΩ oW sub (fun _ m => (small m).1) (mul_pos pc area) share] with i gov ⟨T⟩
  refine ⟨T, fun {u w D} D₁ hu long => le_trans (Weight.prob_mono _ fun y h => ?_)
    ((prob_le T (lv i) (fun _ m => (small m).2)
    (X := fun y => (F i).Z _ (pt i y) (τ • ψ)) (δ := τ * (κ / (16 * C ^ 2))) gov (fun _ => (F i).le ..) (fun g m => (move i g).mono fun y e => ?_)
    hu long (mul_pos pc area) pC (by positivity) (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by apply le_of_eq; field_simp)
    (((lt_div_iff₀ pκ).1 low).le.trans (le_mul_of_one_le_right pC.le (mod_cast D₁)))).trans_eq (by field_simp; norm_num))⟩
  · obtain ⟨a, ha, off, dom, h⟩ := h
    refine ⟨a, map_sub (wt n) t _ ▸ widen ha (sub_le_sub_left narrow t), off, dom, ?_⟩
    have l := (Y i).gauss.act_le_lattice (map_sub (wt n) t _ ▸ ha) off
    simp only [(Y i).gauss_lattice] at l
    refine (len_mono_left (act_narrow ha off narrow) _ (l.trans_within (by within))).trans_lt (h.trans_eq ?_)
    have rank (δ) (p : 0 < δ) : rk ((Y i).frame (wt n δ)) = δ ^ (2 * H.m) * rk ((Y i).frame (wt n 1)) := by
      rw [(F i).rk_frame (ample_wt p), (F i).rk_frame (ample_wt one_pos), mul_left_comm, ← H.vol_smul]; simp only [← map_smul, smul_eq_mul, mul_one]
    rw [rank _ (by positivity), (Y i).rk_frame, unit, Cell.area_smul, max_eq_left q.le, mul_pow]; ring
  rw [e, (F i).Z_smul (ample_wt pt')]
  refine (F i).Z_anti (ample_wt pt') _ (Cell.le_def.2 fun x c k => ?_)
  rw [Cell.mem_about] at k
  simpa [q, mul_assoc] using flat g m _ (hβ _ k).1 (fun i => c i / τ) (fun i => div_pos (Cell.pos k i) q) fun i => (div_lt_one q).2 ((hβ _ k).2 i)

end SteinbergForms.Canonical.Share
