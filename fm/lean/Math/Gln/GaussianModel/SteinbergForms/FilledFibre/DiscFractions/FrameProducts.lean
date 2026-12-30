import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.DiagonalSchwarz
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameMultiple
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.TranslateMeans
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergForms.Leaf (Setting Pt HasPoles)
open Cells (apart)
open Divisor (deg Ample)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {P : Outline} {D E F : Divisor (m + 1)} {W W' : Finset (Wall (m + 1))}
  {q Q Q' : ℕ} {v : Norm m} {e u : Bop K} {φ : L.Fun} {r t θ : ℝ} {T Z : Set Site} {s : Spec m P} {d : Design G}

theorem lattice_mul_power (a : Bop K) (r) : (a * (power K r).1).lattice = twist r a.lattice := by rw [← ((Bop.on_power ∅ r).central a).eq, FilledFibreForms.lattice_power_mul]

theorem len_mul_power (a : Bop K) (r t) : (a * (power K r).1).len t = a.len (t - r) := by rw [← ((Bop.on_power ∅ r).central a).eq, len_power_mul]

theorem count_mul_power (a : Bop K) (r t) : (a * (power K r).1).count t = a.count (t - r) :=
  le_antisymm ((Deep.power r).count_mul_right a) (by simpa using (Deep.power_inv r).count_mul_right (θ := t - r) (t := t) (a * (power K r).1))

namespace Outline

theorem Sharp.smul (h : P.Sharp v q Q W D r e φ) (k : Deep t u) (l : θ ≤ r + t := by linarith) : P.Sharp v q Q W D θ e (op u • φ) :=
  ⟨by rw [_root_.map_smul, h.cut], h.isSection.smul (deep_iff_nnnorm_le_power.1 k.mono), le_smul h.le k fun _ _ => by linarith⟩

theorem Sharp.mono (h : P.Sharp v q Q W D r e φ) (w : W ⊆ W') (l : Q' ≤ Q) : P.Sharp v q Q' W' D r e φ :=
  have s := (zone_anti w).trans (P.zone_mono l)
  ⟨h.cut, h.isSection.mono s (by gcongr), h.le.mono (subset_univ _) s fun _ _ => le_rfl⟩

variable (P v L) in
theorem eventually_nice (D H) : ∀ᶠ B in atTop, ∀ {q Q W r e} {φ : L.Fun}, P.Sharp v q Q W D r e φ → -H ≤ r → P.Nice q Q W D B e φ :=
  let ⟨C, c⟩ := P.exists_weight v D
  (eventually_ge_atTop (|C| + H)).mono fun B l _ _ _ _ _ _ h k => ⟨h.cut, h.isSection.mono .rfl (by linarith [abs_nonneg C]),
    h.le.mono (subset_univ _) .rfl fun z i => Leaf.negPower_anti (by linarith [le_of_abs_le (c z (base_mem i)), le_abs_self C])⟩

variable (P v L) in
theorem eventually_level (q D) : ∀ᶠ X in lists L (P.vertex v) {P.frameCircle q}, ∀ i j, ∀ z ∈ X.piece j, z.base ∈ P.disc q ∧ P.weight v z D = P.weight v (X.point i).2 D := by
  obtain ⟨h, k⟩ := Setting.eventually_bound (L := L) (v := P.vertex v) (V := {P.frameCircle q}) D (.single (P.frameCircle q) 0)
  refine Eventually.filter_mono (inf_le_left.trans inf_le_left) ?_
  filter_upwards [k, P.eventually_pos v q D.support] with X k p
  have e (j z) (i : z ∈ X.piece j) : -P.weight v z D = h (P.frameCircle q) := by
    simpa [P.bound_eq v (p j z i).2.1 (p j z i).2.2, show X.rim j = P.frameCircle q from Finset.mem_singleton.1 (X.node j).1.2, le_antisymm_iff, -Finsupp.single_zero, and_comm]
      using k j z i
  exact fun i j z a => ⟨(p j z a).1, neg_injective ((e j z a).trans (e i _ (X.point_mem i).2).symm)⟩

end Outline

namespace Rig
variable {X : L.Listing (P.vertex v) {P.frameCircle q}} (R : Rig P X T e F)

theorem read_apply (φ) : R.read φ = ∑ j, (R.jets j).read φ := LinearMap.sum_apply ..

theorem block_read (j φ) : R.block j * R.read φ = (R.jets j).read φ := by
  rw [read_apply, Finset.mul_sum, Fintype.sum_eq_single j fun k n => by rw [← (R.jets k).mul_read, ← mul_assoc, R.blocks.mul n.symm, zero_mul], Setting.Jet.mul_read]

theorem deep (j) (h : Cells.Low φ (X.leaves j) (X.piece j) t) : Deep t ((R.jets j).read φ) :=
  deep_iff_nnnorm_le_power.2 ((R.jets j).le (h.of_le .rfl (fun _ => And.left) le_rfl))

abbrev nearPointReadingsOfPieces (mem : ∀ j, X.piece j ⊆ s.set q) (h : ∀ j, X.leaves j ⊆ (X.point j).1 • d.leaves ∧ ∀ z ∈ X.piece j, apart (X.point j).2 z ≤ d.modulus) : Probes L s d q T :=
  ⟨X.J, fun j => ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩), R.block, (R.jets · |>.read), R.blocks, (R.jets · |>.mul_read), fun j _ => (R.jets j).on_read R.subset,
    fun j _ _ k => R.deep j (k.of_le (h j).1 (fun z i => ⟨(h j).2 z i, (mem j i).2⟩) le_rfl)⟩

end Rig

namespace Probes
variable (M : Probes L s d q T)

abbrev reading (φ : L.Fun) : BlockJetReading K (G × s.set q) := ⟨M.Idx, M.pt, M.block, ∑ j, M.read j φ⟩

theorem sum_mul (φ) : (∑ j, M.block j) * ∑ j, M.read j φ = ∑ j, M.read j φ := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => (Fintype.sum_eq_single j fun k n => by rw [← M.mul_read, ← mul_assoc, M.blocks.mul n.symm, zero_mul]).trans (M.mul_read j φ)

theorem valid {ρ} (o : φ.On T) (k : Disjoint T Z) (l : (∑ j, M.block j).rank ≤ ρ) (h : ∀ j, Deep 0 (M.read j φ)) : (M.reading φ).Valid T Z ρ :=
  ⟨M.blocks, l, (Bop.On.sum fun j _ => M.on_read j o).mono k.subset_compl_right, .sum fun j _ => h j, M.sum_mul φ⟩

theorem times_eq {z : G × s.set q → Bop K} (o : ∀ x, (z x).On Tᶜ) (φ) : (M.reading φ).times z = ∑ j, M.block j * (z (M.pt j) * M.read j φ) := by
  simp only [BlockJetReading.times, mix, Finset.sum_mul_sum, ← mul_assoc]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_eq_single j fun k n => by
    rw [((M.blocks.on j).commute (o _) disjoint_compl_right).eq, ← M.mul_read, mul_assoc, ← mul_assoc (M.block j), M.blocks.mul n.symm]; simp

theorem block_times {z : G × s.set q → Bop K} (o : ∀ x, (z x).On Tᶜ) (j φ) : M.block j * (M.reading φ).times z = z (M.pt j) * M.read j φ := by
  rw [M.times_eq o, Finset.mul_sum, Fintype.sum_eq_single j fun k n => by rw [← mul_assoc, M.blocks.mul n.symm, zero_mul]]
  simp only [((M.blocks.on j).commute (o _) disjoint_compl_right).left_comm, M.mul_read]

end Probes

variable (P v L) in
theorem Outline.eventually_frame (two : 2 ≤ m) (a : Ample F) (q) : ∀ᶠ X in lists L (P.vertex v) {P.frameCircle q}, ∀ {S T e} (R : Rig P X T e F) (j Q), L.sites ⊆ S → R.sites ⊆ S →
    S ⊆ T → T.Countable → (T \ S).Infinite → e.On S → ∃ φ : L.Fun, P.Sharp v q Q F.support F 0 e φ ∧ φ.On T ∧
      (∑ j, R.block j).rank - (R.read φ).count (P.slack - P.weight v (X.point j).2 F) ≤ (4 * m + 3) * P.slack * (∑ j, R.block j).rank := by
  refine ((P.onto v two a a q).filter_mono (inf_le_left.trans inf_le_left)).mono fun X H S T e R j Q s₁ s₂ s₃ c i o => ?_
  obtain z | z := (∑ j, R.block j).rank_nonneg.eq_or_lt
  · exact ⟨0, ⟨by simp, .zero, .zero⟩, .zero, by simp [← z, Bop.count_nonneg]⟩
  have ps := P.slack_pos; have ls := P.margin_lt_one
  obtain ⟨φ, p, pp, -, -, r, cut, sec, le, near⟩ := H R.jets R.blocks.toOrth Q _ (mul_pos ps z)
  obtain ⟨U, cU, oU⟩ := φ.exists_on
  obtain ⟨g, fix, into⟩ := Cells.exists_perm_into cU s₃ c i
  have f (x) (k : x ∈ L.sites) := fix x (s₁ k)
  have h : P.Sharp v q Q F.support F (-P.slack) e ((L.copy g f).map φ) := ⟨by rw [← o.fixed fix, ← (L.copy g f).left φ (R.jets j).scale.2, cut],
    ((Setting.isSection_copy f).2 sec).mono .rfl (by linarith), (Setting.le_copy f).2 le⟩
  refine ⟨_, h.smul (.power P.slack), ((((L.copy g f).on_iff).2 oU).mono (into.trans subset_union_left)).smul (Bop.on_power ..), ?_⟩
  have k : p.rank ≤ (R.read (op (power K P.slack).1 • (L.copy g f).map φ)).count (P.slack - P.weight v (X.point j).2 F) + P.slack * (∑ j, R.block j).rank := by
    have := Bop.count_le_add (-P.weight v (X.point j).2 F) (p * (power K (-P.weight v (X.point j).2 F)).1) (p * ∑ j, (R.jets j).read φ)
    grw [count_mul_power, sub_self, pp.count le_rfl, ← neg_sub (p * ∑ _, _), Bop.count_neg, Bop.count_le_rank _ (_ - _), near j] at this
    grw [this, pp.deep.count_mul_left (θ := -P.weight v (X.point j).2 F) (t := -P.weight v (X.point j).2 F)]
    simp [R.read_apply, fun j => (R.jets j).read_copy f φ fun x k => fix x (s₂ k), ← Finset.sum_mul, count_mul_power, ← Finset.smul_sum]
  have w : 1 - (2 * m + 1) * (2 * P.slack) ≤ ((1 - P.slack) / (1 + P.slack)) ^ (2 * m + 1) := by
    have l : 1 - 2 * P.slack ≤ (1 - P.slack) / (1 + P.slack) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have := one_add_mul_sub_le_pow (a := (1 - P.slack) / (1 + P.slack)) (by linarith) (2 * m + 1)
    grw [← this, ← l]; push_cast; linarith
  rw [P.volume_thick _ a, inf_idem, Outline.volume_smul, ← Levels.volume_eq a, ← mul_assoc, ← mul_assoc] at r
  replace r := mul_right_cancel₀ (Levels.volume_eq a ▸ (pow_pos (mul_pos (a 0) (a 1)) m).ne') r
  rw [← eq_div_iff (by positivity), mul_div_assoc, ← div_pow] at r
  linarith [mul_le_mul_of_nonneg_left w z.le]

theorem DiscFractionData.deep_core {b : Back L} (t : DiscFractionData b s d q Q T Z e) (h : Stage.Tame b d.plan t.discs (s.set q) θ φ) (x : G × s.set q) :
    Deep θ ((t.fractionData.cell x).core * (t.fractionData.cell x).read φ) := by
  have k : Cells.Low φ _ _ θ := (h.tamed _ (b.rep_mem (x := (x.1, x.2.1)) (Y := s.set q) x.2.2)).outer
  exact (t.fractionData.cell x).proj_core.deep.mul (t.fractionData.deep_read (t := θ) x (k.of_le (subset_univ _) .rfl le_rfl))

namespace Spec
variable (s) (b : Back L) (b' : Back L') (v)

variable {s} (d) in
abbrev Flat (x : G × s.set q) (θ : ℝ) (φ : L.Fun) : Prop := Cells.Low φ (x.1 • d.leaves) {z | apart x.2 z ≤ d.modulus ∧ z.base ∈ P.disc q} θ

theorem eventually_back : ∀ᶠ d in s.designs G, ∀ᶠ Q in atTop, ∀ {q θ} {φ : L.Fun} {x : G × s.set q}, φ.IsSection (P.zone s.walls Q) θ →
    Cells.Low φ ((b.rep (x.1, x.2)).1 • d.leaves) (d.shape.ball (b.rep (x.1, x.2)).2 (Leaf.pw (P.frameCircle q).depth)) θ → Flat d x θ φ := by
  obtain ⟨Q₀, h⟩ := P.exists_larger b.isCompact s.walls s.size
  obtain ⟨r, h, p⟩ := (h.and self_mem_nhdsWithin).exists
  filter_upwards [s.eventually_small b.room_mem p, s.of_shape (G := G) (Cells.eventually_thin <| .of_forall fun _ => .of_forall fun _ =>
    eventually_nhdsWithin_of_forall fun w i => Making.moves_near b.isCompact (lt_min i p) : ∀ᶠ S in Cells.thin, ∀ᶠ ρ in 𝓝[>] 0,
      ∀ γ ∈ b.moves, ∀ z y : Pt (m + 1), apart z y ≤ ρ → apart (γ • z) (γ • y) ≤ min S.wide r)] with d ⟨_, room, _, _, _, l⟩ near
  filter_upwards [eventually_ge_atTop Q₀] with Q big q θ φ x sec low
  have a (z) (i : apart x.2.1 z ≤ d.modulus) := le_min_iff.1 (near _ (b.mem_moves x.1) _ z i)
  rw [← sub_sub_cancel (L.act (b.elem x.1)⁻¹ φ) φ]
  refine .sub (Cells.Low.of_le (low.act _) (by simp [Back.rep, mul_smul]) (fun z i => ?_) le_rfl) (Cells.Low.of_le (sec.invariant _) ?_ (fun z i => ?_) le_rfl) <;>
    simp only [map_inv, mem_inter_iff, mem_inv_smul_set_iff, ← smul_set_subset_iff_subset_inv_smul_set, smul_smul]
  · exact ⟨(a z i.1).1, by simpa only [Back.rep, base_move] using (P.disc_iff x.2.2.2).2 i.2⟩
  · exact (smul_set_subset_mul (b.mem_baseRegion _)).trans ((mul_subset_mul_left room).trans b.window)
  · exact ⟨P.zone_mono big (h q _ x.2.2.1 x.2.2.2 1 b.one_mem z (by simpa using i.1.trans l.le)),
      P.zone_mono big (h q _ x.2.2.1 x.2.2.2 _ (b.mem_moves x.1) _ (a z i.1).2)⟩

set_option maxHeartbeats 400000 in
theorem eventually_pair (two : 2 ≤ m) (hG : L'.toG = L.toG) (hS : L'.toSL = L.toSL) (a : Ample F) (hF : HasPoles (fence s.walls) F) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ {D E}, HasPoles (fence s.walls) D → HasPoles (fence s.walls) E → D + E ≤ F + .std _ (fun _ => w) → ∀ B θ,
      ∀ᶠ d in s.designs G, ∀ᶠ q in atTop, ∀ᶠ X in lists L (P.vertex v) {P.frameCircle q}, ∀ mem fine, ∀ᶠ Q in atTop,
        ∀ {T Z e} (t : DiscFractionData b' s d q Q T Z e) (R : Rig P X T e F) {φ χ : L.Fun} {ψ : L'.Fun}, L.sites ⊆ T → P.Nice q Q s.walls D B e φ → P.Nice q Q s.walls F B e χ →
          P.Nice q Q s.walls E B e ψ → φ.On T → χ.On T → ψ.On T → ∀ u y, Deep 0 u → Deep 0 y →
          ((R.nearPointReadingsOfPieces (d := d) mem fine).reading φ).times (fun x => t.swap • (t.fractionData.cell x).read ψ) * u =
            ((R.nearPointReadingsOfPieces mem fine).reading χ).times (fun x => t.swap • (t.fractionData.cell x).read t.fractionData.narrow) * y → ∀ x,
          Flat d x θ (op (t.swap • ((t.fractionData.cell x).core * (t.fractionData.cell x).read ψ) * u) • φ -
            op (t.swap • ((t.fractionData.cell x).core * (t.fractionData.cell x).read t.fractionData.narrow) * y) • χ) ∧ ∀ r : DiscFractionData b s d q Q T Z e,
          Flat d x θ (op (t.swap • ((r.fractionData.cell x).core * (r.fractionData.cell x).read φ * u)) • ψ -
            op (t.swap • ((r.fractionData.cell x).core * (r.fractionData.cell x).read χ * y)) • t.fractionData.narrow) := by
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun k => nhdsWithin_le_nhds (((continuous_const_mul 4).tendsto' (0 : ℝ) 0 (mul_zero _)).eventually_le_const
    (mul_pos P.slack_pos (show 0 < Sum.elim (deg F) (1 : Unit → ℝ) k from k.rec a fun _ => one_pos)))] with w (pw : 0 < w) lw D E hD hE le B θ
  obtain ⟨C, c⟩ := P.exists_wider (L := L') pw
  have x : ∀ k : Bool, HasPoles (fence s.walls) (cond k D F) := Bool.rec hF hD
  have y : ∀ k : Bool, HasPoles (fence s.walls) (cond k E (.std _ fun _ => w)) := Bool.rec (hasPoles_std _) hE
  obtain ⟨H, tame⟩ := (eventually_all.2 fun k => (s.exists_tame b (x k) (max B C)).and (s.exists_tame b' (y k) (max B C))).exists
  filter_upwards [s.eventually_twin b b' v two hG hS a pw lw hF x y (Bool.rec le_rfl le) (max B C) θ, s.of_width (Ioc_mem_nhdsGT pw), s.eventually_back b, s.eventually_back b',
    eventually_all.2 (tame · |>.1), eventually_all.2 (tame · |>.2)] with d h width back back' tame tame'
  refine h.mono fun q h => h.mono fun X h mem fine => ?_
  filter_upwards [h mem, back, back', eventually_all.2 tame, eventually_all.2 tame', tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ + H + max B C)]
    with Q h back back' tame tame' big T Z e t R φ χ ψ sT nφ nχ nψ oφ oχ oψ u y du dy eq x
  have n : ∀ k : Bool, P.Nice q Q s.walls (cond k D F) (max B C) e (cond k φ χ) ∧ P.Nice q Q s.walls (cond k E (.std _ fun _ => w)) (max B C) e (cond k ψ t.fractionData.narrow) ∧
      (cond k φ χ).On T ∧ (cond k ψ t.fractionData.narrow).On T ∧ Deep 0 (cond k u (-y)) :=
    Bool.rec ⟨nχ.mono subset_rfl (by simp) (by simp), (c _ width t.narrow).mono subset_rfl (by simp) (by simp), oχ, t.fractionData.on_narrow, dy.neg⟩
      ⟨nφ.mono subset_rfl (by simp) (by simp), nψ.mono subset_rfl (by simp) (by simp), oφ, oψ, du⟩
  obtain ⟨l₁, l₂⟩ := h t R _ _ _ sT n (fun j => by
    have k {ψ : L'.Fun} (o : ψ.On T) := (R.nearPointReadingsOfPieces mem fine).block_times (fun x => t.fractionData.fractionConstruction.off_copy (t.fractionData.fractionConstruction.off (t.fractionData.on_read o .rfl x))) j
    have := congr(R.block j * $eq)
    rw [← mul_assoc, k oψ, ← mul_assoc, k t.fractionData.on_narrow] at this
    simpa [mul_assoc, add_neg_eq_zero] using this) x
  refine ⟨?_, fun r => ?_⟩
  · have := back (.sum fun k _ => (n k).1.isSection.smul (deep_iff_nnnorm_le_power.1 (((t.deep_core (tame' k t (n k).2.1) x).perm t.swap).mul (n k).2.2.2.2))) l₁
    simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mul_neg, op_neg, neg_smul, ← sub_eq_add_neg] using this
  · have := back' (.sum fun k _ => (n k).2.1.isSection.smul (deep_iff_nnnorm_le_power.1 (((r.deep_core (tame k r (n k).1) x).mul (n k).2.2.2.2).perm t.swap))) (l₂ r)
    simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mul_neg, smul_neg, op_neg, neg_smul, ← sub_eq_add_neg] using this

end Spec
end SteinbergForms.Filling.Limit
