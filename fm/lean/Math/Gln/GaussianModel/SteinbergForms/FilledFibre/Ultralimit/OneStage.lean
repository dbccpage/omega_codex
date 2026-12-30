import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.DiscFrames
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G) {D E : Divisor (m + 1)}

structure Common where
  two : 2 ≤ m
  room : ℕ →o Set Site
  room_zero : room 0 = L.sites
  countable (k) : (room k).Countable
  infinite (k) : (room (k + 1) \ room k).Infinite
  unit : ℝ
  unit_pos : 0 < unit
  leaves : Set G

variable {L} (C : Common L) (P : Outline)

theorem Common.sites_subset (k) : L.sites ⊆ C.room k := C.room_zero ▸ C.room.mono k.zero_le

variable (L) in
def lists (v : Leaf.Vertex m) (V) : Filter (L.Listing v V) := L.long v V ⊓
  (𝓝 (1 : G) ×ˢ 𝓝 (0 : ℝ)).lift' (fun s => {X | ∀ j, ∀ x ∈ X.leaves j ×ˢ X.piece j, ((X.point j).1⁻¹ * x.1, dist (X.point j).2.entry x.2.entry) ∈ s}) ⊓
  ⨅ s : TopologicalSpace.Compacts SL(m + 1, ℚ_[ℓ]), 𝓟 {X | ∀ h ∈ s, ∀ j, Cells.HasMass (h • X.piece j)
    (fun i z => ((X.node j).dist i z / Leaf.pw (X.depth ((X.node j).2.1.1 i)) : NNReal)) X.mass}

structure Level where
  depth : ℕ
  list (v : Norm m) : L.Listing (P.vertex v) {P.frameCircle depth}
  quality : ℕ
  unit_eq (v) : (list v).unit = C.unit
  leaves_subset (v j) : (list v).leaves j ⊆ C.leaves

def Level.Eventually (p : Level C P → Prop) : Prop :=
  ∀ᶠ q in atTop, ∀ᶠ X in Filter.pi fun v => lists L (P.vertex v) {P.frameCircle q}, ∀ᶠ Q in atTop, ∀ a b, p ⟨q, X, Q, a, b⟩

variable {C P}

theorem eventually_long {q v} {p : L.Listing (P.vertex v) {P.frameCircle q} → Prop} (h : ∀ᶠ X in L.long (P.vertex v) {P.frameCircle q}, p X) :
    ∀ᶠ X in Filter.pi fun v => lists L (P.vertex v) {P.frameCircle q}, p (X v) := (tendsto_eval_pi _ v).eventually (mem_inf_of_left (mem_inf_of_left h))

theorem Outline.volume_smul (c : Leaf.Rim) (s : ℝ) (d : Fin 2 → ℝ) : c.volume m (s • Sum.elim d 1) = s ^ (2 * m + 1) * (d 0 * d 1) ^ m := by
  simp [Leaf.Rim.volume]; ring

theorem Outline.volume_thick (P : Outline) (c : Leaf.Rim) (a : Ample E) : c.volume m (P.thick E) = (1 + P.slack) ^ (2 * m + 1) * E.volume := by
  simp [thick, volume_smul, Divisor.volume, (a _).le]

namespace Level
variable (N : Level C P) (v : Norm m) {φ : L.Fun}

def copies : ℕ := N.quality + ⌈C.unit⁻¹⌉₊

theorem le_copies : C.unit⁻¹ ≤ N.copies := Nat.ceil_le.1 le_add_self
theorem copies_pos : (0 : ℝ) < N.copies := (inv_pos.2 C.unit_pos).trans_le N.le_copies

theorem exists_cut : ∃ e : Bop K, IsProj e ∧ e.On (C.room 1 \ L.sites) ∧ e.rank = C.unit⁻¹ / N.copies :=
  let ⟨π, o, r⟩ := exists_blocks_le (K := K) (m := fun _ : Unit => C.unit⁻¹ / N.copies) (C.infinite 0) (by have := C.unit_pos; intro; positivity)
    (by simpa using div_le_one_of_le₀ N.le_copies N.copies_pos.le)
  ⟨π (), o.proj _, C.room_zero ▸ o.on _, r _⟩

def cut := N.exists_cut.choose

abbrev share (j : (N.list v).J) : ℝ := (N.list v).share ((N.list v).leaves j)

theorem share_nonneg (j) : 0 ≤ N.share v j := by have := (N.list v).covolume_pos; unfold share Setting.Listing.share; positivity
theorem sum_share : ∑ j, N.share v j = 1 := by simpa using (N.list v).sum_share 1

def mass : Weight (N.list v).J := .ofFinset .univ (N.share v) fun j _ => N.share_nonneg v j

instance : (N.mass v).IsMean := ⟨by simp [mass, sum_share]⟩
instance : Nonempty (N.list v).J := (N.mass v).nonempty

def Ready (E : Divisor (m + 1)) : Prop :=
  Ample E ∧ (P.frameCircle N.depth).volume m (P.thick E) ≤ N.copies ∧ ∀ j, C.unit * N.share v j * (P.frameCircle N.depth).volume m (P.thick E) < 1

structure Jets (E : Divisor (m + 1)) where
  block : (N.list v).J → Bop K
  read : (N.list v).J → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  blocks : Blocks (C.room 1) block
  mul_read (j φ) : block j * read j φ = read j φ
  on_read (j) {S} {φ : L.Fun} : C.room 2 ⊆ S → φ.On S → (read j φ).On S
  deep (j) {φ : L.Fun} {t} : φ.IsBoundedByPow ((N.list v).leaves j) ((N.list v).piece j) (fun _ => Leaf.pw t) → Deep t (read j φ)
  zero : ¬N.Ready v E → block = 0
  rank (j) : N.Ready v E → N.copies * (block j).rank = N.share v j * (P.frameCircle N.depth).volume m (P.thick E)
  out : N.Ready v E → ∃ R : (N.list v).Jets (P.thick E) (C.room 2) N.cut block, ∀ j, (R j).read = read j

theorem nonempty_jets (E) : Nonempty (N.Jets v E) := by
  by_cases h : N.Ready v E
  swap; · exact ⟨0, 0, ⟨⟨fun _ => ⟨.zero, mul_zero _⟩, fun _ _ _ => mul_zero _⟩, by simp⟩, by simp, by simp, fun _ _ _ _ => .zero, by simp, by simp [h], by simp [h]⟩
  have c := N.copies_pos
  have u := C.unit_pos
  have p : 0 ≤ (P.frameCircle N.depth).volume m (P.thick E) := by have := P.slack_pos; have := E.volume_nonneg; rw [P.volume_thick _ h.1]; positivity
  obtain ⟨π, o, r⟩ := exists_blocks_le (K := K) (m := fun j => N.share v j * ((P.frameCircle N.depth).volume m (P.thick E) / N.copies))
    ((C.infinite 0).mono sdiff_subset) (fun j => mul_nonneg (N.share_nonneg v j) (by positivity))
    (by rw [← Finset.sum_mul, sum_share, one_mul]; exact div_le_one_of_le₀ h.2.1 c.le)
  obtain ⟨a, b, e⟩ := N.exists_cut.choose_spec
  have rim (j) : (N.list v).rim j = P.frameCircle N.depth := Finset.mem_singleton.1 ((N.list v).node j).1.2
  have R (j) := ((N.list v).nonempty_jet (d := P.thick E) (fun k => mul_pos (add_pos one_pos P.slack_pos) (Outline.thick_pos h.1 k)) j 1 ((N.list v).measurable j)
    ((N.list v).leaves_subset j) (C.countable 1) (C.sites_subset 1) (C.room.mono one_le_two) (C.infinite 1) a (o.proj j) b (o.on j)
    (by rw [r, N.unit_eq, e, rim, share]; field_simp) (by rw [N.unit_eq, rim]; exact h.2.2 j)).some
  exact ⟨π, fun j => (R j).read, o, fun j => (R j).mul_read, fun j => (R j).on_read,
    fun j _ _ l => deep_iff_nnnorm_le_power.2 ((R j).le (l.mono inter_subset_left (fun _ => And.left) fun _ _ => le_rfl)), (· h |>.elim), fun j _ => by rw [r]; field_simp,
    fun _ => ⟨R, fun _ => rfl⟩⟩

def jets (E) := (N.nonempty_jets v E).some
def read (E : Divisor (m + 1)) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ j, (N.jets v E).read j
abbrev all (E : Divisor (m + 1)) : Bop K := ∑ j, (N.jets v E).block j
def first : (N.list v).J := Classical.ofNonempty
def height (D : Divisor (m + 1)) : ℝ := P.weight v ((N.list v).point (N.first v)).2 D

theorem block_read (j φ) : (N.jets v E).block j * N.read v E φ = (N.jets v E).read j φ := by
  simpa [read, Jets.mul_read] using (N.jets v E).blocks.mul_sum j ((N.jets v E).read · φ)

theorem all_read (φ) : N.all v E * N.read v E φ = N.read v E φ := by simp only [Finset.sum_mul, block_read]; simp [read]
theorem on_read (h : φ.On (C.room 3)) : (N.read v E φ).On (C.room 3) := by
  simpa [read] using Bop.On.sum fun j _ => (N.jets v E).on_read j (C.room.mono (by simp : 2 ≤ 3)) h

theorem rank_all (h : N.Ready v E) : N.copies * (N.all v E).rank = (1 + P.slack) ^ (2 * m + 1) * E.volume := by
  simp [(N.jets v E).blocks.rank_sum, Finset.mul_sum, Jets.rank _ _ h, ← Finset.sum_mul, sum_share, P.volume_thick _ h.1]

structure Sec (D E : Divisor (m + 1)) where
  fn : L.Fun
  top : Bop K
  proj : IsProj top
  on_fn : fn.On (C.room 3)
  on_top : top.On (C.room 3)
  all_top : N.all v E * top = top
  top_all : top * N.all v E = top
  fn_top : op top • fn = fn
  cut : L.left N.cut fn = fn
  isSection : fn.IsSection (P.zone D.support N.quality) N.quality
  le : fn.IsBoundedByPow univ (P.zone D.support N.quality) fun z => Leaf.pw (-P.slack - P.weight v z D - P.rise N.depth z)
  near : N.copies * (top * N.read v E fn - top * (power K (-N.height v D)).1).rank ≤ P.slack
  zero : ¬(Ample D ∧ Ample E) → top = 0

variable {N v} in
def Sec.Full (S : N.Sec v D E) : Prop := N.copies * S.top.rank = (1 - P.slack) ^ (2 * m + 1) * (min (deg D 0) (deg E 0) * min (deg D 1) (deg E 1)) ^ m

instance : Nonempty (N.Sec v D E) := ⟨0, 0, ⟨.zero, mul_zero _⟩, .zero, .zero, by simp, by simp, by simp, by simp, .zero, .zero, by simpa using P.slack_pos.le, by simp⟩

def sec (D E) : N.Sec v D E := Classical.epsilon Sec.Full

theorem eventually_ready (a : Ample E) : Eventually C P (·.Ready v E) := .of_forall fun q => by
  have p : 0 ≤ C.unit * (P.frameCircle q).volume m (P.thick E) := by
    have := P.slack_pos; have := E.volume_nonneg; have := C.unit_pos; rw [P.volume_thick _ a]; positivity
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt one_pos (C.unit * (P.frameCircle q).volume m (P.thick E))
  filter_upwards [eventually_long (v := v) (Setting.eventually_share e)] with X h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((P.frameCircle q).volume m (P.thick E))] with Q k _ _
  exact ⟨a, k.trans (by simp [copies]), fun j => (mul_right_comm ..).trans_lt ((mul_le_mul_of_nonneg_left (h j).2 p).trans_lt l)⟩

theorem eventually_full (a : Ample D) (b : Ample E) : Eventually C P fun N => N.Ready v E → (N.sec v D E).Full := .of_forall fun q =>
  (eventually_long (P.onto v C.two a b q)).mono fun X h => .of_forall fun Q x y r => Classical.epsilon_spec <| by
    let N : Level C P := ⟨q, X, Q, x, y⟩
    obtain ⟨R, e⟩ := (N.jets v E).out r
    obtain ⟨φ, p, i, l, k, s, c, u, w, h⟩ := h R (N.jets v E).blocks.1 Q _ (div_pos P.slack_pos N.copies_pos)
    obtain ⟨⟨A, cA, oφ⟩, B, cB, op⟩ := And.intro φ.exists_on p.exists_on
    obtain ⟨g, f, t⟩ := exists_perm_into (C.countable 2) (cA.union cB) (C.infinite 2)
    replace t := t.trans (union_subset (inter_subset_right.trans (C.room.mono (by simp))) le_rfl)
    have F (s) (m : s ∈ L.sites) := f s (C.sites_subset 2 m)
    have J := ((N.jets v E).blocks.on_sum.mono (C.room.mono one_le_two)).fixed f
    have O := (Bop.On.perm (On.inr op) g).mono t
    obtain ⟨-, o, -⟩ := N.exists_cut.choose_spec
    refine ⟨⟨MulOpposite.op (g • p) • (L.copy g F).map φ, g • p, i.perm g,
      (((L.copy g F).on_iff.2 oφ).mono (((image_mono subset_union_left).trans t).trans subset_union_left)).smul (On.inl O), O,
      congr($J.symm * _).trans ((smul_mul' ..).symm.trans congr(g • $l)), congr(_ * $J.symm).trans ((smul_mul' ..).symm.trans congr(g • $k)),
      by rw [smul_smul, ← op_mul, (i.perm g).idem], ?_,
      ((Setting.isSection_copy F).2 u).smul (deep_iff_nnnorm_le_power.1 ((i.perm g).deep.mono (sub_self _).le)), le_smul ((Setting.le_copy F).2 w) (i.perm g).deep (by simp), ?_,
      by simp [a, b]⟩, ?_⟩
    · conv_rhs => rw [← c, (L.copy g F).left (c := N.cut) _ (o.mono (sdiff_subset_compl ..)),
        Bop.On.fixed (a := N.cut) (o.mono (sdiff_subset.trans (C.room.mono one_le_two))) f]
      exact map_smul ..
    · refine (le_div_iff₀' N.copies_pos).1 (le_trans ?_ ((Bop.rank_perm g _).trans_le ((Bop.rank_mul_le_left _ p).trans (h (N.first v)))))
      rw [sub_mul, mul_assoc p (power ..).1, power_comm, ← mul_assoc p p, i.idem]
      change (g • p * N.read v E _ - g • p * (power K (-N.height v D)).1).rank ≤ _
      simp only [read, map_smul, LinearMap.sum_apply, ← e, (R _).read_copy F _ f]
      simp [smul_sub, Finset.smul_sum, mul_assoc, height, N, Finset.sum_mul]
    · have := N.rank_all v r
      have p : 0 < (1 + P.slack) ^ (2 * m + 1) * E.volume := by have := P.slack_pos; have := b.volume_pos; positivity
      rw [P.volume_thick _ b, Outline.volume_smul] at s
      refine mul_right_cancel₀ p.ne' ?_
      rw [Bop.rank_perm, mul_assoc, s, ← mul_assoc, ← this, mul_comm]; rfl

abbrev coIn (D E : Divisor (m + 1)) (φ : L.Fun) : Bop K := (power K (-N.height v D))⁻¹.1 * N.read v E φ

def co (D : Divisor (m + 1)) (φ : L.Fun) : Bop K := (power K (-N.height v D))⁻¹.1 * N.read v D φ

theorem rank_co (D E φ) : N.copies * (N.read v E (φ - op (N.coIn v D E φ) • (N.sec v D E).fn)).rank ≤ N.copies * (N.all v E - (N.sec v D E).top).rank + P.slack := by
  set S := N.sec v D E
  have : N.read v E (φ - op (N.coIn v D E φ) • S.fn) = (N.all v E - S.top) * N.read v E (φ - op (N.coIn v D E φ) • S.fn) -
      (S.top * N.read v E S.fn - S.top * (power K (-N.height v D)).1) * N.coIn v D E φ := by
    rw [sub_mul, all_read]; simp [sub_mul, mul_sub, mul_assoc, coIn, -op_mul]; abel
  grw [this, Bop.rank_sub_le, Bop.rank_mul_le_left, Bop.rank_mul_le_left _ (N.coIn ..), mul_add, S.near]

end Level
end SteinbergForms.Filling.Limit
