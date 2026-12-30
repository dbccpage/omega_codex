import Gln.GaussianModel.RankTwo.Points.Line.BlockRank
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.Points.Line.JetConditions
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.RankTwo.Planes.Basic

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Lattices Planes Line Filter Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {k : ℕ} (g : Fin k → Equiv.Perm Site) {S : Set Site}

def block (B : G) (s w : Leg) (z : Qbar) : L.Sub Unit := univ.sup fun a => perm (g a) (Y.val ⟨B, s, w, z⟩)

structure Placed (S : Set Site) : Prop where
  apart : Pairwise fun a b => Disjoint (g a '' Y.sites) (g b '' Y.sites)
  off (a) : Disjoint (g a '' Y.sites) S

theorem block_mem_class (B s w z) : Bdl (block Y g B s w z) := Bdl.finsetSup fun _ _ => by simpa using Y.bdl _

theorem ht_block (B s w z) : ht (block Y g B s w z) ≤ k * ht (Y.val ⟨B, s, w, z⟩) :=
  (ht_finsetSup_le fun a _ => (subbundle_perm_iff (g a)).2 (Y.bdl _)).trans (by simp [ht_perm, Y.bdl])

theorem dist_block (B s w B' s' w' z) : dist (block Y g B s w z) (block Y g B' s' w' z) ≤ k * dist (Y.val ⟨B, s, w, z⟩) (Y.val ⟨B', s', w', z⟩) :=
  (dist_finsetSup ..).trans (by simp)

variable {Y g}

theorem Placed.on (h : Placed Y g S) (B s w z) : On Sᶜ (block Y g B s w z) :=
  (On Sᶜ).finsetSup fun a _ => On.mono (On.image (Y.on _) _) (h.off a).subset_compl_right

theorem Placed.rk (h : Placed Y g S) (B s w z) : rk (block Y g B s w z) = 1 - (2 ^ k)⁻¹ := by
  rw [block, rk_finsetSup_indep fun a _ b _ n => On.indep_compl (On.image (Y.on _) (g a)) (On.mono (On.image (Y.on _) _) (h.apart n).subset_compl_left)]
  norm_num [Y.rk_val, ← inv_pow]

theorem rank_block (u : UnitDegree Y) (R : ℝ) {γ : ℝ} (o : 0 < γ) : ∀ᶠ k : ℕ in atTop, ∃ h > 0, ∀ B, ∀ᶠ l in farLegs,
    ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q) (κ : Type) [Finite κ] {g : Fin k → _} {α : Type} {S : Finset α} {c ε} {v d : ℝ}, 0 < Q.scale → d * Q.scale = k * l.1 →
    Placed Y g F.sites → Jets S c ε (h * l.2 / Q.scale) → ∑ j ∈ S, ε j ≤ R * d → γ * d ≤ v → v ≤ R * d → v ≤ Nat.card κ →
    |2 ^ k * rankOn F.toActs κ v ⊤ (block Y g B l.1 l.2) S c ε - min (∑ j ∈ S, ε j) (v + d)| ≤ 2 * (γ * d) := by
  classical
  have C := Y.C_pos
  filter_upwards [u.rank_power R o, eventually_ge_atTop 1] with k ⟨h, p, H⟩ one
  refine ⟨min h (γ * h ^ 2 / (4 * Y.C ^ 2 * 2 ^ k)), by positivity, fun B => ?_⟩
  filter_upwards [H {B} isCompact_singleton, show ∀ᶠ l in farLegs, (1 : ℝ) ≤ l.1 / l.2 from preimage_mem_comap (Ici_mem_atTop 1)]
    with l H le Q _ F κ _ g α S c ε v d σ e G J m a b fit
  have s := l.1.pos
  obtain ⟨T, t, reg⟩ := exists_ex_le Y (fits_one ((one_le_div l.2.pos).1 le)) B p
  have split := sum_filter_add_sum_filter_not S (c · ∈ T) ε
  have nn : 0 ≤ ∑ j ∈ S with c j ∈ T, ε j := sum_nonneg fun j m => J.nonneg j (mem_filter.1 m).1
  have small : 2 ^ k * ∑ j ∈ S with c j ∈ T, ε j ≤ γ * d := by
    have n : #{j ∈ S | c j ∈ T} ≤ #T := card_le_card_of_injOn c (fun _ m => (mem_filter.1 m).2) (J.inj.mono (coe_subset.2 (filter_subset ..)))
    grw [sum_le_card_nsmul _ _ _ fun j m => J.le j (mem_filter.1 m).1, nsmul_eq_mul, n, t, min_le_right]
    have : (1 : ℝ) ≤ k := mod_cast one
    field_simp; nlinarith
  have H : |2 ^ k * rankOn F.toActs κ v ⊤ (block Y g B l.1 l.2) {j ∈ S | c j ∉ T} c ε - _| ≤ _ := H B rfl F κ g e G.apart G.off
    ⟨J.inj.mono (coe_subset.2 (filter_subset ..)), by positivity, fun j m => J.nonneg j (mem_filter.1 m).1, fun j m => by grw [J.le j (mem_filter.1 m).1, min_le_left]⟩
    (fun j m => by simpa [Member.problem, direction] using reg _ (mem_filter.1 m).2) (by linarith) a b fit
  have up := rankOn_union_le (κ := κ) (v := v) (S := {j ∈ S | c j ∉ T}) (T := {j ∈ S | c j ∈ T}) (c := c) F (On _).top (G.on B l.1 l.2) fun j m => J.nonneg j (mem_filter.1 m).1
  grw [union_comm, filter_union_filter_not_eq, sum_le_sum fun j m => mul_le_of_le_one_right (J.nonneg j (mem_filter.1 m).1) (show exc ⊤ (block Y g B l.1 l.2 (c j)) ≤ 1 by simp [excess_eq_rank_sub_rank_inf₂])] at up
  have lo := rankOn_mono F.toActs (κ := κ) (v := v) (N := ⊤) (A := block Y g B l.1 l.2) (c := c) (ε := ε) (filter_subset (c · ∉ T) S)
  have two : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have up := mul_le_mul_of_nonneg_left up (zero_le_one.trans two)
  have lo := mul_le_mul_of_nonneg_left lo (zero_le_one.trans two)
  have := le_mul_of_one_le_left nn two
  rw [abs_le, min_def] at H ⊢
  split_ifs at H ⊢ <;> constructor <;> linarith

end RankTwoForms.Points.Knives.Short
