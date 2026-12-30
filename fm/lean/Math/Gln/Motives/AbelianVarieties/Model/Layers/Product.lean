import Gln.Motives.AbelianVarieties.Model.Layers.Basic
import Gln.Motives.AbelianVarieties.Model.Layers.Kernel
import Gln.Motives.AbelianVarieties.Model.Layers.Covariance
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.ModelOverPrimes.Site
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Model Layer Set
open GaussianFoundations (Lin Sheaves Places PrimeDivisors rk)
open GaussianFoundations.Motives (redAt)
open GaussianFoundations.TestsBoundedBy (even odd)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd left right)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {S : Sites D}

theorem defect_le (ω : Site S) (q : Formula (L.Sub Unit)) : ∃ κ : ℝ → ℝ, AntitoneOn κ (Ioi 0) ∧ ∀ Δ > 0, κ Δ ∈ Icc 0 (2 * leaves q) ∧
    ∀ (φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)) p, IsProd φ ψ → |ω.share Δ (.inf (rename φ p) (rename ψ q)) - ω.share Δ p * ω.share Δ q| ≤ κ Δ - κ (2 * Δ) := by
  obtain ⟨k, k', c, c', m, h⟩ := (Rep.eval (v := ω.v) right q).layers ω.regular
  have pos {Δ : ℝ} (P : 0 < Δ) : 0 < Δ * ω.ord / 2 := half_pos (mul_pos P ω.ord_pos)
  refine ⟨fun Δ => k (Δ * ω.ord / 2) + k' (Δ * ω.ord / 2), fun a p b q le => ?_, fun Δ P => ⟨?_, fun φ ψ p i => ?_⟩⟩
  · have : a * ω.ord / 2 ≤ b * ω.ord / 2 := by have := ω.ord_pos; gcongr
    exact add_le_add (c (pos p) (pos q) this) (c' (pos p) (pos q) this)
  · obtain ⟨x, y, -⟩ := m (Δ * ω.ord / 2)
    exact ⟨add_nonneg x.1 y.1, (add_le_add x.2 y.2).trans_eq (two_mul _).symm⟩
  obtain ⟨χ, e, l, r⟩ := i.exists_emb
  have s : ω.share Δ (.inf (rename φ p) (rename ψ q)) = ω.share Δ (.inf (rename left p) (rename right q)) := by
    rw [← ω.share_emb Δ (.inf (rename left p) (rename right q)) e]
    simp only [rename, rename_rename, l, r]
  have key (a b : ℝ) (p' : 0 < b) (e : a = b + b) :
      |rk ((p.eval fun X => redAt ω.v a (left X)) ⊓ q.eval fun X => redAt ω.v a (right X)) -
        rk (p.eval fun X => redAt ω.v a (left X)) * rk (q.eval fun X => redAt ω.v a (right X))| ≤ k b + k' b - (k a + k' a) := by
    subst e
    have P := add_pos p' p'
    obtain ⟨V, o⟩ := ω.regular.exists_order P.le
    exact (rk_inf_mul ω.regular p' (eval_mem ω.regular P o even le_rfl id p)
      (eval_mem ω.regular P o odd FiniteCoverTheory.DivisibilityMarkings.Host.disjoint_halves.subset_compl_left id q)).trans (h b _)
  rw [s, ← ω.share_emb Δ p FiniteCoverTheory.DivisibilityMarkings.Host.isEmb_left, ← ω.share_emb Δ q FiniteCoverTheory.DivisibilityMarkings.Host.isEmb_right]
  simp -failIfUnchanged only [ω.share_of_pos P, expr, Formula.eval, eval_rename, show 2 * Δ * ω.ord / 2 = Δ * ω.ord by ring]
  exact key _ _ (pos P) (add_halves _).symm

theorem eventually_sub_lt {κ : ℝ → ℝ} {n ε : ℝ} (a : AntitoneOn κ (Ioi 0)) (b : ∀ c > 0, κ c ≤ n) (h : 0 < ε) :
    ∀ᶠ c in 𝓝[>] 0, κ c - κ (2 * c) < ε := by
  have t := a.tendsto_nhdsGT ⟨n, by rintro _ ⟨c, p, rfl⟩; exact b c p⟩
  have d : Tendsto (fun c : ℝ => 2 * c) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using Filter.TendstoNhdsWithinIoi.const_mul (b := (2 : ℝ)) two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  exact (t.sub (t.comp d)).eventually (gt_mem_nhds (by rwa [sub_self]))

theorem share_exact_zero {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (ω : Site S) {Δ : ℝ} (p q) : IsProd φ ψ → Δ ≤ 0 →
    ω.share Δ (.inf (rename φ p) (rename ψ q)) = ω.share Δ p * ω.share Δ q := fun i n =>
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_forall_pos_le_add fun ε h => by
    obtain ⟨κ, a, b⟩ := ω.defect_le q
    refine le_of_tendsto ((ω.tendsto_share' Δ _).sub ((ω.tendsto_share' Δ p).mul (ω.tendsto_share' Δ q))).abs ?_
    filter_upwards [depths_le n (eventually_sub_lt a (fun c p => (b c p).1.2) h), depths_pos Δ] with c l P
    exact (((b c P).2 φ ψ p i).trans (le_of_lt l)).trans_eq (zero_add _).symm

theorem share_exact_limit {I : Type} (𝒰 : Ultrafilter I) (ω : I → Site S) (Δ : I → ℝ)
    {φ ψ : I → GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (p q : Formula (I → L.Sub Unit)) :
    (∀ i, IsProd (φ i) (ψ i)) → ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in 𝒰,
      |(ω i).share (c * Δ i) (.inf (rename (fun X => φ i (X i)) p) (rename (fun Y => ψ i (Y i)) q)) -
        (ω i).share (c * Δ i) (rename (· i) p) * (ω i).share (c * Δ i) (rename (· i) q)| ≤ ε := fun H ε h => by
  have (i : I) : ∃ κ : ℝ → ℝ, AntitoneOn κ (Ioi 0) ∧ ∀ c > 0, κ c ∈ Icc 0 (2 * leaves q) ∧
      |(ω i).share (c * Δ i) (.inf (rename (φ i) (rename (· i) p)) (rename (ψ i) (rename (· i) q))) -
        (ω i).share (c * Δ i) (rename (· i) p) * (ω i).share (c * Δ i) (rename (· i) q)| ≤ κ c - κ (2 * c) := by
    rcases le_or_gt (Δ i) 0 with n | P
    · refine ⟨0, antitoneOn_const, fun c p => ⟨⟨le_rfl, mul_nonneg zero_le_two (leaves_pos q).le⟩, ?_⟩⟩
      rw [(ω i).share_exact_zero _ _ (H i) (mul_nonpos_of_nonneg_of_nonpos p.le n)]; simp
    · obtain ⟨κ, a, b⟩ := (ω i).defect_le (rename (· i) q)
      refine ⟨fun c => κ (c * Δ i), fun c (p : 0 < c) d (p' : 0 < d) le => a (mul_pos p P) (mul_pos p' P) (by gcongr), fun c p => ?_⟩
      obtain ⟨x, y⟩ := b _ (mul_pos p P)
      exact ⟨leaves_rename (· i) q ▸ x, (y _ _ _ (H i)).trans_eq (by simp only [mul_assoc])⟩
  choose κ a b using this
  have (c : ℝ) (p : 0 < c) :=
    isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (κ · c)) (Filter.Eventually.of_forall (f := (𝒰 : Filter I)) fun i => (b i c p).1)
  choose! K m t using this
  have t (c) (p : 0 < c) : Tendsto (κ · c) 𝒰 (𝓝 (K c)) := t c p
  filter_upwards [eventually_sub_lt (κ := K) (fun c p d p' le => le_of_tendsto_of_tendsto' (t d p') (t c p) fun i => a i p p' le)
    (fun c p => (m c p).2) h, self_mem_nhdsWithin] with c l (P : 0 < c)
  filter_upwards [((t c P).sub (t (2 * c) (by positivity))).eventually (gt_mem_nhds l)] with i l
  simpa only [rename_rename] using (b i c P).2.trans l.le

end ShtukaTheory.ModelOverPrimes.Site
