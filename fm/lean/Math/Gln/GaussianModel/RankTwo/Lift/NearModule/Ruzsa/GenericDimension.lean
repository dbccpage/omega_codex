import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystemProducts
import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.FlatProducts
import Gln.GaussianModel.RankTwo.Heights.Frames.BalanceDescent
import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Heights.Cuts Points Set Varieties

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)
  {a b x : Fin 2 → ℝ} {c c' : Leg} {δ δ' ε ξ : ℝ} {X Y : Sys (Fun E)} {s : Multiset Member}

def Precise (δ : ℝ) (a : Fin 2 → ℝ) (X : Sys (Fun E)) : Prop := ∃ D s, Degrees S j (fun _ => δ) D ∧ Plain δ δ a s ∧ D * Heights.prod S j s = X

variable {S j}

namespace Precise

theorem nonneg : Precise S j δ a X → 0 ≤ δ | ⟨_, _, _, p, _⟩ => p.nonneg

theorem «over» : Precise S j δ a X → X.Over (surface S j).const (surface S j).field | ⟨_, s, d, _, e⟩ => e ▸ d.over.mul (over_prod S j s)

theorem mono (h : Precise S j δ a X) (l : δ ≤ δ') : Precise S j δ' a X :=
  let ⟨D, s, d, p, e⟩ := h; ⟨D, s, d.mono fun _ => l, p.mono l l, e⟩

theorem of_plain (p : Plain δ δ a s) : Precise S j δ a (Heights.prod S j s) := ⟨1, s, Degrees.one.mono fun _ => p.nonneg, p, one_mul _⟩

theorem of_degrees (d : Degrees S j (fun _ => δ) X) : Precise S j δ 0 X := ⟨X, 0, d, Plain.zero.mono (d.nonneg 0), by simp⟩

theorem mul (h : Precise S j δ a X) (k : Precise S j δ' b Y) : Precise S j (δ + δ') (a + b) (X * Y) := by
  obtain ⟨⟨D, s, d, p, rfl⟩, D', s', d', p', rfl⟩ := And.intro h k
  exact ⟨_, _, d.mul d', (p.mono le_rfl (by linarith [p'.nonneg])).add (p'.mono le_rfl (by linarith [p.nonneg])), by rw [Heights.prod_add, mul_mul_mul_comm]⟩

end Precise

variable (S j)

theorem eventually_hull_le {y Λ : ℝ} (a) (y0 : 0 < y) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ X, Precise S j δ a X → (surface S j).hull X (fun _ => y) Λ ≤ (y + a 0) * (y + a 1) + ε := by
  refine of_seq fun δ d0 t h => ?_
  push Not at h
  choose X h bad using h
  choose D s d h eq using h
  choose u e k using fun n => (h n).directions
  have z (i) := rational_of_degrees (S := S) (j := j) (X := fun n => ![D n, 1] i) (b := fun n _ => δ n)
    (fun n => by fin_cases i; exacts [d n, Degrees.one.mono fun _ => (d0 n).le]) fun _ => t
  have ev (i) := ((z i).1.even_zero fun l => ((z i).2 l).antisymm (deg_nonneg ..)).mul (even_exact (S := S) (j := j) (a := Pi.single i (a i)) t
    (by simpa using t.const_mul 2) (fun _ => tendsto_const_nhds) fun n => (k n i).1)
  simp only [zero_add] at ev
  have b := box_of_factors (X := X) ev (.of_forall fun n => by simp [← eq, e n, mul_assoc])
  have := ge_of_tendsto' (tendsto_hull b.even.over (fun _ => y0) (fun _ => l) tendsto_const_nhds) fun n => (bad n).le
  rw [b.hullAt_eq y0 l, Fin.prod_univ_two, le_min_iff] at this
  linarith [this.1]

theorem eventually_fits (p : 0 < a 0 * a 1) (e : 0 < ξ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ {X t O κ}, Precise S j δ a X → IsUpperBaseAt S j t δ O κ → X ∈ t → Fits S j ξ (a 0 * a 1 * κ) (O * X) := by
  obtain ⟨y, hy, y0⟩ := ((((by fun_prop : Continuous fun y : ℝ => (y + a 0) * (y + a 1)).continuousWithinAt (s := Ioi 0) (x := 0)).eventually_le_const
    (u := (1 + ξ / 3) * (a 0 * a 1)) (by simp only [zero_add]; nlinarith)).and self_mem_nhdsWithin).exists
  obtain ⟨Λ, l, eq⟩ : ∃ Λ > 0, ξ * Λ = (1 + ξ) * (a 0 * a 1) := ⟨_, by positivity, mul_div_cancel₀ _ e.ne'⟩
  obtain ⟨d, h, d0 : 0 < d⟩ := ((eventually_hull_le S j (ε := ξ / 3 * (a 0 * a 1)) a y0 l.le (by positivity)).and self_mem_nhdsWithin).exists
  filter_upwards [small (half_pos d0), small y0, small (ε := ξ / 3 * (a 0 * a 1) / Λ)] with δ ⟨_, _⟩ ⟨_, _⟩ ⟨_, s⟩ X t O κ x o m
  obtain ⟨z, ⟨_, _⟩, D, k, u⟩ := o.upper
  have h := h (D * X) (by simpa using ((Precise.of_degrees k).mul x).mono (by linarith))
  have u : (O * X).hull (surface S j).const (Λ * κ) ≤ (1 + ξ) * (a 0 * a 1) * κ :=
    (div_le_iff₀ o.pos).1 (by linarith [u X m x.over y (by linarith) Λ l.le, (le_div_iff₀ l).1 s])
  exact ⟨o.over.mul x.over, _, mul_pos l o.pos, by linarith, by rwa [← mul_assoc, eq]⟩

def blocksFor (c c' : Leg) (p : ℝ × ℝ) (x : Fin 2 → ℝ) : Multiset Member := blocksAt c c' p.1 p.2 ⌊x 0 / (c * p.1)⌋₊ ⌊x 1 / (c' * p.1)⌋₊

theorem floor_mul_mem {x : ℝ} (p : 0 ≤ x) (d : 0 < δ) : ⌊x / δ⌋₊ * δ ∈ Icc (x - δ) x :=
  ⟨by linarith [(div_lt_iff₀ d).1 (Nat.lt_floor_add_one (x / δ))], (le_div_iff₀ d).1 (Nat.floor_le (by positivity))⟩

theorem eventually_plain_blocks (p : 0 ≤ x) (e : 0 < ε) :
    ∀ᶠ r in atTop, ∀ δ ∈ Ioc 0 (ε / 2), Plain ε ε x (blocks δ r ⌊x 0 / δ⌋₊ ⌊x 1 / δ⌋₊) := by
  have t := (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (x 0 + x 1)
  filter_upwards [eventually_ge_atTop 1, t.eventually_le_const (u := ε / 2) (by simpa)] with r o l δ ⟨d, d'⟩
  have f (i) := floor_mul_mem (x := x i) (p i) d
  have := Real.log_nonneg o
  refine ((plain_blocks d o _ _).mono (ζ' := ε / 2) ?_ (by linarith)).near fun i => ?_
  · grw [add_mul, (f 0).2, (f 1).2, add_div, one_div]; exact l
  · have : |⌊x i / δ⌋₊ * δ - x i| ≤ δ := abs_le.2 ⟨by linarith [(f i).1], by linarith [(f i).2]⟩
    fin_cases i <;> simp at this ⊢ <;> linarith

theorem plain_of_norms {t} (h : Plain ε δ a s) (e : s.map (fun m => (m.g, m.scale)) = Multiset.map (fun m : Member => (m.g, m.scale)) t) : Plain ε δ a t := by
  have mem m (i : m ∈ t) : ∃ k ∈ s, k.g = m.g ∧ k.scale = m.scale := by simpa using Multiset.mem_of_le e.ge (Multiset.mem_map_of_mem _ i)
  have sum (f : (Fin 2 → ℝ) → ℝ) : (s.map (f ·.scale)).sum = (t.map (f ·.scale)).sum := by simpa using congr((Multiset.map (f ·.2) $e).sum)
  exact ⟨fun m i => let ⟨k, i, e, _⟩ := mem m i; e ▸ h.main k i, fun m i => let ⟨k, i, _, e⟩ := mem m i; e ▸ h.scale_le k i,
    fun i => sum (· i) ▸ h.degree i, (sum fun x => min (x 0 * (1 + |(x 0 / x 1).log|)) (x 1 * (1 + |(x 0 / x 1).log|))).ge.trans h.skew⟩

theorem eventually_plain (c c') (p : 0 ≤ x) (e : 0 < ε) : ∀ᶠ p in Descent.late, Plain ε ε x (blocksFor c c' p x) := by
  have c0 := c.pos; have c1 := c'.pos
  refine eventually_curry_iff.2 ?_
  filter_upwards [eventually_nhdsGT_zero_mul_left c0 (small (ε := ε / 2 / 2)), eventually_nhdsGT_zero_mul_left c1 (small (ε := ε / 2 / 2)),
    self_mem_nhdsWithin] with δ d d' d0
  filter_upwards [(tendsto_id.const_mul_atTop (div_pos c0 c1)).eventually (eventually_plain_blocks (x := ![x 0, 0]) (Fin.forall_fin_two.2 ⟨p 0, le_rfl⟩) (half_pos e)),
    (tendsto_id.const_mul_atTop (div_pos c1 c0)).eventually (eventually_plain_blocks (x := ![0, x 1]) (Fin.forall_fin_two.2 ⟨le_rfl, p 1⟩) (half_pos e)),
    eventually_gt_atTop 0] with r h k r0
  have := ((h _ d).add (k _ d')).mono (add_halves ε).le (half_le_self e.le)
  rw [show ![x 0, 0] + ![0, x 1] = x by ext i; fin_cases i <;> simp] at this
  refine plain_of_norms this ?_
  simp only [blocksFor, blocksAt, Multiset.map_add, Multiset.map_replicate, scale_skew_mul d0 r0, scale_mirror_mul d0 r0]
  simp [blocks]

end RankTwoForms.Lift.Near
