import Gln.GaussianModel.RankTwo.Points.Ruled.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.Twist
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.NarrowBases
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.NegligibleLayers
import Gln.GaussianModel.MaassForms.Variety.Cut.Existence

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Real
variable {Ω : Lin} [Tensor Ω] {S : GenericSurface Ω} {R O : Sys Ω} {d d' : Fin 2 → ℝ} {s : Multiset Member} {τ β σ η : ℝ}

namespace ScaledDeg

variable (S) in
theorem prod (s) : ScaledDeg S (S.prod s) (Member.degree s) := ⟨S.over_prod s, fun u i _ l => by simpa using S.tilt_prod (s.map (· * u)) i l⟩

theorem piece (h : IsPieceOf S.const O (S.prod s)) (o : O.Over S.const ⊤) : ScaledDeg S O fun i => Member.degree s i * (S.prod s).rank / O.rank := by
  refine ⟨o, fun u i Λ l => ?_⟩
  obtain ⟨C', C, N, A, c', c, lo, hi, x, y⟩ := (Symmetry.act S u).isPieceOf h
  have n := (Sys.over_sys.1 (x ▸ S.over_act.2 (S.over_prod s))).1
  have a := ((S.height i).tilt_pieces (A := A) c trivial c' lo l).trans ((S.height i).tilt_sub n trivial c hi l)
  rw [← Sys.rank_sys N, ← Sys.rank_sys C (A ⊔ C'), x, y] at a
  simp only [SitedFieldEmbedding.rank_sysMap, Symmetry.act_emb] at a
  have := (S.prod s).rank_nonneg
  rw [div_mul_eq_mul_div, le_div_iff₀ o.pos]
  linear_combination a + mul_nonneg (exc_nonneg C' A) ((S.height i).tilt_nonneg (sys C' A) l) + (S.prod s).rank * (prod S s).tilt u i Λ l

theorem mul (h : ScaledDeg S O d) (k : ScaledDeg S R d') : ScaledDeg S (O * R) (d + d') := by
  refine ⟨h.isOver.mul k.isOver, fun u i Λ l => ?_⟩
  have a := Bases.rat_of_tilt (S.over_act.2 h.isOver) (h.tilt u); have b := Bases.rat_of_tilt (S.over_act.2 k.isOver) (k.tilt u)
  have c := a.1.mul_deg b.1
  grw [map_mul, c.1.tilt_le i l, c.2, a.2, b.2, Pi.add_apply, add_mul]

end ScaledDeg

variable [Complete Ω] (S)

theorem Ruled.exists_cut (i : Fin 2) {t b : ℝ} (t0 : 0 < t) (lt : t < b) (e : 0 < η) : ∀ᶠ n : ℕ in atTop, ∃ (u : Member) (R C d : _) (j : ℕ), u.g = 1 ∧
    ScaledDeg S R d ∧ d i ≤ b * n * u.scale i ∧ t * 2 ^ n ≤ j ∧ Sys.IsCut S.const (S.prod (.replicate n u)) j η C R ∧ (1 - b) * R.rank < C.rank := by
  by_contra no
  obtain ⟨k, top, no⟩ := exists_seq_forall_of_frequently ((not_eventually.1 no).and_eventually (eventually_gt_atTop 0))
  replace top : Tendsto k S.variety.family.𝒰 atTop := top.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨τ, τ0, lt⟩ := exists_between lt
  obtain ⟨β, β0, β1⟩ := exists_between lt
  have τ1 := t0.trans τ0; have β2 := τ1.trans β0
  let u (a : ℝ) (i n) := Member.axis i (a / k n) (1 / k n / k n)
  have deg {a} (p : 0 < a) (i j n) : k n * (u a i n).scale j = if j = i then a else 1 / k n := by
    simpa [u, Member.block] using Member.degree_block (i := i) (j := j) p (b := 1 / k n) (by have := (no n).2; positivity) (no n).2
  have lim {a} (p : 0 < a) (i j) : Tendsto (fun n => k n * (u a i n).scale j) S.variety.family.𝒰 (𝓝 (if j = i then a else 0)) := by
    simp only [deg p]; split_ifs
    exacts [tendsto_const_nhds, tendsto_one_div_atTop_nhds_zero_nat.comp top]
  let V n := S.sys (u 1 i n) ^ k n
  let s n := ∑ j, Multiset.replicate (k n) (u β j n)
  have v : S.variety.family.Even V (Pi.single i 1) := S.even_members (fun _ => rfl) top fun j => by simpa [Pi.single_apply] using lim one_pos i j
  have box : S.variety.family.Box (fun n => S.prod (s n)) fun _ => β := by
    simpa only [s, S.prod_sum, S.prod_replicate] using S.box_members (𝓕 := S.variety.family) (m := u β) (a := fun _ => β) (fun _ => rfl) (fun _ => top)
      fun i j => by simpa using lim β2 i j
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) fun r : ℕ => box.even.over.mul (v.over.pow r)
  obtain ⟨j, time⟩ := Varieties.exists_timed v.over (v.thin (by simp)) τ1.le
  have pad := L.isPad (j := 0) (by simpa using box) fun _ => β2
  rw [pow_zero, mul_one] at pad
  obtain ⟨C, c⟩ := (pad.hasCut_exact time v (fun r => by simpa only [mul_assoc] using L.absorbed r) (by simpa)).exact time
  have small : ∀ᶠ n in S.variety.family.𝒰, Member.degree (s n) i < (β + b) / 2 := by
    simpa [s] using ((lim β2 0 i).add (lim β2 1 i)).eventually_lt_const (u := (β + b) / 2) (by fin_cases i <;> simp <;> linarith)
  obtain ⟨n, ⟨⟨small, _, light⟩, o, cut⟩, long, share⟩ := ((small.and (L.small ((b - β) / 2) (by linarith))).and (L.box.even.over.and (c.cut η e))
    |>.and ((time.time.eventually_const_lt τ0).and (c.share.eventually_const_lt (u := 1 - b) (by linarith [add_one_le_exp (-τ)])))).exists
  have p : IsPieceOf S.const (L.O n) (S.prod (L.s n)) := by simpa [L.eq, Varieties.const] using S.isPieceOf_layer (L.s n) 0 (L.prices n).1 (L.prices n).2.le
  have r := (ScaledDeg.piece p o).mul (.prod S (s n))
  refine (no n).1 ⟨u 1 i n, _, C n, _, j n, Member.axis_g, r, ?_, ?_, S.prod_replicate ▸ cut, (lt_div_iff₀ r.isOver.pos).1 share⟩
  · have := (S.prod (L.s n)).rank_nonneg; have := o.pos
    rw [mul_assoc, deg one_pos, ite_eq_left rfl, Pi.add_apply]
    grw [Member.degree_le_total (L.s n), Member.total_le_weight, (div_le_iff₀ o.pos).2 light]
    simp; linarith
  · simpa [V, ← div_eq_mul_inv, le_div_iff₀] using long.le

end RankTwoForms.Points
