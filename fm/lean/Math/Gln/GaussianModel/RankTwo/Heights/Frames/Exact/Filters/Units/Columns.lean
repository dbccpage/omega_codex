import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.ProportionComparison
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.LimitNets
import Gln.GaussianModel.RankTwo.Points.Balance.GaussExponent

namespace RankTwoForms.Points.Balance.Nets
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology Equiv
open scoped BigOperators

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w g : Weight P} {G : Grids K w} {Γ : G.Gauss g} {𝒩 : Nets K w} {A : P → K.Sub Unit}
  {N : K.Sub Unit} {Y : K.Mod Unit} {a b c d d' k β : ℝ}

theorem IsLimit.line_le (h : 𝒩.IsLimit G) {f : Row K P → ℝ} (d : Bdd f) (k : ∀ᶠ C in G.filter, ∀ (r : C.ρ) (π : Perm C.γ), (G.mean fun ω => f ⟨net C ω, r, π⟩) ≤ c) : 𝒩.line f ≤ c := by
  obtain ⟨u, _, l, e⟩ := h
  have b := G.mean.bdd_apply (f := fun (C : Grid K P G.Ω) ω => 𝔼 p : C.ρ × Perm C.γ, f ⟨net C ω, p⟩)
    ((bdd_expect (f := fun x p => f ⟨x, p⟩) d).comp fun y : Grid K P G.Ω × G.Ω => net y.1 y.2)
  rw [line, pick_apply, e]
  refine (u.mono_ae (g := fun _ => c) (((k.and (eventually_nonempty G)).filter_mono l).mono fun C ⟨k, _, _⟩ => ?_) b).trans (by simp)
  simp only [Nets.mean_expect]; exact expect_le univ_nonempty fun _ _ => k _ _

theorem _root_.RankTwoForms.Points.Balance.Net.lat_inf_row_le (x : Net K P) (l : ∀ z, A z ≤ N) (n : Lies x.sitesᶜ (lat N)) (Θ r t) :
    lat N ⊓ x.row A (ball Θ) r univ ≤ x.row A (twist Θ (lat N)) r t := by
  refine Finset.le_inf fun c _ => (inf_le_inf (lat_le_sub _) (Finset.inf_le (mem_univ c))).trans ?_
  have o := x.cone.on_ker r c
  have := mul_le_sup (I' := ball Θ) (J := x.cone.ker r c) le_rfl n (by sites) (by sites) o
  rw [mul_lat (by sites [lies_lat.1 n]), ball_mul_eq] at this
  rw [Net.cell, Net.cell, sup_right_comm, sup_comm, inf_comm, sup_inf_assoc_of_le _ (sub.mono (l _))]; order

variable [HasLim A]

theorem HasDeg.zero_le (h : 𝒩.HasDeg A Y d) (b : Y ≲ ball 0) : 0 ≤ d := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun Θ => w.share A (span Y) * Θ / 2 + d) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun Θ (p : 0 < Θ) => le_of_mul_le_mul_left ?_ p)
  linarith [(𝒩.len_nonneg b 0 ⟨Θ, le_rfl⟩).trans (h.degLE b le_rfl Θ p.le 0 le_rfl)]

theorem IsLimit.jensen (lim : 𝒩.IsLimit G) (sees : Γ.Sees (sampledSystem₂ N A) β) (l : ∀ z, A z ≤ N) (h : 𝒩.HasDeg A (lat N) d) (h' : 𝒩.HasDeg A Y d') (p : 0 ≤ k)
    (lo : twist k (lat N) ≤ Y) (hi : Y ≤ lat N) : d' - d + w (gap A Y (twist k (lat N))) ≤ g (gap A Y (ball k)) := by
  refine le_of_tendsto_of_tendsto ((h'.sub h).add_const _) (add_zero (g _) ▸
    (tendsto_id.const_div_atTop (k * g (gap A Y (ball k)) + w.share A N * (4 * k * (β + k)) + 1)).const_add _) ?_
  filter_upwards [eventually_gt_atTop 0] with m q
  have b : Y ≲ ball 0 := by within
  have v : Y ≲ twist m (twist k (lat N)) := by within
  have key := lim.line_le (f := fun y => y.len A Y (twist m (twist k (lat N))) 0 m - y.len A (twist k (lat N)) (twist m (twist k (lat N))) 0 m)
    ((Row.bdd_len' v).sub (Row.bdd_len' (by within))) (((Skew.sees_copy sees l hi p (add_nonneg q.le p) one_pos).and
      (G.off (exists_lies (lat N)).choose_spec.1)).mono fun C ⟨s, o⟩ r π => (G.mean.mono (fun ω => ?_)
        (((Row.bdd_len' v).sub (Row.bdd_len' (by within))).comp fun ω => (⟨net C ω, r, π⟩ : Row K P))
        ((Bdd.const _).mul (ValuedField.bdd_len _ _ (WithinAll.const (by within)).sup_left))).trans (s r))
  · rw [Weight.map_sub] at key
    erw [line_len, line_len] at key
    rw [𝒩.len_eq b ((twist m).mono lo) q.le, 𝒩.len_eq (by within) le_rfl q.le, mean_gap_add (twist_le _ q.le) lo, surplus_twist,
      le_antisymm (by simpa using span.mono hi) (span.mono lo)] at key
    simp only [id]; field_simp; linarith
  · have e : C.van A ω {r} univ (m + k) = (net C ω).row A (ball (m + k)) r univ := by
      simp only [Grid.van, Cone.van, inf_singleton, Net.row]
      congr 1; ext1 c; rw [Net.cell, Hom.map_sup]; ac_rfl
    have i := (net C ω).lat_inf_row_le l (Lies.compl (exists_lies (lat N)).choose_spec.2 o) (m + k) r (seg π 0 m)
    have s := len_sup_eq Y (twist k (lat N)) ((net C ω).row A (twist m (twist k (lat N))) r (seg π 0 m)) ((sup_of_le_left lo).symm ▸ v.trans (Net.le_row ..).within)
    rw [sup_of_le_left lo] at s
    simp only [Row.len, Net.rowLen, Grid.len]
    rw [s, ← mul_sub, add_sub_cancel_right, e, twist_twist, ← len_inf_of_le (Z := _ ⊔ (net C ω).row A (ball _) r univ) hi, sup_inf_assoc_of_le _ (lo.trans hi), inf_comm]
    exact mul_le_mul_of_nonneg_left (ValuedField.len_mono le_rfl (sup_le_sup_left i _)) (net C ω).unit_pos.le

end RankTwoForms.Points.Balance.Nets

namespace RankTwoForms.Heights.Space.Valid
open GaussianFoundations GaussianFoundations.Galois Maass Points Balance Component ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w g : Weight P} [w.IsMean] {G : Grids K w} {Γ : G.Gauss g} {N : Space K P} {a b β θ : ℝ} {Y : K.Mod Unit}

theorem share_le_gauss_min (n : N.Valid) (row : G.RowBound N.toSample₂ b) (col : G.swap.RowBound N.toSample₂ a) (sees : Γ.Sees N.toSample₂ β) (p : 0 ≤ θ) (hi : Y ≤ N.lat) :
    N.share w (fun _ => θ) Y ≤ N.share g (fun _ => θ) Y + min a b := by
  have := n.hasLim; have pos := n.rank_pos
  have le : Y ⊔ twist θ N.lat ≤ N.lat := sup_le hi (twist_le _ p)
  have v : N.lat ≲ Y ⊔ twist θ N.lat := ⟨θ, le_sup_right⟩
  have o : N.lat ≲ ball 0 := by within
  have e (v : Weight P) : v (gap (fun z => N.source ⊓ N.kernel z) (Y ⊔ twist θ N.lat) (twist θ N.lat)) = N.rank * N.share v (fun _ => θ) Y :=
    .trans (v.congr fun z => (len_sup_of_le le_sup_left).trans (len_congr_right (inf_vanish (m := fun _ => θ) (hi.trans (lat_le_sub _)) (lat_le_sub _)))) (n.lenShare_eq ..)
  obtain ⟨𝒩, lim⟩ := Nets.exists_isLimit G
  have R := lim.deg row; have C := lim.swap.deg col
  rw [n.rank_toSample] at R C
  rw [Space.toSample₂, ← sampled_inf_kernel] at R C sees
  rw [Nets.deg_samp_iff] at R C
  obtain ⟨d, ld, r⟩ := R.exists_hasDeg o
  obtain ⟨c, lc, k⟩ := C.exists_hasDeg o
  obtain ⟨d', -, r'⟩ := R.exists_of_le o le v
  obtain ⟨c', -, k'⟩ := C.exists_of_le o le v
  have J := lim.jensen sees (fun _ => inf_le_left) r r' p le_sup_right le
  rw [show gap _ _ (ball θ) = gap (fun z => N.source ⊓ N.kernel z) _ (twist θ N.lat) from funext fun z => (Skew.len_twist_lat le inf_le_left θ).symm, e, e] at J
  have := Nets.type_eq o r k r' k' le v; have := r'.zero_le (le.within.trans o); have := k'.zero_le (le.within.trans o)
  simp only [Weight.const, Weight.IsMean.mass_eq] at ld lc
  obtain h | h := min_choice a b <;> rw [h] <;> exact le_of_mul_le_mul_left (by linarith) pos

end RankTwoForms.Heights.Space.Valid
