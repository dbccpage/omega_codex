import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.EvenProducts
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.YomdinInequality
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.HullHomogeneity

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Varieties Points Cuts

variable {ζ δ ε r Λ Λ' c y z : ℝ} {a : Fin 2 → ℝ} {s : Multiset Member}

theorem Plain.directions (h : Plain ζ δ a s) : ∃ t : Fin 2 → Multiset Member, s = t 0 + t 1 ∧
    ∀ i, Plain (2 * ζ) δ (Pi.single i (a i)) (t i) ∧ ((t i).map (·.sizeIn i.rev)).sum ≤ ζ := by
  classical
  obtain ⟨t, rfl, k⟩ : ∃ t : Fin 2 → Multiset Member, s = t 0 + t 1 ∧ ∀ i, ∀ m ∈ t i, m.sizeIn i.rev ≤ min (m.sizeIn 0) (m.sizeIn 1) :=
    ⟨![_, _], (Multiset.filter_add_not (fun m : Member => m.sizeIn 1 ≤ m.sizeIn 0) s).symm, 
      Fin.forall_fin_two.2 ⟨fun _ h => le_min (Multiset.mem_filter.1 h).2 le_rfl, fun _ h => le_min le_rfl (le_of_not_ge (Multiset.mem_filter.1 h).2)⟩⟩
  have u (i) : ((t i).map (·.sizeIn i.rev)).sum ≤ ζ := (Multiset.sum_map_le_sum_map _ _ (k i)).trans <| by
    have p (i) : 0 ≤ ((t i).map fun m => min (m.sizeIn 0) (m.sizeIn 1)).sum :=
      Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun m _ => (lt_min (m.sizeIn_pos _) (m.sizeIn_pos _)).le)
    have := h.skew
    simp only [Multiset.map_add, Multiset.sum_add] at this
    match i with | 0 => linarith [p 1] | 1 => linarith [p 0]
  have v (i) := (Multiset.sum_map_le_sum_map _ _ fun (m : Member) _ => m.scale_le_sizeIn _).trans (u i)
  have d (i k) : |((t i).map (·.scale k)).sum - (Pi.single i (a i) : _ → ℝ) k| ≤ 2 * ζ := by
    have v0 := v 0; have v1 := v 1; have := h.nonneg
    have := degree_nonneg (t 0) 1; have := degree_nonneg (t 1) 0
    have w := abs_le.1 (h.degree k)
    fin_cases i <;> fin_cases k <;> simp [abs_le] at w v0 v1 ⊢ <;> constructor <;> linarith
  have l : ζ ≤ 2 * ζ := by linarith [h.nonneg]
  exact ⟨t, rfl, Fin.forall_fin_two.2 ⟨⟨h.part l (d 0), u 0⟩, (add_comm (t 0) _ ▸ h).part l (d 1), u 1⟩⟩

namespace Cuts

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)}

theorem variety_hull_le {X : Sys Ω} (x : X.Over V.const V.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (l' : 0 ≤ Λ') : V.hull X a Λ' ≤ V.hull X a Λ + |Λ' - Λ| := by
  obtain ⟨B, v⟩ := exists_box V.family fun i => (p i).le
  simp only [← Bases.hullAt_family, (Variety.modest x).hullAt_eq v p, l, l']
  exact hull_le_add_abs (v.even.over.mul (.of_forall fun _ => x)) l l'

theorem tendsto_hull {X : ℕ → Sys Ω} {L : ℕ → ℝ} (x : V.family.Over X) (p : ∀ i, 0 < a i) (l : ∀ n, 0 ≤ L n) (t : Tendsto L far (𝓝 Λ)) :
    Tendsto (fun n => V.hull (X n) a (L n)) far (𝓝 (V.family.hullAt X a Λ)) := by
  have z := ge_of_tendsto' t l
  have h : Tendsto (fun n => V.hull (X n) a Λ) far (𝓝 (V.family.hullAt X a Λ)) := (Volume.tendsto_term_hull x p z).congr (by simp [Variety.family])
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (x.mono fun n x => ?_) (tendsto_iff_dist_tendsto_zero.1 t))
  simp only [Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [variety_hull_le (V := V) x p z (l n), variety_hull_le (V := V) x p (l n) z, abs_sub_comm Λ (L n)]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

theorem hull_prod (s) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : (surface S j).hull (prod S j s) a Λ = S.hull (S.prod s) a Λ := by
  obtain ⟨e, k⟩ := exists_change S j
  refine .trans ?_ (e.hull_eq (S.over_prod s) p l)
  have := e.product_eq s
  simp only [k] at this
  exact congrArg ((surface S j).hull · a Λ) this

theorem flat_blocks (r0 : 0 < r) (e : 0 < ε) (c0 : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ d > 0, ∀ a : Fin 2 → ℝ, (∀ i, c * (n * d) ≤ a i) →
    (1 - 2 * r⁻¹ - 3 * ε) * (n * d) ^ 2 ≤ (surface S j).hull (prod S j (blocks d r n n)) a ((n * d) ^ 2) := by
  obtain ⟨u, u0, hom⟩ := S.le_hull_act e
  obtain ⟨v, v0, mono⟩ := Bases.hull_le_hull S.variety e
  have m (m : Member) : S.variety.family.Rational (fun _ => S.sys m) ∧ ∀ i, S.variety.family.degree i (S.variety.family.cls fun _ => S.sys m) = m.scale i := by
    have o : S.variety.family.Over fun _ => S.sys m := .of_forall fun _ => S.over_sys m
    have ⟨x, d⟩ := o.rational (a := m.scale) fun i Λ => (Change.tilt_family ..).trans_le ((S.spanning.exactly i m).tilt_le (S.over_sys m).pos Λ.cast_nonneg)
    refine ⟨x, fun i => (degree_cls x i).trans ((d i).antisymm (neg_le_neg_iff.1 (Degree.le_of_small (fun ε => -(m.scale i * (1 - ε))) fun ε e => neg_le_neg ?_)))⟩
    obtain ⟨Λ, h, l⟩ := ((S.le_tilt_formula S.formula_coord (by norm_num [S.rk_coord]) i e).and (eventually_ge_atTop 0)).exists
    exact (S.degree_coord ▸ h m).trans ((Change.tilt_family S.variety (S.sys m) i _).ge.trans (o.tilt_le_of_nat (x.tilt_le i) (mul_nonneg l (m.pos i).le)))
  obtain ⟨⟨x, dx⟩, y, dy⟩ := And.intro (m (skew 1 r)) (m (skew 1 r).mirror)
  have vol := le_vol_add (ζ := r⁻¹) (.cls _) (.cls _) ((dx 0).trans (by simp)) ((dx 1).trans (by simp [r0])) ((dy 0).trans (by simp [r0])) ((dy 1).trans (by simp))
  rw [← cls_mul x y, ← volume_eq_vol (.cls _)] at vol
  obtain ⟨η, h, h0, h1⟩ := ((hasVolume (x.mul y) 1 zero_le_one ε e).and (small (ε := u * v * c))).exists
  filter_upwards [h, eventually_gt_atTop 0] with n h n0 d d0 a l
  replace h := (abs_le.1 h).1
  rw [show ((fun _ : ℕ => S.sys (skew 1 r)) * fun _ => S.sys (skew 1 r).mirror) ^ n = fun _ => S.prod (blocks 1 r n n) from
    funext fun _ => by simp [blocks, Members.prod, mul_pow], Bases.hullAt_family, Fintype.card_fin, one_mul] at h
  have k := hom _ (S.over_prod (blocks 1 r n n)) d d0 (η * n / u) (by positivity) (n ^ 2) (by positivity)
  rw [S.act_prod, mul_div_cancel₀ _ u0.ne', ← mul_pow, mul_comm d n, show (blocks 1 r n n).map (· * .of d d) = blocks d r n n by
    simp only [blocks, Multiset.map_add, Multiset.map_replicate, Member.mirror_of]
    congr 2 <;> ext : 1 <;> simp [funext_iff, ← Leg.real_mul, d0, r0, inv_mul_eq_div]] at k
  have w := mono (X := S.prod (blocks d r n n)) (a := a) (b := fun _ => d * (η * n / u)) (S.over_prod _)
    (fun i => ⟨by positivity, by grw [← l i, h1]; exact le_of_eq (by field_simp)⟩) (sq_nonneg (n * d))
  have : (1 - 2 * r⁻¹ - ε) * n ^ 2 ≤ S.variety.hull (S.prod (blocks 1 r n n)) (fun _ => η * n) (n ^ 2) := by
    rw [← le_div_iff₀ (by positivity)]; linarith [le_min vol (sub_le_self 1 (by positivity))]
  rw [hull_prod S j _ (fun i => lt_of_lt_of_le (by positivity) (l i)) (sq_nonneg _)]
  simp only [GenericSurface.variety_hull] at this w
  linear_combination k + w + d ^ 2 * this

theorem degree_blocks {d} (d0 : 0 < d) (r0 : 0 < r) (n i) : ((blocks d r n n).map (·.scale i)).sum = n * d * (1 + r⁻¹) := by
  fin_cases i <;> simp [blocks, d0, r0] <;> ring

theorem hull_blocks {d : ℕ → ℝ} {k : ℕ → ℕ} (r0 : 0 < r) (e : 0 < ε) (c0 : 0 < c) (p : ∀ n, 0 < d n) (t : Tendsto d far (𝓝 0)) (l : Tendsto (fun n => k n * d n) far (𝓝 c)) :
    (1 - 2 * r⁻¹ - 3 * ε) * c ^ 2 ≤ (surface S j).family.hull (fun n => prod S j (blocks (d n) r (k n) (k n))) (c ^ 2) := by
  have : Nonempty {a : Fin 2 → ℝ // ∀ i, 0 < a i} := ⟨1, by simp⟩
  have u : Tendsto k far atTop := tendsto_natCast_atTop_iff.1 <| (l.pos_mul_atTop c0 (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall p⟩).inv_tendsto_nhdsGT_zero).congr
    fun n => mul_inv_cancel_right₀ (p n).ne' _
  refine le_ciInf fun ⟨a, q⟩ => le_of_tendsto_of_tendsto ((l.pow 2).const_mul _) (tendsto_hull (.of_forall fun _ => over_prod ..) q (fun _ => sq_nonneg _) (l.pow 2)) ?_
  have := q 0; have := q 1
  filter_upwards [u.eventually (flat_blocks S j r0 e (c := min (a 0) (a 1) / (c + 1)) (by positivity)), l.eventually_le_const (lt_add_one c)] with n h b
  refine h _ (p n) a fun i => ?_
  grw [b, div_mul_cancel₀ _ (by positivity)]
  fin_cases i <;> simp

theorem _root_.RankTwoForms.Heights.Plain.exists_seed {σ} (h : Plain ζ δ a s) (seed : HasSeed r σ s) (c0 : 0 < c) (le : c ≤ σ) : ∃ (d : ℝ) (k : ℕ) (t : Fin 2 → Multiset Member),
    d ∈ Ioc 0 δ ∧ k * d ∈ Icc (c - d) c ∧ s = blocks d r k k + t 0 + t 1 ∧ ∀ i, ((t i).map (·.scale i.rev)).sum ≤ 2 * ζ := by
  obtain ⟨d, d0, k, l, i⟩ := seed
  have k0 : k ≠ 0 := by rintro rfl; simp [(c0.trans_le le).not_ge] at l
  have : ⌊c / d⌋₊ ≤ k := Nat.floor_le_of_le ((div_le_iff₀ d0).2 (le.trans l))
  obtain ⟨u, e⟩ := exists_add_of_le (le_trans (add_le_add (Multiset.replicate_mono _ this) (Multiset.replicate_mono _ this)) i)
  obtain ⟨t, rfl, p⟩ := ((e.trans (add_comm ..) ▸ h).part (b := fun i => (u.map fun m : Member => m.scale i).sum) le_rfl (by simp [h.nonneg])).directions
  refine ⟨d, _, t, ⟨d0, ?_⟩, ⟨?_, (le_div_iff₀ d0).1 (Nat.floor_le (by positivity))⟩, e.trans (add_assoc ..).symm, fun i => ?_⟩
  · simpa [d0] using h.scale_le (Points.skew d r) (Multiset.mem_of_le i (by simp [blocks, Multiset.mem_replicate, k0])) 0
  · linarith [(div_lt_iff₀ d0).1 (Nat.lt_floor_add_one (c / d))]
  · exact ((p i).1.sum_le _).trans (by fin_cases i <;> simp)

theorem flat_seeded {θ σ H : ℝ} (t0 : 0 < θ) (t1 : θ ≤ 1 / 100) (s0 : 0 < σ) (z : 2 * ζ ≤ θ ^ 4 * σ) (r0 : 0 < r) (r1 : r⁻¹ ≤ θ ^ 4) (y0 : 0 < y) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ a s, (∀ i, a i ∈ Icc σ H) → Plain ζ δ a s → HasSeed r σ s →
      (1 - 50 * θ) * (a 0 * a 1) ≤ (surface S j).hull (prod S j s) (fun _ => y) (a 0 * a 1) := by
  refine of_seq fun δ _ t h => ?_
  push Not at h
  choose a s m h seed bad using h
  choose c big ta using fun i => exists_limit (.of_forall fun n => m n i)
  choose d k u hd hk e thin using fun n => (h n).exists_seed (c := θ ^ 2 * σ) (seed n) (by positivity) (by grw [t1]; linarith)
  obtain rfl : s = _ := funext e
  have td : Tendsto d far (𝓝 0) := squeeze_zero (fun n => (hd n).1.le) (fun n => (hd n).2) t
  have tk : Tendsto (fun n => k n * d n) far (𝓝 (θ ^ 2 * σ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using td.const_sub (θ ^ 2 * σ)) tendsto_const_nhds (fun n => (hk n).1) fun n => (hk n).2
  have tb (i) := (tk.mul_const (1 + r⁻¹)).congr fun n => (degree_blocks (hd n).1 r0 (k n) i).symm
  choose b _ tu using fun l i => exists_limit_le ((ta i).add_const ζ) fun n => ⟨degree_nonneg (u n l) i, by
    have := (h n).sum_le i
    simp only [Multiset.map_add, Multiset.sum_add] at this
    match l with | 0 | 1 => linarith [degree_nonneg (u n 0) i, degree_nonneg (u n 1) i, degree_nonneg (blocks (d n) r (k n) (k n)) i]⟩
  have x := even_prod (S := S) (j := j) t (fun n m k => (h n).scale_le m (by simp [k])) tb
  have v (l) := even_prod (S := S) (j := j) t (fun n m k => (h n).scale_le m (by match l with | 0 | 1 => simp [k])) (tu l)
  have q : θ ^ 4 ≤ 1 / 100 := by grw [t1]; norm_num
  have p : 0 < θ ^ 2 * σ := by positivity
  have := inv_pos.2 r0
  have f : (1 - 36 * θ ^ 4) * (θ ^ 2 * σ * (1 + r⁻¹) * (θ ^ 2 * σ * (1 + r⁻¹))) ≤ (1 - 2 * r⁻¹ - 3 * θ ^ 4) * (θ ^ 2 * σ) ^ 2 := by
    have : 0 ≤ 1 - 36 * θ ^ 4 := by linarith only [q]
    trans (1 - 36 * θ ^ 4) * (θ ^ 2 * σ * (1 + θ ^ 4) * (θ ^ 2 * σ * (1 + θ ^ 4)))
    · gcongr
    linarith only [mul_le_mul_of_nonneg_right r1 (sq_nonneg (θ ^ 2 * σ)), show 0 ≤ (29 * θ ^ 4 + 71 * θ ^ 8 + 36 * θ ^ 12) * (θ ^ 2 * σ) ^ 2 by positivity]
  have g := hull_blocks S j r0 (pow_pos t0 4) p (fun n => (hd n).1) td tk
  have g' := hull_le_of_even x (sq_nonneg (θ ^ 2 * σ))
  have full := full_of_seed (c := c) x (v 0) (v 1) s0 t0 t1 (fun _ => ⟨by nlinarith only [p, this], by nlinarith only [p, q, r1]⟩) z
    (le_of_tendsto' (tu 0 1) (thin · 0)) (le_of_tendsto' (tu 1 0) (thin · 1)) (fun i => le_of_tendsto' ((((tb i).add (tu 0 i)).add (tu 1 i)).sub (ta i)).abs fun n => by
      have := (h n).degree i
      simp only [Multiset.map_add, Multiset.sum_add] at this; linarith only [this, (h n).nonneg]) (big · |>.1) (f.trans (g.trans g'))
  have o := ((x.mul (v 0)).mul (v 1)).over
  have c0 := mul_pos (s0.trans_le (big 0).1) (s0.trans_le (big 1).1)
  have := le_of_tendsto_of_tendsto' (tendsto_hull o (fun _ => y0) (fun n => (mul_pos (s0.trans_le (m n 0).1) (s0.trans_le (m n 1).1)).le) ((ta 0).mul (ta 1)))
    (((ta 0).mul (ta 1)).const_mul (1 - 50 * θ)) fun n => by simpa using (bad n).le
  linarith [hull_le_hullAt o (fun _ => y0) c0.le, mul_pos t0 c0]

end Cuts

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

theorem plainFlat : PlainFlat S j where
  seeded := (moderate_le (2 * 50 ^ 4) 4).mono fun η ζ e0 e1 z0 _ z H σ s0 r l y y0 => by
    have r0 := (inv_pos.2 z0).trans_le l
    simpa only [mul_div_cancel₀ η (by simp : (50 : ℝ) ≠ 0)] using flat_seeded S j (θ := η / 50) (ζ := ζ * σ) (H := H) (by positivity) (by linarith) s0
      (by linear_combination σ / 50 ^ 4 * z) r0 (by linarith [inv_le_of_inv_le₀ z0 l]) y0
  exact H ε e y y0 := by
    refine of_seq fun δ _ t h => ?_
    push Not at h
    choose a s m h bad using h
    choose c p ta using fun i => exists_limit (.of_forall fun n => m n i)
    choose u e k using fun n => (h n).directions
    have b := box_of_factors (X := fun n => prod S j (s n)) (fun i => even_exact (S := S) (j := j) (a := Pi.single i (c i)) t (by simpa using t.const_mul 2)
      (fun l => by by_cases e : l = i <;> simp [e, ta]) fun n => (k n i).1) (.of_forall fun n => by simp [e n])
    have c0 := mul_nonneg (p 0).1 (p 1).1
    have := le_of_tendsto_of_tendsto' (tendsto_hull b.even.over (fun _ => y0) (fun n => mul_nonneg (m n 0).1 (m n 1).1) ((ta 0).mul (ta 1)))
      (((ta 0).mul (ta 1)).sub_const ε) fun n => (bad n).le
    have l := hull_le_hullAt b.even.over (fun _ => y0) c0
    rw [b.hull_eq c0, Fin.prod_univ_two, min_self] at l
    linarith

theorem tendsto_unit (l : z ≤ 1 / 8) : Tendsto Prod.snd (bases S j z) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨e, -⟩ := exists_change S j
  obtain ⟨c, c0, h⟩ := e.hasBases (1 / 20) (by simp)
  obtain ⟨d, d0, small⟩ := Degree.exists_small (fun d => max (2 * d) (18 * b * d ^ 2)) (b := 1) (by simp)
  rw [max_lt_iff] at small
  obtain ⟨δ, flat, p, q⟩ := (((plainFlat S j).exact 1 (1 / 20) (by simp) _ (mul_pos c0 d0)).and (Cuts.small (ε := 1 / 2))).exists
  obtain ⟨L, o, k⟩ := exists_plain p
  obtain ⟨s, k, -⟩ := k 1 one_pos δ p 1 (by simp)
  replace k := k.mono (ζ' := δ) (by simpa using div_le_self p.le o)
  obtain ⟨O, κ, u⟩ : ∃ O κ, (surface S j).IsBaseAt ∅ (c * d) d (1 / 20) O κ := let ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h d d0 ∅; ⟨_, _, h⟩
  have x : Degrees S j (fun _ => 2) (O * prod S j s) := (Degrees.mul ⟨u.over, u.tilt⟩ k.degrees).mono fun _ => by simp only [Pi.one_apply]; linarith
  have full := (flat 1 s (by simp) k).trans (u.lower (over_prod ..) (fun _ => ⟨mul_pos c0 d0, le_rfl⟩) (by simp))
  simp only [Pi.one_apply, one_mul, ← sub_le_iff_le_add, le_div_iff₀ u.pos] at full
  filter_upwards [eventually_isUpperBaseAt {O * prod S j s}] with T h
  by_contra! n
  have := h.pos; have := u.pos; have := h.degree_pos
  have : 18 * T.2 ≤ κ := le_of_mul_le_mul_right (a := d ^ 2) (by grw [n, small.2, u.one_le]) (by positivity)
  have low {Λ} (p : 0 ≤ Λ) (l : Λ ≤ κ) : (1 - 1 / 10) * Λ ≤ (T.1 * (O * prod S j s)).hull (surface S j).const Λ := by
    have k := Sys.mul_hull_le (X := O * prod S j s) (k := (surface S j).const) u.pos.le (div_nonneg p u.pos.le) (div_le_one_of_le₀ l u.pos.le)
    grw [← full, div_mul_cancel₀ _ u.pos.ne'] at k
    grw [mul_comm T.1, ← Sys.hull_le_mul (surface S j).rich x.over.source h.over p, ← k]
    exact le_of_eq (by field_simp; ring)
  have k := h.hull (Λ := 18) (Finset.mem_singleton_self _) x (by nlinarith) (low (Λ := 9 * T.2) (by positivity) (by linarith)) (by simp)
  nlinarith [low (by positivity) this]

end RankTwoForms.Heights
