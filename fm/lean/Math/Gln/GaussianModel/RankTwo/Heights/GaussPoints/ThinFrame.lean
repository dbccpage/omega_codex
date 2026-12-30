import Gln.GaussianModel.RankTwo.Heights.Frames.SmallFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.FlatProducts

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Points Real Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E) {L y c Λ η θ : ℝ}

theorem price_hull_le_parameter₃ {V : Variety Ω (Fin 2)} {a} {X : Sys Ω} (p : ∀ i, 0 < a i) (o : X.Over V.const V.field) (l : 0 ≤ Λ) : V.hull X a Λ ≤ Λ := by
  have x : V.family.Over fun _ => X := .of_forall fun _ => o
  obtain ⟨T, κ, pad, late⟩ := exists_isPad (fun _ : Unit => x) p
  rw [← V.hullAt_family, ← (late ()).2 Λ l]; exact Varieties.hullIn_le (pad.box.even.over.mul x) pad.unit_pos l

theorem eventually_hull_le (z : Member) {n : ℕ} (n0 : 0 < n) (y0 : 0 < y) (l : 0 ≤ Λ) (lt : (y + n * z.scale 0) * (y + (L + n * z.scale 1)) < c) :
    ∀ᶠ p : ℝ × ℕ in 𝓝 0 ×ˢ atTop, ∀ (F X : Sys (Fun E)) (d : Fin 2 → ℝ), F.Over (surface S j).const (surface S j).field →
      (∀ i, |d i - ![0, L] i * p.2| ≤ 2 ∧ ((surface S j).height i).Even F (d i) (p.2 : ℝ)⁻¹ (p.2 : ℝ)⁻¹) → Degrees S j (fun _ => p.1 * p.2) X →
      (surface S j).hull (F * prod S j (.replicate (n * p.2) z) * X) (fun _ => y * p.2) (Λ * p.2 ^ 2) ≤ c * p.2 ^ 2 := by
  by_contra! no
  obtain ⟨p, t, no⟩ := exists_seq_forall_of_frequently (no.and_eventually ((eventually_ge_atTop 1).prod_inr _))
  obtain ⟨no, pos⟩ := forall_and.1 no
  choose F X d f even deg big using no
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  let 𝓕 : Varieties _ _ := { (surface S j).family with unit k := (p k).2, unit_pos k := mod_cast pos k }
  have u (k) : (0 : ℝ) < (p k).2 := 𝓕.unit_pos k
  have inv := (tendsto_natCast_atTop_atTop (R := ℝ).comp t.snd).inv_tendsto_atTop
  have a : 𝓕.Even F ![0, L] := Over.even_of_tendsto (d := fun k i => d k i / (p k).2) (.of_forall f)
    (fun i => tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm (a := fun k => 2 / ((p k).2 : ℝ)) (fun k => by
      rw [div_sub' (u k).ne', norm_div, norm_of_nonneg (u k).le, mul_comm]; exact div_le_div_of_nonneg_right (even k i).1 (u k).le)
      ((tendsto_natCast_atTop_atTop.comp t.snd).const_div_atTop 2))
    fun i ε e => (inv.eventually_le_const e).mono fun k l => by
      rw [div_mul_cancel₀ _ (u k).ne']; exact (even k i).2.mono (l.trans (le_mul_of_one_le_right e.le (Nat.one_le_cast.2 (pos k)))) l
  obtain ⟨A, same⟩ := exists_spanning S j
  have b : 𝓕.Even (fun k => prod S j (.replicate (n * (p k).2) z)) fun i => n * z.scale i := ⟨.of_forall fun _ => over_prod .., fun i ε e => by
    have := z.pos i
    filter_upwards [(t.snd.const_mul_atTop' n0).eventually (A.even (min ε (ε / (n * z.scale i))) (by positivity))] with k h
    have := (h i z).mono (t' := ε * (p k).2) (by grw [min_le_right]; exact le_of_eq (by push_cast; field_simp)) (min_le_left ..)
    rw [Nat.cast_mul, mul_right_comm] at this
    rwa [show prod S j (.replicate (n * (p k).2) z) = sys ⊤ (A.member z) ^ (n * (p k).2) by rw [← same]; simp [Bases.Spanning.prod, Bases.product]]⟩
  have o : 𝓕.Over X := .of_forall fun k => (deg k).over
  have x := o.rational (a := fun _ => 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e => o.tilt_le Λ.cast_nonneg <|
    (t.fst.eventually_le_const e).mono fun k o => ((deg k).tilt i _ (mul_nonneg Λ.cast_nonneg (u k).le)).trans (mul_le_mul_of_nonneg_right o (u k).le)
  have all := (a.mul b).mul (x.1.even_zero fun i => (x.2 i).antisymm (deg_nonneg ..))
  obtain ⟨T, κ, pad, late⟩ := exists_isPad (fun _ : Unit => all.over) fun _ => y0
  have whole := pad.box.even.mul all
  have le := ((hullIn_mono whole.over pad.unit_pos l (le_max_left ..)).trans ((late ()).1.even pad.unit_pos whole (le_max_right ..)).le).trans
    (Varieties.hullIn_le whole.over pad.unit_pos (Finset.prod_nonneg fun i _ => congrFun whole.deg_eq i ▸ deg_nonneg ..))
  rw [(late ()).2 Λ l] at le
  refine (le.trans_lt (by simpa [Matrix.vecHead, Matrix.vecTail] using lt)).not_ge (𝓕.lim_mem (a := c) (b := Λ) (all.over.mono fun k o => ?_)).1
  exact ⟨(le_div_iff₀ (pow_pos (u k) 2)).2 (big k).le, (div_le_iff₀ (pow_pos (u k) 2)).2 (price_hull_le_parameter₃ (V := surface S j) (fun _ => mul_pos y0 (u k)) o (mul_nonneg l (sq_nonneg _)))⟩

variable {S j}

theorem eventually_thin {𝓛 : Legs S j} (bases : 𝓛.HasBases) (e : 0 < η) (e1 : η ≤ 1 / 2) (t0 : 0 < θ) : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ q : ℕ, ∃ C : ℝ,
    ∀ᶠ m : ℕ in atTop, ∃ (s : _) (d : Fin 2 → ℝ), (∀ i, |d i - ![0, q * β] i * m| ≤ 2 ∧ ((surface S j).height i).Even (prod S j s) (d i) (m : ℝ)⁻¹ (m : ℝ)⁻¹) ∧
      ∀ t, ∃ y O κ a, (surface S j).IsBaseAt t y (η * β) (η * β) O κ ∧ Degrees S j a (O * prod S j s) ∧ a 0 ≤ (1 + 3 * η) * β ∧
        (∀ i, 𝓛.HasSize i (C * (m * log m)) (O * prod S j s)) ∧
        𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u (O * prod S j s) Y → Y.BalancedAt 𝓛.Q.w θ (2 * η + η) (β * ((β + q * β * m) * κ)) := by
  obtain ⟨ζ, z0, z1, flat⟩ := (plainFlat S j).seeded.exists e e1
  obtain ⟨⟨C, C0, liouville⟩, C', C1, size⟩ := And.intro 𝓛.likely_balanced (𝓛.exists_hasSize_prod {1})
  have slow : Tendsto (fun r => (1 + log r) / r) atTop (𝓝 0) := by
    simpa [add_div] using tendsto_inv_atTop_zero.add isLittleO_log_id_atTop.tendsto_div_nhds_zero
  obtain ⟨r, r1, big, skew⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop ζ⁻¹).and (slow.eventually_le_const (by positivity : 0 < ζ / 4)))).exists
  have := log_nonneg r1
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (by positivity : 0 < η ^ 2 * θ / (C * (1 + C' * (2 + log r))))] with β ⟨β0, β1⟩ ⟨_, small⟩ q
  refine ⟨1 + C' * (2 + log r + 3 * q), ?_⟩
  obtain ⟨y, y0, late⟩ := bases _ (mul_pos e β0) _ (mul_pos e β0)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [cast.eventually_ge_atTop 1, (tendsto_log_atTop.comp cast).eventually_ge_atTop 1,
    ((slow.comp cast).const_mul (2 * q : ℝ)).eventually_le_const (show _ < ζ / 2 by simpa)] with m m1 (l1 : 1 ≤ log m) (skew' : _ * ((1 + log m) / m) ≤ _)
  replace skew' : q * m * ((1 + 2 * log m) / m ^ 2) ≤ ζ / 2 := le_trans (by field_simp; linarith [q.cast_nonneg (α := ℝ)]) skew'
  have qm : 0 ≤ q * β * m := by positivity
  have tiny := tendsto_inv_atTop_nhdsGT_zero.comp (cast.atTop_div_const β0)
  obtain ⟨N, N0, flat, even⟩ := ((cast.eventually_gt_atTop 0).and (tiny.eventually ((flat (β + q * β * m) β β0 r big y y0).and (nhdsWithin_le_nhds <|
    eventually_all.2 fun i => Cuts.eventually_even S j i (H := β + q * β * m + ζ * β) (ε := (m : ℝ)⁻¹) (by positivity) (by positivity))))).exists
  obtain ⟨δ, δ0, eδ, Nδ⟩ : ∃ δ > 0, (N / β)⁻¹ = δ ∧ N * δ = β := ⟨_, by positivity, rfl, by field_simp⟩
  simp only [Function.comp, eδ] at flat even
  obtain ⟨s, seed, plain, sum⟩ : ∃ s, HasSeed r β s ∧ Plain (ζ * β) δ ![β, β + q * β * m] s ∧
      ∀ i, (s.map (·.sizeIn i)).sum ≤ β * (2 + log r + ![0, q * m * (1 + 2 * log m)] i) := by
    have sq : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ m1
    refine ⟨blocks δ r N N + blocks δ (m ^ 2) 0 (q * m * N), ⟨δ, δ0, N, Nδ.ge, Multiset.le_add_right ..⟩, ?_, ?_⟩
    · convert ((plain_blocks δ0 r1 N N).add (plain_blocks δ0 sq 0 (q * m * N))).mono (ζ' := ζ * β)
        (by rw [← Nδ, log_pow]; push_cast; linear_combination N * δ * (2 * skew + skew')) using 1
      ext i; fin_cases i <;> simp [← Nδ]; ring
    have k {r : ℝ} (o : 1 ≤ r) : (Member.of δ (δ / r)).skew = log r ∧ (Member.of (δ / r) δ).skew = log r := by
      simpa [blocks] using skew_blocks (n := 1) (n' := 1) δ0 o
    simp (disch := positivity) only [blocks, Member.mirror_of, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, Member.sizeIn,
      k r1, k sq, Fin.forall_fin_two, Member.of_zero, Member.of_one, Matrix.cons_val, nsmul_eq_mul, ← Nδ, log_pow]
    push_cast
    exact ⟨by linear_combination N * δ * (skew + skew' + 3 / 4 * (z1 + e1)) + 5 / 8 * N * δ0.le, by linear_combination N * δ * (skew + (z1 + e1) / 4) + 7 / 8 * N * δ0.le⟩
  have range : ∀ i, ![β, β + q * β * m] i ∈ Icc β (β + q * β * m) := by simpa
  have zβ : ζ * β ≤ 1 := by nlinarith
  refine ⟨s, _, fun i => ⟨?_, even i s (plain.scale_le · · i) (by grw [plain.sum_le, (range i).2])⟩, fun t => ?_⟩
  · have := plain.degree i
    fin_cases i <;> simp only [abs_le, Fin.zero_eta, Fin.mk_one, Matrix.cons_val] at this ⊢ <;> constructor <;> linarith
  obtain ⟨⟨O, κ⟩, base, o⟩ := (𝓛.eventually_iff_isBaseAt_hasSize
    (p := fun x => (surface S j).IsBaseAt t y (η * β) (η * β) x.1 x.2 ∧ ∀ i, 𝓛.HasSize i (η * β) x.1) |>.2 ⟨t, fun _ _ => And.intro⟩).exists
  have κ0 := base.pos
  replace size (i) := ((o i).mul (size i s (by simpa using plain.main))).mono (H' := β * (1 + C' * (2 + log r + ![0, q * m * (1 + 2 * log m)] i)))
    (by linear_combination C' * sum i + β * e1 + β0.le / 2)
  refine ⟨y, O, κ, _, base, Degrees.mul ⟨base.over, base.tilt⟩ plain.degrees, by simp; linear_combination β * (z1 + e.le), fun i => (size i).mono ?_,
    liouville (size 0) ?_ (by rw [le_div_iff₀ (by positivity)] at small; simp; linarith) t0 (by positivity) e⟩
  · have one := one_le_mul_of_one_le_of_one_le m1 l1
    grw [show ![0, q * m * (1 + 2 * log m)] i ≤ q * m * (3 * log m) by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val]; positivity; gcongr; linarith, β1]
    linear_combination (1 + C' * (2 + log r)) * one
  have := (flat _ s range plain seed).trans (base.lower (over_prod ..) (fun _ => ⟨y0, le_rfl⟩) (by simp only [Matrix.cons_val]; positivity))
  simp only [Matrix.cons_val, ← sub_le_iff_le_add, le_div_iff₀ κ0, mul_assoc β] at this
  linear_combination this + η * β * (β + q * β * m) * κ * β1

end RankTwoForms.Heights.Gauss
