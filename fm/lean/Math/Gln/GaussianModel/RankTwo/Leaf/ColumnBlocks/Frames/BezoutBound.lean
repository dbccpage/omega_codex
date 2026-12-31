import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.GenericSurface
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystems

namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Points Descent

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {X : Sys Ω} {A b ε Λ : ℝ} (ω : LegTurn)

theorem tendsto_floor_mul (p : 0 ≤ b) : Tendsto (fun δ : ℝ => ⌊b / δ⌋₊ * δ) (𝓝[>] 0) (𝓝 b) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).const_sub b) tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun _ d => (floor_mul_mem d p).1) (eventually_nhdsWithin_of_forall fun _ d => (floor_mul_mem d p).2)

theorem eventually_abs_degree_turned_sub_le (R : ℝ) (e : 0 < ε) : ∀ᶠ p in late, ∀ ω, ∀ a ∈ Set.Icc 0 R, ∀ b ∈ Set.Icc 0 R, ∀ i, |Member.degree (turned ω p a b) i - ![a, b] i| ≤ ε := by
  simpa only [degree_turned, forall_const] using eventually_abs_degree_blocksOf_sub_le R e

theorem eventually_hull_le (s) (p : 0 < b) (q : 0 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ a in atTop, S.hull (S.prod s) ![a, b] (a * Λ) ≤ a * (b + Member.degree s 1 + ε) := by
  have o := Bases.over_family (V := S.variety) (S.over_prod s)
  obtain ⟨r, deg⟩ := o.rational (a := Member.degree s) fun i Λ => o.tilt_le Λ.cast_nonneg (.of_forall fun _ => (S.tilt_prod s i (by simp)).trans (by simp))
  obtain ⟨B, row⟩ := Varieties.exists_axis S.variety.family 1 p.le
  have all := row.even.rational.mul r
  filter_upwards [eventually_hullOver_le (Finset.mem_univ 0) all.over q e, eventually_gt_atTop 0] with a h a0
  obtain ⟨V, v⟩ := Varieties.exists_axis S.variety.family 0 a0.le
  have box : S.variety.family.Box (B * V) ![a, b] := by convert row.mul v; ext i; fin_cases i <;> simp
  rw [← S.variety_hull, ← Bases.hullAt_family, (Variety.modest (V := S.variety) (S.over_prod s)).hullAt_eq box (by simp [*]) (by positivity),
    mul_right_comm, ← hullOver_univ (all.over.mul v.even.over) (by positivity)]
  grw [h V v, show Finset.univ.erase (0 : Fin 2) = {1} by decide, all.hullOver_le_deg 1 q, deg_mul row.even.rational r, row.even.deg_eq, deg]; simp

theorem box_turned {p : ℕ → ℝ × ℝ} (t : Tendsto p (hyperfilter ℕ) (𝓝[>] 0 ×ˢ atTop)) (a0 : 0 < A) (b0 : 0 < b) :
    S.variety.family.Box (fun n => S.prod (turned ω (p n) A b)) ![A, b] := by
  have pos (i) : 0 < ![A, b] i := by fin_cases i <;> simpa
  refine (S.box_members (𝓕 := S.variety.family) (fun _ => rfl) (m := fun i n => (![skew (p n).1 (p n).2, (skew (p n).1 (p n).2).mirror] i).turn ω)
    (k := fun i n => ⌊![A, b] i / (p n).1⌋₊) (fun i => tendsto_nat_floor_atTop.comp (t.fst.inv_tendsto_nhdsGT_zero.const_mul_atTop (pos i)))
    fun i j => ?_).congr (.of_forall (by simp [turned]))
  have h := (tendsto_floor_mul (pos i).le).comp t.fst
  by_cases e : j = i <;> simp only [e, ↓reduceIte]
  on_goal 1 => refine h.congr' ?_
  on_goal 2 => refine (h.div_atTop t.snd).congr' ?_
  all_goals
    filter_upwards [t.fst self_mem_nhdsWithin, t.snd.eventually_gt_atTop 0] with n (d : 0 < (p n).1) r
    fin_cases i <;> fin_cases j <;> simp [mul_div_assoc, d, r] at e ⊢

theorem exists_hull_le (s) (a0 : 0 < A) (b0 : 0 < b) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ y in 𝓝[>] 0, ∀ᶠ p in late, ∀ Z : Sys Ω,
    Z.Over S.const ⊤ → (∀ i, ∀ Λ ≥ 0, (S.height i).tilt Z Λ ≤ y) →
      S.hull (Z * (S.prod (turned ω p A b) * S.prod s)) (fun _ => y) Λ ≤ S.hull (S.prod s) ![A, b] Λ + ε + ε * Λ := by
  have curry {P : ℝ → ℝ × ℝ → Prop} (h : ∀ᶠ q in 𝓝[>] 0 ×ˢ 𝓝[>] 0 ×ˢ atTop, P q.1 q.2) : ∀ᶠ y in 𝓝[>] 0, ∀ᶠ p in late, P y p :=
    (Eventually.curry (p := fun q => P q.1 q.2) h).mono fun _ h => Descent.eventually_iff_nhdsGT_zero_atTop.2 (Eventually.curry h)
  refine curry (by_contra fun no => ?_)
  obtain ⟨q, t, no⟩ := exists_seq_forall_of_frequently (not_eventually.1 no)
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  have h := (Variety.modest (V := S.variety) (S.over_prod s)).hullAt_eq (box_turned S ω t.snd a0 b0) (by simp [a0, b0]) l
  rw [Bases.hullAt_family] at h
  have o (n) := (S.over_prod (turned ω (q n).2 A b)).mul (S.over_prod s)
  have const : Tendsto (fun (c : ℝ) (_ : Fin 2) => c) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (continuous_pi fun _ => continuous_id).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p
  obtain ⟨c, h, p⟩ := ((((tendsto_hullAt (𝓕 := S.variety.family) (.of_forall o) l).comp const).eventually_lt_const
    (h.ge.trans_lt (lt_add_of_pos_right _ e))).and self_mem_nhdsWithin).exists
  obtain ⟨d, d0, drop⟩ := Bases.hull_mul_le_hull S.variety e
  obtain ⟨n, h, m⟩ := (((S.variety.family.tendsto_lim (.of_forall fun n => termHull_mem (𝓕 := S.variety.family) (n := n) (o n) p l)).eventually_le_const h).and
    (t.fst (Ioc_mem_nhdsGT (mul_pos d0 p)))).exists
  exact no n fun Z z t => (drop (a := fun _ => c) (o n) z (fun _ => m) (fun i Λ l => (t i Λ l).trans m.2) l).trans (by simpa [Stable.termHull] using h)

end RankTwoForms.Leaf.Near
