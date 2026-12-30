import Gln.GaussianModel.SteinbergForms.Descent.Samples.Cube

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Real Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {h n s d : ℕ} {γ η θ M : ℝ} {Z : Set Site} {C : CoinSiteAssignment Ω (Coin h n s)} {B : FreeIntComplex}
  {ω : Oper Ω B (Finset (Coin h n s)) (Vertex h n s)} {G : Cx Ω (Finset (Coin h n s))}

variable (γ C) in
abbrev base : Angles (QuasiIsoClass (C.within ⊤)) := (cond C).at (factor (.refl _) γ) ∅

def used : Vertex h n s →o Finset (Coin h n s) :=
  ⟨fun v => low v ∪ unselectedIndices v.1, by rintro _ _ ⟨p, _, _, l⟩; exact union_subset_union_left (map_subset_map.2 (toLeft_monotone l))⟩

@[simp] theorem mem_used {v : Vertex h n s} {k} : k ∈ used v ↔ k.2 = v.1 k.1.1 → .inl k.1 ∈ v.2 := mem_union.trans (by simp; tauto)

variable (γ M C) in
structure Bound : Prop where
  pos : 0 < M
  above (v θ E) : ((cond C).at (form γ v) (low v)).above (θ + 1 / 2) E ≤ M * (base γ C).above θ E
  below (v θ E) : ((cond C).at (form γ v) (low v)).below (θ - 1 / 2) E ≤ M * (base γ C).below θ E
  size {G : Cx Ω _} : G.In C.cls → C.size G ≤ M * (base γ C).mass (obj C G)
  mass (v E) : ((cond C).at (form γ v) (low v)).mass E ≤ M * (base γ C).mass E

variable (C) in
theorem Slow.exists_bound (S : Slow γ h s d) : ∃ M, Bound γ M C := by
  have m (v : Vertex h n s) : Moves (base γ C) ((cond C).at (form γ v) (low v)) (-(1 / 4)) (1 / 4) := by
    rw [base, at_congr _ (T := low v) (by simp)]; simpa only [add_zero] using S.moves (cond C) (.refl _) (W := 0) (.const 0) (by simp) v.1 v.2.toRight (low v)
  choose a pa ha using fun v => m v (1 / 4) (by norm_num)
  choose b pb hb using fun v => (m v).mass_le
  obtain ⟨c, p, hc⟩ := exists_size_le_mass (Ω := Ω) (isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ S.pos) (by simp)
  obtain ⟨M, x, y, z⟩ := ((eventually_all.2 fun v => eventually_ge_atTop (a v)).and ((eventually_all.2 fun v => eventually_ge_atTop (b v)).and
    (eventually_ge_atTop c))).exists
  exact ⟨M, p.trans_le z, fun v θ E => ((ha v θ _ E).2 (by linarith)).trans (mul_le_mul_of_nonneg_right (x v) (above_nonneg ..)),
    fun v θ E => ((ha v θ _ E).1 (by linarith)).trans (mul_le_mul_of_nonneg_right (x v) (below_nonneg ..)),
    fun g => (hc C _ g).trans (mul_le_mul_of_nonneg_right z (mass_nonneg ..)), fun v E => (hb v E).trans (mul_le_mul_of_nonneg_right (y v) (mass_nonneg ..))⟩

namespace CubeSample
variable (H : CubeSample γ η Z C ω)
include H

theorem corner_subset (a v) : ω.corner a v ⊆ used v := let ⟨_, l, e⟩ := H.corner; e a v ▸ union_subset_union_right (l _ _)

theorem liesOn {A : Set Site} {U : Vertex h n s → Set Site} (g : G.In (C.within (On A)))
    (u : ∀ v, (Z ∪ ⋃ k ∈ used v, C.sites k) ∪ A \ ⋃ k ∉ used v, C.sites k ⊆ U v) : (ω.act G).In fun v => On (U v) := by
  refine ω.isIn_act (fun v => On.mono (H.on_sub v) (.trans ?_ (Set.subset_union_left.trans (u v)))) fun m a v =>
    On.mono (On.inter (g m _).2 ?_) (Set.subset_union_right.trans (u v))
  · exact Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left subset_union_right)
  change On (⋃ k ∉ used v, C.sites k)ᶜ _
  simpa only [Set.compl_iUnion, Set.iInter_subtype] using On.iInter fun k : {k // k ∉ used v} =>
    ((CoinSiteAssignment.cls_iff _).1 (g m (ω.corner a v)).1 k).2 (notMem_mono (H.corner_subset a v) k.2)

variable (g : G.In (C.within (On Zᶜ))) (v : Vertex h n s)
include g

theorem sum_near (F : Finset ℤ) : ∑ m ∈ F, |(ω.act G).h m v / C.unit (low v) - deg ((cond C).at (form γ v) (low v)) (obj C G) m| ≤ η * C.size G :=
  (sum_le_error ..).trans (H.near H.disjoint g v agree_self)

theorem abs_le (m) : |(ω.act G).h m v / C.unit (low v) - deg ((cond C).at (form γ v) (low v)) (obj C G) m| ≤ η * C.size G := by
  simpa only [sum_singleton] using H.sum_near g v {m}

theorem sum_le (F : Finset ℤ) : ∑ m ∈ F, (ω.act G).h m v ≤ ∑ m ∈ F, deg ((cond C).at (form γ v) (low v)) (obj C G) m + η * C.size G := by
  grw [← H.sum_near g v F, ← sum_add_distrib]
  exact sum_le_sum fun m _ => (le_div_self (Cx.h_nonneg ..) (C.unit_pos _) unit_le_one).trans (sub_le_iff_le_add'.1 (le_abs_self _))

theorem h_le (m) : (ω.act G).h m v ≤ ((cond C).at (form γ v) (low v)).h (m * π - π / 2) (obj C G) + η * C.size G := by
  simpa only [sum_singleton, deg] using H.sum_le g v {m}

variable (b : Bound γ M C)
include b

theorem h_le_above {m : ℤ} (l : θ + 1 ≤ m * π - π / 2) : (ω.act G).h m v ≤ 2 * (M * (base γ C).above θ (obj C G)) + η * C.size G := by
  grw [H.h_le g, h_le_two_above (θ := θ + 1 / 2) _ _ (by linarith), b.above]

theorem h_le_below {m : ℤ} (l : m * π + π / 2 + 1 ≤ θ) : (ω.act G).h m v ≤ 2 * (M * (base γ C).below θ (obj C G)) + η * C.size G := by
  grw [H.h_le g, h_le_two_below (θ := θ - 1 / 2) _ _ (by linarith), b.below]

theorem off_le {θ' : ℝ} (l : θ ≤ 1 / 2) (u : -(1 / 2) ≤ θ') :
    off (ω.act G) v ≤ 2 * (M * ((base γ C).above θ (obj C G) + (base γ C).below θ' (obj C G))) + η * C.size G := Sample.off_le fun F z => by
  grw [H.sum_le g, sum_deg_le_tails _ _ F z, mul_add M, ← b.above v, ← b.below v]
  gcongr 2 * (?_ + ?_) + _; exacts [above_anti _ _ (by linarith), below_mono _ _ (by linarith)]
end CubeSample

variable (γ C) in
structure Trial where
  {η θ : ℝ}
  {Z : Set Site}
  {B : FreeIntComplex}
  {ω : Oper Ω B (Finset (Coin h n s)) (Vertex h n s)}
  {G : Cx Ω (Finset (Coin h n s))}
  honest : CubeSample γ η Z C ω
  isIn : G.In (C.within (On Zᶜ))
  small : |θ| ≤ 1 / 2

namespace Trial
variable (t : Trial γ C)

def err : ℝ := dev (base γ C) t.θ (obj C t.G) + t.η * C.size t.G

theorem size_nonneg : 0 ≤ t.η * C.size t.G := mul_nonneg t.honest.err_pos.le (C.size_nonneg _)
@[simp] theorem abs_err : |t.err| = t.err := abs_of_nonneg (add_nonneg (deviation_nonneg₃ ..) t.size_nonneg)
theorem bounded_deviation : Bdd ⊤ err fun t : Trial γ C => dev (base γ C) t.θ (obj C t.G) := Bdd.self.mono fun t => le_add_of_nonneg_right t.size_nonneg
theorem bdd_size : Bdd ⊤ err fun t : Trial γ C => t.η * C.size t.G := Bdd.self.mono fun _ => le_add_of_nonneg_left (deviation_nonneg₃ ..)

theorem bdd_off (S : Slow γ h s d) (v) : Bdd ⊤ err fun t : Trial γ C => off (t.ω.act t.G) v := let ⟨_, b⟩ := S.exists_bound C
  (((bounded_deviation.mul b.pos.le).mul zero_le_two).add bdd_size).mono fun t => t.honest.off_le t.isIn v b (abs_le.1 t.small).2 (abs_le.1 t.small).1
end Trial

theorem Slow.exists_mass_le (S : Slow γ h s d) : ∃ M > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n} (C : CoinSiteAssignment Ω (Coin h n s)) (pick),
    Bdd ⊤ Trial.err fun t : Trial γ C =>
      (base γ C).mass (obj C t.G) - M * ∑ R : Finset _, ∑ T, (t.ω.act t.G).h 0 ⟨pick, R.disjSum T⟩ / C.unit (R.map (picked pick)) := by
  obtain ⟨A, pA, charge⟩ := exists_charge_le h s S.pos
  obtain ⟨c, pc, N, pN, lin⟩ := exists_mass_le_lin.{1} (w := 1) (by linarith [pi_gt_three])
  refine ⟨2 * A * c⁻¹, by positivity, fun {Ω} _ _ _ n C pick => ?_⟩
  obtain ⟨M, b⟩ := S.exists_bound C
  obtain ⟨D, pD, near⟩ := exists_norm_sub_le (base γ C) one_half_pos
  have key (v : Vertex h n s) : Bdd ⊤ Trial.err fun t : Trial γ C =>
      ‖((cond C).at (form γ v) (low v)).Z (obj C t.G)‖ - c⁻¹ * ((t.ω.act t.G).h 0 v / C.unit (low v)) := by
    refine ((((Trial.bounded_deviation.mul b.pos.le).mul (M := N + 2) (by positivity)).add Trial.bdd_size).mul (inv_pos.2 pc).le).mono fun t => ?_
    rw [sub_le_iff_le_add, ← mul_add, le_inv_mul_iff₀ pc]; obtain ⟨_, _⟩ := abs_le.1 t.small
    have x₁ := (abs_le.1 (t.honest.abs_le t.isIn v 0)).1
    have x₂ := (above_anti _ _ (by linarith : t.θ + 1 / 2 ≤ 1)).trans (b.above v t.θ (obj C t.G))
    have x₃ := (below_mono _ _ (by linarith : -1 ≤ t.θ - 1 / 2)).trans (b.below v t.θ (obj C t.G))
    have x₄ := (abs_le.1 (abs_deg_sub_le ((cond C).at (form γ v) (low v)) (obj C t.G))).1
    grw [norm_Z_le_mass, lin _ 0]; simp only [Angles.lin, zero_add, zero_sub, sin_pi_div_two, cos_pi_div_two, dev] at x₂ x₃ ⊢
    linear_combination x₁ + x₄ + (N + 2) * x₂ + (N + 2) * x₃
  refine ((((Bdd.sum (s := univ) fun R _ => .sum (s := univ) fun T _ => key ⟨pick, disjSum R T⟩).mul pA.le).add (Trial.bounded_deviation.mul pD)).mul zero_le_two).mono fun t => ?_
  have a := near t.θ (obj C t.G)
  grw [norm_sub_rev, ← norm_sub_norm_le, norm_mul, norm_seen, Complex.norm_of_nonneg (mass_nonneg ..)] at a
  simp only [sum_sub_distrib, ← mul_sum, low, form, toLeft_disjSum, toRight_disjSum]
  linear_combination 2 * a + 2 * charge (cond C) pick (obj C t.G)

end SteinbergForms.Descent.Sample
