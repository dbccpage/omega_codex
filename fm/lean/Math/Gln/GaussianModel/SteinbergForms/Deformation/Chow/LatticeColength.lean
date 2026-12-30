import Gln.GaussianModel.SteinbergForms.Deformation.Generic.CorankIdentity

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Function

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Fintype α] [DecidableEq α] {S : Set Site} {e e' u F : Bop K}
  {θ θ' t : ℝ} {Z Z' N : K.Mod Unit} {B : K.Sub Unit}

structure IsProj (S : Set Site) (e : Bop K) : Prop where
  lies : e.On S
  norm_le : ‖e‖ ≤ 1
  idem : e * e = e

theorem lattice_le_split (e : Bop K) (n : ‖F‖ ≤ 1) : F.lattice ≤ (e * F).lattice ⊔ (1 - e).lattice :=
  (le_of_eq (by simp [sub_mul])).trans ((Bop.lattice_add_le (e * F) ((1 - e) * F)).trans (sup_le_sup_left (Bop.lattice_mul_le _ n) _))

theorem lattice_le_lat (n : ‖F‖ ≤ 1) (l : F.val.range ≤ B) : F.lattice ≤ lat B := le_inf (span_le_iff.1 (by simpa)) (Bop.norm_le_one_iff.1 n)

theorem mul_eq_zero_of_le (l : F.val.range ≤ u.val.ker) : u * F = 0 :=
  Bop.ext (Lin.Map.ext fun x => by simpa using l (Lin.Map.mem_image.2 ⟨x, by simp, rfl⟩))

theorem rank_add_rk_ker (F : Bop K) : F.rank + rk F.val.ker = 1 := by simpa [Bop.rank, add_comm] using F.val.rk_ker_add_range

namespace IsProj

theorem compl (h : IsProj S e) : IsProj S (1 - e) := ⟨Bop.On.one.sub h.lies,
  (sub_eq_add_neg 1 e ▸ IsUltrametricDist.norm_add_le_max ..).trans (by simp [h.norm_le]), by simp [sub_mul, mul_sub, h.idem]⟩

theorem lattice_eq (h : IsProj S e) : e.lattice = lat e.val.range := (lattice_le_lat h.norm_le le_rfl).antisymm <|
  ((act_one _).symm.trans (act_congr (b := e.val) (by
    rw [span_lat]; intro _ m; obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m; simpa [sub_eq_zero] using congr(Bop.val $h.idem.symm x)))).trans_le (act_mono _ inf_le_right)

end IsProj

theorem mul_le_of_concave {f : ℝ → ℝ} {k b : ℝ} (c : ConcaveOn ℝ (.Ici 0) f) (z : 0 ≤ f 0) (h : ∃ᶠ t in atTop, k * t - b ≤ f t) (p : 0 ≤ θ) : k * θ ≤ f θ := by
  refine le_of_tendsto_of_frequently (x := atTop) (f := fun t => (k - b / t) * θ) (by simpa using ((tendsto_id.const_div_atTop b).const_sub k).mul_const θ)
    (h.mp ((eventually_gt_atTop θ).mono fun t l h => ?_))
  have q := p.trans_lt l
  have o := sub_nonneg.2 ((div_le_one q).2 l.le)
  have := c.2 Set.self_mem_Ici q.le o (div_nonneg p q.le) (by simp)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ q.ne'] at this
  grw [← this, ← z, ← h]; exact le_of_eq (by field_simp; ring)

theorem exists_smith (F : Bop K) (B : K.Sub Unit) (l : t ≤ θ) : ∃ c : Bop K, ‖c‖ ≤ 1 ∧ F.lattice ≤ sub B ⊔ ball t ⊔ (F * c).lattice ∧
    c.rank ≤ F.rank ∧ (θ - t) * c.rank ≤ len (F * c).lattice (lat B ⊔ ball θ) := by
  obtain ⟨M, a, b, r⟩ := exists_generators F.lattice (sub B ⊔ ball t) F.lattice_within
  obtain ⟨x, rfl⟩ := Bop.exists_lattice M (F.lattice_within.mono a le_rfl)
  obtain ⟨c, n, rfl⟩ := Bop.lattice_le_iff.1 a
  obtain ⟨e, o, i, k⟩ := Bop.exists_proj (F * c).val.ker
  have x : F * (c * (1 - e)) = F * c := by rw [← mul_assoc, mul_sub, mul_eq_zero_of_le k.le]; simp
  have y : (c * (1 - e)).rank ≤ (F * c).rank := by grw [Bop.rank_mul_le_right, Bop.rank_one_sub i, ← rank_add_rk_ker (F * c), ← k]; simp [Bop.rank]
  have w := (F * c).lattice_within
  have v := F.lattice_within
  refine ⟨c * (1 - e), by grw [norm_mul_le, n, (IsProj.compl ⟨on_univ _, o, i⟩).norm_le, one_mul], x ▸ b, y.trans (Bop.rank_mul_le_left ..), ?_⟩
  rw [x]; refine (mul_le_mul_of_nonneg_left (y.trans ?_) (sub_nonneg.2 l)).trans (mul_gens_le_len _ _ (sub_nonneg.2 l))
  rw [Bop.rank, ← Bop.span_lattice, r]
  refine (gens_mono b le_rfl).trans ?_
  rw [sup_comm, gens_sup, ← gens_twist (θ - t)]; exact gens_anti _ (by simpa using le_sup_of_le_left inf_le_left)

variable [AdicField σ K]

namespace Fibre
variable (p : Fibre σ α) (Y : α → K.Sub Unit) (a : α)

def probed (e : Bop K) (θ : ℝ) (Z : K.Mod Unit) : ℝ := p.cost (ball θ ⊔ (1 - e).lattice) (update (fun b => lat (Y b)) a Z)

theorem probed_one (θ B) : p.probed Y a 1 θ (lat B) = p.cost (ball θ) fun b => lat (update Y a B b) := by
  simp [probed, ← comp_def lat, comp_update]

theorem corank_perm (g) : (p.corank fun b => perm g (Y b)) = p.corank Y := by
  obtain ⟨R, e, o⟩ := p.exists_chart Y
  rw [p.corank_eq e o, p.corank_eq (R := R.move g) (by rw [← perm_ordOp, e, smul_one]) fun b => by have := o b; sites, ← (perm g).rk_eq (p.spanned R Y)]
  simp [spanned]

variable {Y}

theorem exists_corank_off (c : S.Countable) (y : ∀ b, On Sᶜ (Y b)) (B) : ∃ B', On Sᶜ B' ∧ rk B' = rk B ∧ p.corank (update Y a B') = p.corank (update Y a B) := by
  choose x o _ _ e using fun b => Bop.exists_proj_off c (y b)
  obtain ⟨z, -, -, rfl⟩ := Bop.exists_proj B
  obtain ⟨g, f, k⟩ := Bop.exists_perm_off c x o fun _ : Unit => z
  refine ⟨perm g z.val.range, by simpa using Lies.span (k ()).lattice, (perm g).rk_eq _, .trans (congrArg _ (funext fun b => ?_)) (p.corank_perm _ g)⟩
  simp only [update_apply]; split_ifs; exacts [rfl, by simpa [← e] using congr((Bop.val $(f b)).range).symm]

omit [SteinbergRankThree.Datum] [Fintype α] in
theorem update_le_ball (l : Z ≤ ball 0) (b) : update (fun b => lat (Y b)) a Z b ≤ ball 0 := by rw [update_apply]; split_ifs; exacts [l, inf_le_right]

theorem probed_anti (l : θ' ≤ θ) (h : Z ≤ Z' ⊔ (ball θ' ⊔ (1 - e).lattice)) : p.probed Y a e θ' Z' ≤ p.probed Y a e θ Z :=
  p.cost_parameter_antitone_bound (by gcongr) fun b => by simp only [update_apply]; split_ifs; exacts [h, le_sup_left]

theorem probed_lat (h : IsProj S e) (y : ∀ b, On Sᶜ (Y b)) (o : On Sᶜ B) (t : 0 ≤ θ) : p.probed Y a e θ (lat B) = e.rank * p.probed Y a 1 θ (lat B) := by
  rw [probed, h.compl.lattice_eq, p.cost_colength_ball_sup_lattice (S := Sᶜ) (fun b => by rw [update_apply]; split_ifs <;> simp [*]) (update_le_ball (Z := lat B) a inf_le_right)
    (by simpa using Lies.span h.compl.lies.lattice) t, ← Bop.rank, Bop.rank_one_sub h.idem]
  simp [probed]

variable {p} in
theorem ThetaConfigurationLe.probed {q : Fibre σ α} {ε} (l : p.ThetaConfigurationLe K q θ ε) (z : 0 ≤ ε) (h : IsProj S e) (t : 0 ≤ θ) (n : Z ≤ ball 0) :
    p.probed Y a e θ Z ≤ q.probed Y a e θ Z + ε * e.rank := by
  refine (l le_sup_left (sup_le (by gcongr) (Bop.norm_le_one_iff.1 h.compl.norm_le)) (update_le_ball a n)).trans ?_
  grw [gens_anti _ (le_sup_right (a := ball θ)), Fibre.probed]; gcongr
  rw [h.compl.lattice_eq, gens_ball, lead_lat _ le_rfl, red.rk_eq, ← Bop.rank, Bop.rank_one_sub h.idem]; simp

variable [IsEmpty p.Rel]

theorem exists_probed (c : S.Countable) (y : ∀ b, On Sᶜ (Y b)) (F : Bop K) (B : K.Sub Unit) (θ) : ∃ (T : Set Site) (g : Bop K) (N : K.Mod Unit),
    S ⊆ T ∧ F.On T ∧ On T B ∧ g.On Tᶜ ∧ ‖g‖ ≤ 1 ∧ p.share K a = p.size * g.rank ∧ Lies Sᶜ N ∧ ball θ ≤ N ∧
      ∀ {e : Bop K} {Z}, e.On S → Lies T Z → p.probed Y a e θ Z = p.size * len (ball 0) (g.val.act Z ⊔ (N ⊔ (1 - e).lattice)) := by
  obtain ⟨T, t, l, f, b, o⟩ := Site.exists_large ((show ∀ᶠ T in Site.large, S ⊆ T from ⟨S, c, fun _ l _ => l⟩).and
    ((eventually_on F.val.graph).and ((eventually_on B).and (eventually_all.2 fun b => eventually_on (Y b)))))
  obtain ⟨R, d, one⟩ := p.toSpace.exists_chart K t
  refine ⟨T, ordOp K R (p.gen a), ball θ ⊔ p.sum R (update (fun b => lat (Y b)) a ⊥), l, f, b, (on_ordOp ..).mono d.subset_compl_left,
    (p.int_gen a).norm_le R, p.share_eq a one, Class.sup _ (lies_ball ..) (p.lies_sum (d.mono_left l).subset_compl_left fun b => ?_), le_sup_left, fun {e Z} h z => ?_⟩
  · rw [update_apply]; split_ifs <;> simp [y]
  rw [probed, p.cost_colength_eq_of_fits ⟨one, Class.sup _ (lies_ball ..) (Lies.compl ((Bop.On.one.sub h).mono l).lattice d.symm),
    fun b => Lies.compl (by rw [update_apply]; split_ifs <;> simp [*]) d.symm⟩]
  congr 2; refine eq_of_forall_ge_iff fun N => ?_
  simp only [sup_le_iff, sum_le, forall_update_iff _ fun b X => (ordOp K R (p.gen b)).val.act X ≤ N, act_bot, bot_le]; tauto

theorem probed_le (c : S.Countable) (y : ∀ b, On Sᶜ (Y b)) (h : IsProj S e) (h' : IsProj S e') (r : e.rank = e'.rank) (o : u.On S) (z : 0 ≤ t)
    (n : ‖u‖ ≤ (ℓ : ℝ) ^ t) (q : 0 ≤ θ) (n₁ : ‖F‖ ≤ 1) (n₂ : ‖u * (e * F)‖ ≤ 1) :
    p.probed Y a e θ F.lattice ≤ p.probed Y a e' θ (u * (e * F)).lattice + t * (p.share K a * F.rank) := by
  obtain ⟨T, g, N, l, f, -, b, g₁, s, i, w, k⟩ := p.exists_probed a c y F ⊥ θ
  replace w := within_of_le w
  have x := (p.probed_lat (B := ⊥) a h y (by simp) q).trans (r ▸ p.probed_lat (B := ⊥) a h' y (by simp) q).symm
  rw [lat_bot, k h.lies (by simp), k h'.lies (by simp), act_bot, bot_sup_eq, bot_sup_eq, mul_right_inj' p.size_pos.ne'] at x
  have v := (o.mono l).mul ((h.lies.mono l).mul f)
  rw [k h.lies f.lattice, k h'.lies v.lattice, s, ← Bop.lattice_mul, ← Bop.lattice_mul, mul_assoc, mul_left_comm t, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ p.size_pos.le
  have le {F : Bop K} (n : ‖F‖ ≤ 1) : (g * F).lattice ≤ ball 0 := (Bop.lattice_mul_le g n).trans (Bop.norm_le_one_iff.1 g₁)
  have l₁ := le n₁
  have l₂ := le n₂
  set M := (g * (u * (e * F))).lattice
  have A : len (twist t M) (N ⊔ (1 - e').lattice) ≤ len (g * F).lattice (N ⊔ (1 - e).lattice) := by
    refine len_le_of_act ((Bop.power K t).1 * (u * e)).val (by within) (le_sup_of_le_left ?_) (le_sup_of_le_left ?_)
    · rw [act_sup, ← Bop.lattice_mul]
      refine sup_le (((Bop.on_power ..).mul (o.mul h.lies)).act_le i ?_) (by simp [mul_assoc, mul_sub, h.idem])
      grw [norm_mul_le, norm_mul_le, n, h.norm_le, Bop.norm_power, mul_one, ← Real.rpow_add (one_pos.trans Bop.one_lt)]; simp
    · rw [← Bop.lattice_mul, mul_assoc, ((o.mul h.lies).commute b (disjoint_compl_right.mono_left l)).left_comm, mul_assoc, Bop.lattice_mul (Bop.power K t).1]
      simp [M]
  have C : len M (twist t M) ≤ t * (g.rank * F.rank) := by
    grw [len_le_mul_rk z le_rfl, Bop.span_lattice, ← Bop.rank, b.rank_mul v disjoint_compl_left, ← mul_assoc u, Bop.rank_mul_le_right]; exact g.rank_nonneg
  linarith [len_eq_of_le_left l₁ (N ⊔ (1 - e).lattice), len_eq_of_le_left l₂ (N ⊔ (1 - e').lattice), len_triangle M (twist t M) (N ⊔ (1 - e').lattice)]

theorem Holds.eventually_le (k : p.Holds Y a B) (c : S.Countable) (y : ∀ b, On Sᶜ (Y b)) (o : On Sᶜ B) {κ} (l : p.corank (update Y a ⊥) < κ) :
    ∀ᶠ θ in atTop, ∀ e F, IsProj S e → ‖F‖ ≤ 1 → p.probed Y a e θ F.lattice + p.share K a * len (e * F).lattice (lat B ⊔ ball θ) ≤ e.rank * (κ * θ) := by
  have lim (B) : Tendsto (fun θ => p.probed Y a 1 θ (lat B) / θ) atTop (𝓝 (p.corank (update Y a B))) := by
    simpa only [probed_one, span_lat] using p.cost_tendsto_colength_div (Y := fun b => lat (update Y a B b)) fun _ => inf_le_right
  filter_upwards [eventually_gt_atTop 0, (((lim ⊤).add (lim ⊥)).sub (lim B)).eventually_le_const (u := κ - p.share K a * (1 - rk B))
    (by unfold Holds gain at k; linarith)] with θ q x e F h n
  rw [← add_div, ← sub_div, div_le_iff₀ q] at x
  replace x := mul_le_mul_of_nonneg_left x e.rank_nonneg
  rw [mul_sub, mul_add, ← p.probed_lat a h y o q.le, ← p.probed_lat a h y (by simp) q.le, ← p.probed_lat a h y (by simp) q.le] at x
  obtain ⟨T, g, N, l, f, b, t, g₁, s, -, i, k⟩ := p.exists_probed a c y F B θ
  have w := within_of_le i
  rw [k h.lies (lies_lat.2 b), k h.lies (by simp), k h.lies (by simp), lat_top, lat_bot, act_bot, bot_sup_eq] at x
  set X := N ⊔ (1 - e).lattice
  set E := lat B ⊔ ball θ ⊔ (1 - e).lattice
  have wX : ball 0 ≲ X := w.mono le_rfl le_sup_left
  have wE : ball 0 ≲ E := by unfold E; within
  rw [Bop.norm_le_one_iff] at n
  have gF : g.val.act F.lattice ≤ ball 0 := (act_mono _ n).trans (Bop.norm_le_one_iff.1 g₁)
  have g₀ : g.val.act (ball 0) ≤ ball 0 := Bop.norm_le_one_iff.1 g₁
  have A : len (ball 0) E = e.rank * (θ - θ * rk B) := by
    unfold E; rw [h.compl.lattice_eq, len_lat_sup (S := Sᶜ) (N := lat B ⊔ ball θ) (by simpa using Lies.span h.compl.lies.lattice) (Class.sup _ (by simpa) (by simp))
      (sup_le inf_le_right (by gcongr)) (by within), ← Bop.rank, Bop.rank_one_sub h.idem, sub_sub_cancel, sup_comm, len_ball_sup (N := lat B) inf_le_right q.le,
      len_lat_ball _ q.le]
  have C : len (e * F).lattice (lat B ⊔ ball θ) ≤ len F.lattice E := len_le_of_act e.val (by within) (by
    unfold E; rw [act_sup _ _ (1 - e).lattice, ← Bop.lattice_mul]
    exact sup_le (h.lies.act_le (Class.sup _ (by simpa) (by simp)) h.norm_le) (by simp [mul_sub, h.idem])) (le_sup_of_le_left (Bop.lattice_mul ..).le)
  have e₁ := (h.compl.lies.mono l).lattice
  have D : len (g.val.act (ball 0)) (g.val.act F.lattice ⊔ (g.val.act (lat B) ⊔ X)) ≤ g.rank * len (ball 0) (F.lattice ⊔ E) := by
    rw [← len_act_of_on t (by simp) (by rw [compl_compl]; exact Class.sup _ f.lattice (Class.sup _ (Class.sup _ (by simpa) (by simp)) e₁)) (by within)]
    refine len_mono_right _ ?_ (Within.act (by within) _)
    simp only [E, X, act_sup, sup_assoc]; gcongr; exacts [(t.act_le (by simp) g₁).trans i, t.act_le (by simpa) g₁]
  have H : len (ball 0) (g.val.act F.lattice ⊔ X) + len (ball 0) (g.val.act (lat B) ⊔ X) + g.rank * len (e * F).lattice (lat B ⊔ ball θ) ≤
      len (ball 0) (g.val.act (ball 0) ⊔ X) + len (ball 0) X + g.rank * len (ball 0) E := by
    rw [len_eq_of_le_left n E]
    linarith [len_eq_of_le_left gF X, len_eq_of_le_left gF (g.val.act (lat B) ⊔ X), len_mono_right (g.val.act F.lattice) (le_sup_right : X ≤ g.val.act (lat B) ⊔ X),
      len_eq_of_le_left g₀ (g.val.act F.lattice ⊔ (g.val.act (lat B) ⊔ X)), mul_le_mul_of_nonneg_left C g.rank_nonneg,
      len_mono_right (ball 0) (by order : g.val.act (ball 0) ⊔ X ≤ g.val.act (ball 0) ⊔ (g.val.act F.lattice ⊔ (g.val.act (lat B) ⊔ X)))]
  rw [A] at H; rw [s] at x ⊢; rw [k h.lies f.lattice]; linarith [mul_le_mul_of_nonneg_left H p.size_pos.le]

end Fibre
end SteinbergForms.Deform
