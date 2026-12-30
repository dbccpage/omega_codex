import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SectionFractions

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep Small)
open Divisor (Ample volume std)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type} (V : ValuedPow 𝒰 1 K)
  [IsScaled V]

theorem IsSlow.tendsto_diag {l} (h : IsSlow 𝒰 l) {f : ℕ → I → ℝ} {g : ℕ → ℝ} {c} (a : ∀ k, Tendsto (f k) 𝒰 (𝓝 (g k))) (b : Tendsto g atTop (𝓝 c)) :
    ∀ᶠ m in l, Tendsto (fun i => f (m i) i) 𝒰 (𝓝 c) := by
  filter_upwards [h.tendsto, h.diag fun k => Metric.tendsto_nhds.1 (a k) _ (Nat.one_div_pos_of_nat (n := k))] with m t d
  exact (b.comp t).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (d.mono fun _ d => (dist_comm ..).trans_le d.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp t))

theorem Limit.ae_forall_eq_zero [Unbounded (𝒰 : Filter I)] {P : I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {α : Type} [Countable α]
    {F : α → (∀ i, P i) → ℝ} (h : ∀ k, Weight.IsLoeb 𝒰 w (F k)) (p : ∀ k x, 0 ≤ F k x) (z : ∀ k, Weight.ulim 𝒰 w (F k) = 0) :
    ∀ᶠ x in (Weight.ulim 𝒰 w).ae, ∀ k, F k x = 0 := by
  classical
  cases isEmpty_or_nonempty α; · simp
  obtain ⟨f, s⟩ := exists_surjective_nat α
  have L (m : ℕ) (u : Finset ℕ) : Weight.IsLoeb 𝒰 w fun x => m * ∑ k ∈ u, F (f k) x := .const_mul _ <| by
    simpa only [Finset.sum_fn] using Finset.sum_induction (s := u) (F <| f ·) (Weight.IsLoeb 𝒰 w) (fun _ _ => .add) (.const 0) fun _ _ => h _
  have N (m : ℕ) (x) : 0 ≤ m * ∑ k ∈ .range m, F (f k) x := mul_nonneg (by simp) (Finset.sum_nonneg fun _ _ => p ..)
  have := ((Weight.isSigma_ulim_isLoeb 𝒰 w).lim (C := 1) (g := fun x => if ¬∀ k, F k x = 0 then 1 else 0) (fun m => (Weight.IsLoeb.const 1).min (L m (.range m)))
    (fun m x => by rw [abs_of_nonneg (le_min zero_le_one (N m x))]; simp) fun x => by
      by_cases e : ∀ k, F k x = 0
      · simp [e]
      obtain ⟨k, q⟩ := not_forall.1 (s.forall.not.1 e)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k, (tendsto_natCast_atTop_atTop.atTop_mul_const ((p _ x).lt_of_ne' q)).eventually_ge_atTop 1] with m a b
      rw [ite_eq_left e, min_eq_left (b.trans (by gcongr; exact Finset.single_le_sum (f := (F · x) ∘ f) (fun _ _ => p ..) (by simpa)))]).2
  rw [Weight.ite_const, mul_one] at this
  exact (Weight.ae_iff _).2 ((le_of_tendsto' this fun m => (Weight.mono' _ ((Weight.IsLoeb.const 1).min (L ..)).bdd (L m (.range m)).bdd
    (by simp)).trans (by simp [z])).antisymm (by simp))

theorem Limit.deep_limitBoundedOperator {a : I → Bop K} {t : ℝ} (h : ∀ s < t, ∀ᶠ i in 𝒰, Deep s (a i)) : Deep t (limitBoundedOperator V a) :=
  Bop.deep_iff.2 <| le_ball_iff_lead.2 fun r p =>
    let ⟨s, p, q⟩ := exists_between p; le_ball_iff_lead.1 (Bop.deep_iff.1 (norm_limitBoundedOperator_le V (h s q))) r p

theorem Limit.lattice_eq_ball {a : Bop K} (d : Deep 0 a) (h : lenIn 0 1 a = 1) : a.lattice = ball 0 :=
  lat_top (K := K) (ι := Unit) ▸ eq_lat (by simpa using Bop.deep_iff.1 d) (by simp [← FilledFibreForms.lenIn_eq (Bop.deep_iff.1 d), h])

def RegularFormGerms.proper (Z : RegularFormGerms n K 𝒰 X Λ) : Filter (I → X) := .countableGenerate (.range Z.pts) deriving CountableInterFilter

theorem RegularFormGerms.pts_mem (Z : RegularFormGerms n K 𝒰 X Λ) (W) : Z.pts W ∈ Z.proper := .basic ⟨W, rfl⟩

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) {v : Λ} {D E : Divisor n} {a p : I → X → Bop K} {t : ℝ}

theorem point_mem (v j) {q : (I → X) → Prop} (h : ∀ᶠ x in Z.proper, q x) : q (Z.point v j) :=
  (le_countableGenerate_iff_of_countableInterFilter (f := 𝓟 {Z.point v j})).2 (Set.range_subset_iff.2 fun W => by simpa using Z.pt_mem v j W) h rfl

theorem deep_value (h : Z.Fine a) (l : ∀ j, Deep t (limFun V a (Z.point v j))) : Deep t (Z.value V v a) := deep_of_lenIn fun s => by
  rw [Z.lenIn_value V v h]
  exact Weight.le_const (.ulim 𝒰 _) (fun j => (lenIn_le_len s le_rfl _).trans (l j).len.le) (FilledFibreForms.bdd_lenIn ..)

theorem exists_carries (h : a ∈ Z.regular (E - D)) : ∃ A, (Z.toJets V).Carries (Z.value V · a) D E A :=
  let ⟨_, c, l⟩ := ((Z.acts h).and (eventually_ge_atTop D.support)).exists; let ⟨_, x, y⟩ := c D E l rfl; ⟨_, Z.magnus_carries_limitOperator V y (Z.fine h) x⟩

theorem len_carries {A} (h : Z.Fine a) (c : (Z.toJets V).Carries (Z.value V · a) D E A) (v t) :
    len ((Z.jet V v E D).act (A.act (Z.lattice V v D))) (ball (t - Z.height v D)) = Z.unit * volume D * (Z.value V v a).len t := by
  have w := FilledFibreForms.diag_within (t := t) (Z.value V v a) (lat_within_ball (Z.space V v D) 0)
  rw [← act_comp, c.jet v, act_comp, (Z.toJets V).onto v le_rfl, ← Z.len_jets V v h, Blow.one_act]
  exact .trans (by simp [range_jet, neg_add_eq_sub]) (len_twist (-Z.height v D) _ _ w)

theorem len_lattice (v D) : len ((Z.jet V v D D).act (Z.lattice V v D)) (ball (1 - Z.height v D)) = Z.unit * volume D := by
  rw [(Z.toJets V).onto v le_rfl, len_twist_left _ _ _ (lat_within_ball ..)]; simp [len_lat_ball, range_jet, rk_space]

theorem lenIn_unit (h : p ∈ Z.regular 0) (b : ∀ᶠ x in Z.proper, Deep 0 (limFun V p x)) (e : lenIn 0 1 (Z.value V v p) = 1) (w) :
    lenIn 0 1 (Z.value V w p) = 1 := by
  have d (v) := Z.deep_value V (Z.fine h) fun j => Z.point_mem v j b
  obtain ⟨A, c⟩ := Z.exists_carries V (D := std n 1) (E := std n 1) (by simpa using h)
  have L (v) := Z.len_carries V (Z.fine h) c v 1
  have U (v) : len ((Z.jet V v _ (std n 1)).act (Z.lattice V v (std n 1))) (ball (1 - Z.height v (std n 1))) = Z.unit * volume (std n 1) := Z.len_lattice V v _
  simp only [lenIn_of_le zero_le_one, (d _).len, sub_zero] at e ⊢
  refine mul_left_cancel₀ (mul_pos Z.unit_pos (Divisor.ample_std (n := n)).volume_pos).ne' ?_
  rw [← L, mul_one, ← U w]
  congr 2
  refine c.act_eq (w := v) ?_ (d w)
  have l := act_mono (Z.jet V v _ (std n 1)) ((c.act_le (v := v) (t := 0) (by simpa using d v)).trans_eq (twist_zero _))
  have o := (Z.toJets V).onto v (D := std n 1) le_rfl
  replace l := l.trans_eq o
  have := eq_lat (le_twist_iff.1 l) (by
    have := within_ball (l.trans ((twist _).mono (lat_le_ball _) |>.trans_eq (twist_ball ..))) 1
    rw [len_twist_left _ _ _ this]; simp [neg_add_eq_sub, L, e, range_jet, rk_space])
  rw [← this, twist_twist, add_neg_cancel, twist_zero] at o
  replace o := congr((Z.basis V v _).act $o)
  simp only [← act_comp, ← Lin.Map.comp_assoc, basis_comp_jet] at o
  rw [c.proj, lattice, ← act_comp, Blow.one_comp V _ _ (Z.limited_lift ..)] at o
  exact o.symm

def units : Set (I → X → Bop K) := {p | p ∈ Z.regular 0 ∧ (∀ᶠ x in Z.proper, Deep 0 (limFun V p x)) ∧ ∀ v, lenIn 0 1 (Z.value V v p) = 1}

def large : Filter (I → X) := Z.proper ⊓ .countableGenerate ((fun p => {x | (limFun V p x).lattice = ball 0}) '' Z.units V)
  deriving CountableInterFilter

theorem pts_large (W) : Z.pts W ∈ Z.large V := mem_inf_of_left (Z.pts_mem W)
theorem unit_large (h : p ∈ Z.units V) : ∀ᶠ x in Z.large V, (limFun V p x).lattice = ball 0 := mem_inf_of_right (.basic ⟨p, h, rfl⟩)

theorem ae_le_large (v) : (Z.mean v).ae ≤ Z.large V := le_inf (fun _ h => Z.ae_mean v fun j => Z.point_mem v j h) fun s h => by
  have := Z.unbounded
  obtain ⟨S, l, c, h⟩ := mem_countableGenerate_iff.1 h
  have := c.to_subtype
  choose p u e using fun s : S => l s.2
  refine (Weight.ae_map ..).le <| (ae_forall_eq_zero (fun s => Z.isLoeb V v (Z.fine (u s).1) (φ := (1 - ·)) (by fun_prop) 0 1)
    (fun s j => by simpa [lenIn_of_ge le_rfl] using le_of_abs_le (abs_lenIn_sub_le 0 1 0 0 (limFun V (p s) (Z.point v j))))
    fun s => by simpa [Z.lenIn_value V v (Z.fine (u s).1), mean, sub_eq_zero] using ((u s).2.2 v).symm).mono fun j z => h fun s m => ?_
  exact (e ⟨s, m⟩).le (lattice_eq_ball (Z.point_mem v j (u _).2.1) (sub_eq_zero.1 (z _)).symm)

namespace Twigs
variable {Z} (T : Z.Twigs)

theorem deep_limFun (h : T.Frac v D a) : ∀ᶠ x in Z.proper, Deep (-Z.weight v x D) (limFun V a x) :=
  let ⟨W, h⟩ := T.deep h; eventually_of_mem (Z.pts_mem W) fun x m => deep_limitBoundedOperator V (h x m)

theorem exists_near_unit {A : Type} [Finite A] {D : A → Divisor n} {a : A → I → X → Bop K} {W}
    (h : W ≥ T.walls ∧ (std n 1).support ≤ W ∧ ∀ j, Z.Clear W (D j) (a j) ∧ (D j).support ≤ W)
    (l : ∀ j, Deep (-Z.height v (D j)) (Z.value V v (a j))) : ∀ ε > (0 : ℝ), ∃ (p : _) (s : A → _), T.Frac v (0 + ε • std n 1) p ∧
      1 - ε ≤ (Z.value V v p).len (1 - ε * Z.height v (std n 1)) ∧ ∀ j, T.Frac v (D j + ε • std n 1) (s j) ∧
        ∀ x ∈ Z.pts W, (fun i => a j i (x i) * p i (x i) - s j i (x i)) ∈ null K 𝒰 := by
  classical
  obtain ⟨w, e, c⟩ := h
  intro ε p
  have r := mul_pos Z.unit_pos ((Divisor.ample_std (n := n)).smul p).volume_pos
  replace e := (Finsupp.support_smul (b := ε)).trans e
  choose M m using fun j => show ∃ M, (Z.toJets V).Carries (Z.value V · (a j)) (ε • std n 1) (D j + ε • std n 1) M from
    let ⟨_, x, y⟩ := (c j).1.acts _ _ e (add_sub_cancel_right ..); ⟨_, Z.magnus_carries_limitOperator V y (c j).1.mem x⟩
  let B := (Z.basis V v (ε • std n 1)).comp (scalarMap (-Z.height v (ε • std n 1)))
  have b : B.act (ball 0) = Z.lattice V v _ := by rw [act_comp, act_scalarMap, twist_ball, add_zero]; rfl
  obtain ⟨s, z, k⟩ := T.strong V (J := Unit) (D := Sum.elim (fun _ => ε • std n 1) (D · + ε • std n 1)) 0 (θ := 1) (c := fun j _ => a j)
    (B := Sum.rec (fun _ => B) fun j => (M j).comp B) (hW := w) (hE := by simp) (mul_pos r p) (fun _ => one_pos) Set.countable_empty
    (Sum.rec (fun _ => e) fun j => Finsupp.support_add.trans (Finset.union_subset (c j).2 e))
    (Sum.rec (fun _ => b.le) fun j => (act_comp ..).trans_le (b ▸ ((m j).act_le (t := 0) (by simpa using l j)).trans_eq (twist_zero _)))
    (fun j _ => by simpa using (c j).1) fun j F => (congr(Lin.Map.comp $((m j).jet v F) B)).trans (by rw [Fintype.sum_unique]; rfl)
  refine ⟨s (.inl ()), (s <| .inr ·), by simpa using (k (.inl ())).1, ?_, fun j => ⟨(k (.inr j)).1, by simpa using z j⟩⟩
  have := ge_of_tendsto (((Z.tendsto_len_value V v (Z.fine (T.mem (k (.inl ())).1)) _).const_mul _).add_const _) (k (.inl ())).2.1
  change len ((Z.jet V v _ (ε • std n 1)).act (B.act _)) (ball (1 - Z.height v (ε • std n 1))) ≤ _ at this
  rw [b, len_lattice] at this
  simp at this
  nlinarith

theorem exists_quotient_on {A : Type} [Finite A] {D : A → Divisor n} {a : A → I → X → Bop K} {W}
    (h : W ≥ T.walls ∧ (std n 1).support ≤ W ∧ ∀ j, Z.Clear W (D j) (a j) ∧ (D j).support ≤ W)
    (l : ∀ j, Deep (-Z.height v (D j)) (Z.value V v (a j))) : ∃ p ∈ Z.units V, T.Frac v 0 p ∧
      ∀ j, ∃ s, T.Frac v (D j) s ∧ ∀ x ∈ Z.pts W, (fun i => a j i (x i) * p i (x i) - s i (x i)) ∈ null K 𝒰 := by
  have := T.isSlow.neBot
  have H := T.exists_near_unit V h l
  choose p s f b g z using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨C, c⟩ := Z.exists_regions W
  have e := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have : Nonempty X := (nonempty_of_neBot (𝒰 : Filter I)).map (Z.pt v · Classical.ofNonempty)
  have U (k : ℕ) : ∀ᶠ i in 𝒰, ∀ j, ∀ r ∈ Finset.range k, ∀ x ∈ C r i, Small k (1 / (k + 1)) (a j i x * p k i x - s k j i x) :=
    eventually_all.2 fun j => (eventually_all_finset _).2 fun r _ => Weight.eventually_forall (P := fun _ => X) fun x =>
      Ultrafilter.eventually_imp.2 fun m => z k j x ((c x).2 ⟨r, m⟩) _ _ Nat.one_div_pos_of_nat
  have L : Tendsto (fun k => min ((Z.value V v (p k)).len 1) 1) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [zero_mul, sub_zero] using (e.mul_const (1 + |Z.height v (std n 1)|)).const_sub 1)
      tendsto_const_nhds (fun k => le_min (by
        have := le_of_abs_le (abs_len_sub_le (1 - 1 / (k + 1 : ℝ) * Z.height v (std n 1)) 1 (Z.value V v (p k)))
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos Nat.one_div_pos_of_nat] at this
        linarith [b k]) (sub_le_self _ (by positivity))) fun _ => min_le_right ..
  obtain ⟨m, t, F, G, U, L⟩ := (T.isSlow.tendsto.and ((T.diag_std e f).and ((eventually_all.2 fun j => T.diag_std e (g · j)).and ((T.isSlow.diag U).and
    (T.isSlow.tendsto_diag (fun k => (Z.tendsto_len_value V v (Z.fine (T.mem (f k))) 1).min tendsto_const_nhds) L))))).exists
  have B : ∀ᶠ x in Z.proper, Deep 0 (limFun V (fun i => p (m i) i) x) := by simpa [RegularFormGerms.weight] using T.deep_limFun V F
  have P := Z.fine (T.mem F)
  refine ⟨_, ⟨T.mem F, B, Z.lenIn_unit V (v := v) (T.mem F) B (le_antisymm ?_ ?_)⟩, F, fun j => ⟨_, G j, fun x w θ δ d => ?_⟩⟩
  · simpa [lenIn_of_ge le_rfl] using le_of_abs_le (abs_lenIn_sub_le 0 1 0 0 (Z.value V v fun i => p (m i) i))
  · rw [lenIn_of_le zero_le_one, (Z.deep_value V P fun j => Z.point_mem v j B).len, sub_zero]
    exact min_eq_right_iff.1 (tendsto_nhds_unique ((Z.tendsto_len_value V v P 1).min tendsto_const_nhds) L)
  obtain ⟨r, w⟩ := (c x).1 w
  filter_upwards [U, w, t.eventually_gt_atTop r, (tendsto_natCast_atTop_atTop.comp t).eventually_ge_atTop θ, (e.comp t).eventually_le_const d]
    with i U w x y z using (U j r (by simpa) _ w).mono y z

theorem exists_quotient {A : Type} [Finite A] {D : A → Divisor n} {a : A → I → X → Bop K}
    (h : ∃ W ≥ T.walls, (std n 1).support ≤ W ∧ ∀ j, Z.Clear W (D j) (a j) ∧ (D j).support ≤ W)
    (l : ∀ j, Deep (-Z.height v (D j)) (Z.value V v (a j))) :
    ∃ p ∈ Z.units V, ∀ j, ∃ s, T.Frac v (D j) s ∧ limFun V (a j) * limFun V p =ᶠ[Z.proper] limFun V s := by
  obtain ⟨W, h⟩ := h
  obtain ⟨p, u, -, H⟩ := T.exists_quotient_on V h l
  refine ⟨p, u, fun j => (H j).imp fun s ⟨G, z⟩ => ⟨G, ?_⟩⟩
  obtain ⟨⟨W₁, x₁⟩, ⟨W₂, x₂⟩, W₃, x₃⟩ := And.intro (h.2.2 j).1.mem.limited (And.intro (Z.fine u.1).limited (Z.fine (T.mem G)).limited)
  filter_upwards [Z.pts_mem W, Z.pts_mem W₁, Z.pts_mem W₂, Z.pts_mem W₃] with x w w₁ w₂ w₃
  simp only [Pi.mul_apply, limFun]
  rw [← sub_eq_zero, ← limitBoundedOperator_mul V (x₁ x w₁) (x₂ x w₂), ← limitBoundedOperator_sub V ((x₁ x w₁).mul (x₂ x w₂)) (x₃ x w₃)]
  exact limitBoundedOperator_of_null V (z x w)

theorem exists_unit {A : Type} [Finite A] {D : A → Divisor n} {a : A → I → X → Bop K} (h : ∀ j, a j ∈ Z.regular (D j))
    (l : ∀ j, Deep (-Z.height v (D j)) (Z.value V v (a j))) :
    ∃ p ∈ Z.units V, ∀ j, ∃ s, T.Frac v (D j) s ∧ limFun V (a j) * limFun V p =ᶠ[Z.proper] limFun V s :=
  T.exists_quotient V ((eventually_ge_atTop T.walls).and ((eventually_ge_atTop (std n 1).support).and
    (eventually_all.2 fun j => (Z.eventually_clear (h j)).and (eventually_ge_atTop (D j).support)))).exists l

end Twigs
end Stages
end SteinbergForms.Filling
