import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Main

noncomputable section
namespace SteinbergForms.Filling.Irreducible
open Filter Finset Topology SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open MvPolynomial (aeval)
open scoped NNReal

theorem exists_common (b : ℕ) {ρ : ℝ} (p : 0 < ρ) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type) [Fintype Ω] (R : Ω → Finset (Fin n)), ρ * (Fintype.card Ω * n) ≤ ∑ x, (#(R x) : ℝ) →
    ∃ A, #A = b ∧ ρ / 2 * (ρ / 4) ^ b * Fintype.card Ω ≤ #{x | A ⊆ R x} := by
  filter_upwards [eventually_gt_atTop b, (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop (4 * b : ℝ)] with n l big Ω _ R h
  have n0 : (0 : ℝ) < n := mod_cast l.pos
  refine (exists_le_of_sum_le (s := powersetCard b (univ : Finset (Fin n))) (powersetCard_nonempty.2 (by simpa using l.le)) ?_).imp fun A => .imp_left fun m => (mem_powersetCard.1 m).2
  have e (x) : (#(R x) / n - ρ / 2) * ((ρ / 4) ^ b * n.choose b) ≤ ∑ A ∈ powersetCard b univ, if A ⊆ R x then (1 : ℝ) else 0 := by
    rw [sum_boole, show {A ∈ powersetCard b (univ : Finset (Fin n)) | A ⊆ R x} = powersetCard b (R x) by grind, card_powersetCard]
    obtain k | k := le_total (#(R x) / n : ℝ) (ρ / 2); · exact (mul_nonpos_of_nonpos_of_nonneg (by simpa) (by positivity)).trans (by simp)
    rw [le_div_iff₀ n0] at k
    refine (mul_le_of_le_one_left (by positivity) ((sub_le_self _ (half_pos p).le).trans ((div_le_one n0).2 (by simpa using card_le_univ (R x))))).trans ?_
    grw [Nat.choose_le_pow_div (α := ℝ) b n, ← Nat.pow_le_choose (α := ℝ), ← mul_div_assoc, ← mul_pow]; gcongr
    have := le_tsub_add (a := b) (b := #(R x) + 1); rify at this; linarith
  simp only [← sum_boole]; grw [sum_comm, ← sum_le_sum fun x _ => e x, sum_const, ← sum_mul, sum_sub_distrib, ← sum_div, ← h]
  simp; apply le_of_eq; field_simp; ring

theorem exists_box (ι : Type) [Fintype ι] [DecidableEq ι] (b : ℕ) {ρ : ℝ} (p : 0 < ρ) : ∀ᶠ n : ℕ in atTop, ∀ S : Finset (ι → Fin n),
    ρ * Fintype.card (ι → Fin n) ≤ #S → ∃ A : ι → Finset (Fin n), (∀ i, #(A i) = b) ∧ ∀ y : ι → _, (∀ i, y i ∈ A i) → y ∈ S := by
  suffices ∀ s : Finset ι, ∀ᶠ n : ℕ in atTop, ∀ S : Finset (ι → Fin n), ρ * Fintype.card (ι → Fin n) ≤ #S →
      ∃ (A : ι → Finset (Fin n)) (x : ι → _), (∀ i ∈ s, #(A i) = b) ∧ ∀ y : ι → _, (∀ i ∈ s, y i ∈ A i) → s.piecewise y x ∈ S from
    (this univ).mono fun n h S l => let ⟨A, _, h⟩ := h S l; ⟨A, by simpa using h⟩
  intro s; induction s using Finset.induction generalizing ρ with
  | empty =>
    filter_upwards [eventually_gt_atTop 0] with n o S l
    obtain ⟨x, m⟩ := card_pos.1 (Nat.cast_pos.1 (l.trans_lt' (by simp; positivity)))
    exact ⟨⊥, x, by simp [m]⟩
  | insert i s o I =>
    filter_upwards [exists_common b p, @I (ρ / 2 * (ρ / 4) ^ b) (by positivity)] with n h I S l
    obtain ⟨B, c, l⟩ := h _ (fun x : ι → Fin n => {a | Function.update x i a ∈ S}) <| by
      simp only [← sum_boole]; rw [← Fintype.sum_prod_type']
      refine le_of_le_of_eq ?_ ((Function.Involutive.bijective (f := fun x : (ι → Fin n) × _ => (Function.update x.1 i x.2, x.1 i)) (by simp [Function.Involutive])).sum_comp
        fun x => if x.1 ∈ S then (1 : ℝ) else 0).symm
      grw [← mul_assoc, l, Fintype.sum_prod_type_right]; simp [mul_comm]
    obtain ⟨A, x, d, h⟩ := I _ l
    refine ⟨Function.update A i B, x, by grind, fun y m => ?_⟩
    simpa [piecewise_insert] using (mem_filter.1 (h y (by grind))).2 (show y i ∈ B by simpa using m i)

variable [SteinbergRankThree.Datum] {m : ℕ} {v : Leaf.Vertex m} {V : Finset Rim} {c : Rim} {z : Pt (m + 1)} {F : MvPolynomial (Colour m) ℤ} {μ : ℝ}
open Grids (growth)

theorem exists_colour (X : Grid v V) (h : c ∈ V) (p : patterns m) (i : z ∈ (v.over c).piece F μ) {k} (l : 1 < growth v (c.side k) z) :
    ∃ j, p.1 j = k ∧ ∀ a, 1 ≤ X.dist (c.side k) (j, a) z := by
  have : Nonempty (Fin X.count) := ⟨0, X.count_pos⟩
  contrapose! l; choose! a l using l
  obtain _ | k := k
  · exact div_le_one_of_le₀ (max_le (by simpa using nn_add_le ((X.dist_lt_one h).1 (l _ (Grids.eq_last.2 rfl))).le (X.spot_le c h (Grids.last p, a (Grids.last p)))) le_rfl) zero_le
  have := (Grid.Node.of_dist (X := X) (⟨c, h⟩, p, a) i.1 (r := (Grids.colours p k).sup fun j => X.dist (.inl k) (j, a j) z)
    ((Finset.sup_lt_iff one_pos).2 fun j m => l j (mem_filter.1 m).2) (k := k) fun j m => le_sup_of_le m (by rw [Grid.Node.dist_colour _ m])).1
  exact div_le_one_of_le₀ (this.symm.trans (Grids.nnnorm_row i.1 ..)).le zero_le

theorem exists_inside (v : Leaf.Vertex m) (d : ∀ j, .X j ∣ F) (p : 0 < μ) : ∃ ν > 0, ∀ z ∈ v.piece F μ, (∀ j, ‖v.coord j z‖₊ ≤ Leaf.pw (-ν)) →
    Leaf.pw (μ / 4) ≤ ‖aeval (v.coord · z) F‖₊ → z ∈ v.piece F (μ / 2) := by
  choose H e using d
  obtain ⟨ν, h, o, l⟩ := ((eventually_all.2 fun j => eval_margin (algebraMap ℤ ℂ_[ℓ]) (H j) (C := 1) (D := Leaf.pw (-(μ / 4)))
    (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one ..) (negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simpa))).and (Ioo_mem_nhdsGT (half_pos p))).exists
  refine ⟨ν, o, fun z m a b => ⟨m.1, fun j => ⟨le_of_mul_le_mul_right ?_ (negPower_pos (-(μ / 4))), (a j).trans (negPower_anti (by linarith))⟩, (negPower_anti (by linarith)).trans b⟩⟩
  grw [← Leaf.pw_add, show μ / 2 + -(μ / 4) = μ / 4 by ring, b, e j, map_mul, nnnorm_mul, MvPolynomial.aeval_X]; exact mul_le_mul_right (h j _ a).1 _

variable (v c) in
theorem eventually_dense' {K : Set (Pt (m + 1))} {𝒱} (b : Leaf.Bounded K) (f : 𝒱 ∈ fine K) {s : ℚ} {ρ ε : ℝ} (s0 : 0 < (s : ℝ)) (p : 0 < ρ) (e : 0 < ε) :
    ∃ T ∈ (v.over c).generic, ∃ n, ∀ (X : Grid v V) (h : c ∈ V), n ≤ X.count → ∀ (p : patterns m) (S : Finset (Colour m → Fin X.count)),
      ρ * Fintype.card (Colour m → Fin X.count) ≤ #S → ∀ x ∈ K ∩ T, ∃ U ∈ 𝒱, Affinoid U ∧ x ∈ U ∧ ∀ ψ a b, Psh U ψ → a ≤ b → (∀ z ∈ U, ψ z ≤ b) →
        (∀ u ∈ S, ∀ z ∈ U ∩ Grid.Node.tube (X := X) (⟨c, h⟩, p, u) s s, ψ z ≤ a) → ψ x ≤ a + ε * (b - a) := by
  obtain ⟨N, n, f⟩ := fine_iff.1 f
  obtain ⟨F₀, prim, H⟩ := (v.over c).exists_corners b n
  obtain ⟨F, prim, d₀, d⟩ : ∃ F : MvPolynomial (Colour m) ℤ, Prim F ∧ F₀ ∣ F ∧ ∀ j, .X j ∣ F :=
    ⟨F₀ * ∏ j, .X j, Prim.mul prim (by rw [Prim, map_prod, prod_ne_zero_iff]; simp), dvd_mul_right .., fun j => (dvd_prod_of_mem _ (mem_univ j)).mul_left _⟩
  obtain ⟨μ, H, (μ0 : 0 < (μ : ℝ)), up⟩ := ((H F d₀).and <| Tendsto.eventually (l₁ := 𝓝[>] (0 : ℚ)) ((Rat.continuous_coe_real.tendsto' 0 0 (by simp)).inf (by simp)) <|
    .and self_mem_nhdsWithin <| eval_margin (algebraMap ℤ ℂ_[ℓ]) F (C := 1) (D := Leaf.pw (-1))
      (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one ..) (negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simp))).exists
  obtain ⟨ν, ν0, inside⟩ := exists_inside (v.over c) d μ0
  obtain ⟨B, big⟩ := exists_nat_ge ((1 + 4 / μ) / (ε / s * ν))
  rw [div_le_iff₀' (by positivity)] at big
  obtain ⟨n, box⟩ := eventually_atTop.1 (exists_box (Colour m) B p)
  refine ⟨(v.over c).piece F 0, mem_iInf_of_mem F (mem_iInf_of_mem prim (mem_principal_self _)), n, fun X h l p S dense x ⟨xK, x0⟩ => ?_⟩
  obtain ⟨A, card, box⟩ := box _ l S dense
  choose M mon eq using X.exists_monomial c F
  let g (i) := ∏ a ∈ A i, M (c.side (p.1 i)) (i, a)
  have G {z} (m : z ∈ (v.over c).piece F μ) (i) : g i z = (∏ a ∈ A i, X.dist (c.side (p.1 i)) (i, a) z) * growth v (c.side (p.1 i)) z ^ B := by
    simp [g, eq _ _ z m.1, prod_mul_distrib, card]
  have tube {z} (m : z ∈ (v.over c).piece F μ) (l : ∀ i, g i z ≤ Leaf.pw s) : ∃ u ∈ S, z ∈ Grid.Node.tube (X := X) (⟨c, h⟩, p, u) s s := by
    replace l (i) := le_of_mul_le_of_one_le_left (G m i ▸ l i) (one_le_pow₀ (Grids.one_le_growth m _))
    choose u a k using fun i => exists_lt_of_prod_lt (((l i).trans_lt (powNeg_lt_one_iff.2 s0)).trans_eq prod_const_one.symm)
    refine ⟨u, box u a, m.1, fun i => le_trans ?_ ((l i).trans (by cases p.1 i <;> rfl))⟩
    rw [← mul_prod_erase _ _ (a i)]
    exact le_mul_of_one_le_right' (one_le_prod fun j x => le_of_not_gt fun l => ne_of_mem_erase x
      (Grid.Node.eq_of_lt (X := X) (u := (⟨c, h⟩, p, u)) ⟨m.1, k⟩ (Rim.side_mem h _) l).2)
  have xμ : x ∈ (v.over c).piece F μ := ⟨x0.1, fun j => Set.Icc_subset_Icc (negPower_anti μ0.le) (negPower_anti (by linarith)) (x0.2.1 j), (negPower_anti μ0.le).trans x0.2.2⟩
  obtain ⟨k, max⟩ := Finite.exists_max (g · x)
  obtain small | large := le_total (g k x) (Leaf.pw s)
  · obtain ⟨t, cov, H⟩ := H Empty 0 0 _ rfl (by simp)
    obtain ⟨⟨U, m, i⟩, u, j, l⟩ := And.intro (cov ⟨xK, xμ, by simp⟩) (tube xμ (max · |>.trans small))
    obtain ⟨aff, -, ⟨y, n, o⟩, -⟩ := H U m
    exact ⟨U, f y n U o, aff, i, fun ψ a b _ _ _ h => (h u j x ⟨i, l⟩).trans (by simpa [e])⟩
  obtain ⟨t, cov, H⟩ := H _ (Function.update g k fun _ => Leaf.pw s) (fun _ => g k) _ rfl fun i =>
    ⟨by rw [Function.update_apply]; split; exacts [Submonoid.subset_closure (.inl ⟨s, rfl⟩), prod_mem fun _ _ => mon _ _], prod_mem fun _ _ => mon _ _, _, negPower_pos s,
      fun _ m => by simpa using m.2 k⟩
  obtain ⟨U, u, i⟩ := cov ⟨xK, xμ, fun i => by rw [Function.update_apply]; split; exacts [large, max i]⟩
  obtain ⟨aff, sub, ⟨y, n, o⟩, flat, peak⟩ := H U u
  have low (z) (m : z ∈ U) : Leaf.pw s ≤ g k z := by simpa using (sub m).2 k
  refine ⟨U, f y n U o, aff, i, fun ψ a b psh ab hb ha => le_of_forall_pos_le_add fun δ o => ?_⟩
  obtain ⟨z, ⟨j, corner⟩, le⟩ := peak _ (psh.add (((flat _ (Submonoid.subset_closure (.inr (.inr (.inr rfl)))) ⟨_, negPower_pos _, fun _ m => (sub m).1.2.2⟩).const_mul (4 / μ * (b - a))).sub
    ((flat (g k) (prod_mem fun _ _ => mon _ _) ⟨_, negPower_pos _, low⟩).const_mul (ε / s * (b - a))))) x i δ o
  have one {z} (m : z ∈ (v.over c).piece F 0) : lg ‖aeval ((v.over c).coord · z) F‖₊ = 0 := le_antisymm
    (log_nonpos_of_le_one (eval_le (ψ := algebraMap ℤ ℂ_[ℓ]) (C := 1) (q := 0) (t := ((v.over c).coord · z)) (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one ..)
      (by simpa using (m.2.1 · |>.2)) (by simpa using (m.2.1 · |>.2)) (by simp)).1) (by simpa using neg_le_log₂ m.2.2)
  have gx : lg (g k x) ≤ 0 := log_nonpos_of_le_one (by simpa [G xμ, Grids.growth_eq x0] using prod_le_one fun _ _ => X.dist_le_one x0.1 _ (Rim.side_mem h _) _)
  have all (i) : g i z ≤ g k z := by obtain rfl | n := eq_or_ne i k; exacts [le_rfl, by simpa [n] using (sub j).2 i]
  have ba := sub_nonneg.2 ab; have c₁ : 0 ≤ ε / s * (b - a) := (by positivity); have c₂ : 0 ≤ 4 / μ * (b - a) := by positivity
  have es : ε / s * s = ε := by field_simp
  suffices ψ z + 4 / μ * (b - a) * lg ‖aeval ((v.over c).coord · z) F‖₊ ≤ a + ε / s * (b - a) * (lg (g k z) + s) by
    simp only [one x0] at le; linear_combination le + this + mul_le_mul_of_nonneg_left gx c₁ + (b - a) * es
  obtain edge | full := corner; swap
  · have : g k z = Leaf.pw s := by
      simpa [eq_comm] using (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (le_trans (by simp) full)).ge (Set.mem_univ k)
    obtain ⟨u, m, t⟩ := tube (sub j).1 (this ▸ all)
    have int (j) : ‖(v.over c).coord j z‖₊ ≤ 1 := by
      simpa only [sub_add_cancel] using nn_add_le (Grid.Node.near_value _ (Grid.Node.tube_subset _ s0 s0 t) j).le (Grid.Node.value_le (X := X) (⟨c, h⟩, p, u) j)
    rw [this, log_negPower, neg_add_cancel, mul_zero]
    exact add_le_add (ha u m z ⟨j, t⟩) (mul_nonpos_of_nonneg_of_nonpos c₂ (log_nonpos_of_le_one (eval_le (ψ := algebraMap ℤ ℂ_[ℓ]) (C := 1) (q := 0)
      (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one ..) int int (by simp)).1))
  obtain l | l := le_total ‖aeval ((v.over c).coord · z) F‖₊ (Leaf.pw (μ / 4))
  · grw [hb z j, (log_le_iff_le_powNeg ((negPower_pos _).trans_le (sub j).1.2.2).ne').2 (l.trans_eq (congrArg _ (neg_neg _).symm)), ← neg_le_log₂ (low z j)]; apply le_of_eq; field_simp; ring
  obtain ⟨r, l⟩ := not_forall.1 fun h => edge _ (half_lt_self μ0) (inside z (sub j).1 h l)
  replace l := (not_le.1 l).le.trans (((Grids.growth_le (sub j).1).1 le_rfl).2 r rfl)
  obtain ⟨i, E, far⟩ := exists_colour X h p (sub j).1 (l.trans_lt' (negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simpa)))
  have : Leaf.pw (-ν * B) ≤ g k z := by grw [← all i, G (sub j).1, E, ← one_le_prod fun a _ => far a, ← l, negPower_pow, one_mul]
  grw [hb z j, (log_le_iff_le_powNeg ((negPower_pos _).trans_le (sub j).1.2.2).ne').2 (up _ ((sub j).1.2.1 · |>.2)).1, ← neg_le_log₂ this]
  linear_combination (b - a) * big + mul_nonneg c₁ s0.le

variable (v c) in
theorem eventually_dense {K : Set (Pt (m + 1))} {𝒱} (b : Leaf.Bounded K) (f : 𝒱 ∈ fine K) {s : ℚ} {ρ ε : ℝ} (s0 : 0 < (s : ℝ)) (p : 0 < ρ) (e : 0 < ε) :
    ∃ T ∈ (v.over c).generic, ∃ n, ∀ (X : Grid v V) (h : c ∈ V), n ≤ X.count → X.classes c ⊆ T → ∀ (p : patterns m) (S : Finset (Colour m → Fin X.count)),
      ρ * Fintype.card (Colour m → Fin X.count) ≤ #S → ∀ x ∈ K ∩ T, ∃ U ∈ 𝒱, Affinoid U ∧ x ∈ U ∧ ∀ ψ a b, Psh U ψ → a ≤ b → (∀ z ∈ U, ψ z ≤ b) →
        (∀ u ∈ S, ∀ z ∈ U ∩ Grid.Node.tube (X := X) (⟨c, h⟩, p, u) s s, ψ z ≤ a) → ψ x ≤ a + ε * (b - a) :=
  let ⟨T, g, n, H⟩ := eventually_dense' (V := V) v c b f s0 p e; ⟨T, g, n, fun X h l _ => H X h l⟩

end SteinbergForms.Filling.Irreducible
