import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.RayBasis

namespace SteinbergRankThree.Picard.Slices.Nets.Cover
open GaussianFoundations Finset Filter

variable {κ S : Type} [Fintype κ] [DecidableEq κ] [CommRing S] {N : Nets κ S} (X : N.Cover) {D m : κ → ℕ} (E : Graded N.sec D)

theorem ray_multiples {J x} (w : X.ρ + m ∘ X.π ≤ D ∘ X.π) (h : x ∈ ((X.free E).multiples J X.w_mem).obj (X.ρ + m ∘ X.π))
    (G : AddSubgroup (Unit → X.Mon D → E.L.M)) (b : ∀ a α β, a + X.weight α = m → ∀ v ∈ E.bot a, X.gen D α β v ∈ G)
    (s : ∀ c ∈ J, ∀ a α β, a + X.weight (α + Pi.single c 1) = m → ∀ v ∈ E.top a,
      X.gen D α β (E.act a (a + Pi.single (X.line c) 1) (X.y c) v) - X.gen D (α + Pi.single c 1) β v ∈ G) : x ∈ G := by
  refine Graded.multiples_induction h G (fun x h => gen_induction h (· ∈ G) (zero_mem _) (fun _ _ => add_mem) b) fun c j k e x h => ?_
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (show Pi.single (X.line c) 1 ≤ m from update_le_iff.2 ⟨by
    obtain ⟨i, p, z⟩ := X.exists_zero (X.line c)
    have : k i + 1 = m (X.line c) := by simpa [d, p, z] using congrFun e i
    exact le_add_self.trans this.le, by simp⟩)
  rw [ray_step] at e w ⊢
  obtain rfl := add_right_cancel e
  refine gen_induction h (X.times E _ _ _ · ∈ G) (by simp) (by simp +contextual [add_mem]) fun a α β e v h => ?_
  rw [times_w_gen e w h]; exact s c j a α β (by rw [weight_step, ← add_assoc, e]) v h

theorem gen_sub_mem {J c a α v} (β) (j : c ∈ J) (e : a + X.weight (α + Pi.single c 1) = m) (w : X.ρ + m ∘ X.π ≤ D ∘ X.π) (h : v ∈ E.top a) :
    X.gen D α β (E.act a (a + Pi.single (X.line c) 1) (X.y c) v) - X.gen D (α + Pi.single c 1) β v ∈
      ((X.free E).multiples J X.w_mem).obj (X.ρ + m ∘ X.π) := by
  rw [← e, weight_step, ← add_assoc, ray_step] at w ⊢
  rw [← times_w_gen rfl w h]
  exact Graded.act_mem_multiples (E := X.free E) j rfl w (gen_mem rfl (le_self_add.trans w) h)

theorem ray_regular {J c x} (j : c ∉ J) (w : X.ρ + m ∘ X.π + X.d c ≤ D ∘ X.π) (t : x ∈ (X.free E).top (X.ρ + m ∘ X.π))
    (h : (X.free E).act (X.ρ + m ∘ X.π) (X.ρ + m ∘ X.π + X.d c) (X.w c) x ∈ ((X.free E).multiples J X.w_mem).obj (X.ρ + m ∘ X.π + X.d c)) :
    x ∈ ((X.free E).multiples J X.w_mem).obj (X.ρ + m ∘ X.π) := by
  set I := (X.free E).multiples J X.w_mem
  have w₀ := le_self_add.trans w
  have w₁ := ray_step.trans_le w
  have split (α : X.σ → ℕ) : α c = 0 ∨ ∃ γ, α = γ + Pi.single c 1 := (α c).eq_zero_or_pos.imp_right fun p =>
    le_iff_exists_add'.1 (show Pi.single c 1 ≤ α from update_le_iff.2 ⟨p, by simp⟩)
  obtain ⟨δ, k⟩ := X.exists_on_gen (L := E.L) D fun α β => if α c = 0 then 0 else X.gen D (α - Pi.single c 1) β
  have k₀ {a α} (e : a + X.weight α = m + Pi.single (X.line c) 1) (z : α c = 0) (β v) : δ (X.gen D α β v) = 0 := by simp [k e w₁, z]
  have k₁ {a α} (e : a + X.weight α = m) (β v) : δ (X.gen D (α + Pi.single c 1) β v) = X.gen D α β v := by
    rw [k (a := a) (by rw [weight_step, ← add_assoc, e]) w₁]; simp
  have drop {a α} (e : a + X.weight (α + Pi.single c 1) = m + Pi.single (X.line c) 1) : a + X.weight α = m := by
    simpa [weight_step, ← add_assoc] using e
  have move {a α i m} (e : a + X.weight (α + Pi.single i 1) = m) : a + Pi.single (X.line i) 1 + X.weight α = m := by
    rw [← e, weight_step]; abel
  have keeps {y} (h : y ∈ I.obj (X.ρ + m ∘ X.π + X.d c)) : δ y ∈ I.obj (X.ρ + m ∘ X.π) := by
    rw [← ray_step] at h
    refine X.ray_multiples E w₁ h ((I.obj _).group.comap δ) (fun a α β e v h => ?_) fun i n a α β e v h => ?_
    all_goals rw [AddSubgroup.mem_comap]; obtain z | ⟨α, rfl⟩ := split α
    · rw [k₀ e z]; exact zero_mem _
    · rw [k₁ (drop e)]; exact I.bot_le _ (gen_mem (drop e) w₀ h)
    · rw [map_sub, k₀ (move e) z, k₀ e (by simp [z, (ne_of_mem_of_not_mem n j).symm]), sub_self]; exact zero_mem _
    · rw [add_right_comm α] at e ⊢
      rw [map_sub, k₁ (drop e), k₁ (move (drop e))]; exact X.gen_sub_mem E β n (drop e) w₀ h
  let θ : AddMonoid.End _ := δ.comp (.mk' _ (map_add (X.times E (X.ρ + m ∘ X.π) (X.ρ + m ∘ X.π + X.d c) (.C (X.y c)))))
  have θ_gen {a α v} (e : a + X.weight α = m) (h : v ∈ E.top a) (β) : θ (X.gen D α β v) = _ := congrArg δ (times_y_gen e w h)
  have u : θ x - x = δ (X.times E (X.ρ + m ∘ X.π) (X.ρ + m ∘ X.π + X.d c) (X.w c) x) := by
    refine gen_induction t (fun x => θ x - x = δ (X.times E _ _ _ x)) (by simp) (fun x y p q => ?_) fun a α β e v h => ?_
    · simp only [map_add, add_sub_add_comm, p, q]
    · rw [θ_gen e h, times_w_gen e w h, map_sub, k₁ e]
  obtain ⟨n, z⟩ : ∃ n : ℕ, θ^[n] x = 0 := by
    refine (gen_induction t (fun x => ∀ᶠ n in atTop, θ^[n] x = 0) (by simp) (fun x y p q => ?_) fun a α β e v h => ?_).exists
    · filter_upwards [p, q] with n p q; simp [p, q]
    filter_upwards [eventually_gt_atTop (α c)] with n l
    induction n generalizing a α v with
    | zero => cases l
    | succ n i =>
      rw [Function.iterate_succ_apply, θ_gen e h]
      obtain z | ⟨α, rfl⟩ := split α
      · rw [k₀ (a := a + Pi.single (X.line c) 1) (by rw [add_right_comm, e]) z]; simp
      · rw [k₁ (move e)]
        exact i _ _ (move e) _ (E.act_top rfl (le_of_comp (le_self_add.trans ((ray_degree (move e)).trans_le w₀))) (X.y_mem c) h) (by simpa using l)
  suffices ∀ n, θ^[n] x - x ∈ I.obj (X.ρ + m ∘ X.π) by simpa [z] using this n
  intro n
  induction n with
  | zero => simp
  | succ n i =>
    rw [Function.iterate_succ_apply', ← sub_add_sub_cancel _ (θ x), ← map_sub, u]
    exact add_mem (keeps (I.act_mem rfl w (X.C_mem (X.y_mem c)) i)) (keeps h)

theorem exists_rank_ray (D) : ∃ u > 0, ∀ (E : Graded N.sec D) (m : κ → ℕ), X.ρ + m ∘ X.π ≤ D ∘ X.π →
    ((X.free E).modulo ((X.free E).multiples univ X.w_mem)).rank (X.ρ + m ∘ X.π) = u * E.rank m := by
  by_cases r : X.ρ ≤ D ∘ X.π
  swap; · exact ⟨1, one_pos, fun _ _ w => (r (le_self_add.trans w)).elim⟩
  refine ⟨#{μ : X.Mon D | pencilDegree μ.1 = X.ρ} / Nat.card (X.Mon D), div_pos (Nat.cast_pos.2 (card_pos.2 ?_)) (mod_cast Nat.card_pos), fun E m w => ?_⟩
  · have e : pencilDegree (Finsupp.equivFunOnFinite.symm fun v : X.ι × Fin 2 => ![X.ρ v.1, 0] v.2) = X.ρ := rfl
    exact ⟨⟨_, e.trans_le r⟩, mem_filter.2 ⟨mem_univ _, e⟩⟩
  let I := (X.free E).multiples univ X.w_mem
  let T (Y : E.L.Sub Unit) := Power.sum fun μ : X.Mon D => if pencilDegree μ.1 = X.ρ then Y else ⊥
  have rank (Y) : rk (T Y) = #{μ : X.Mon D | pencilDegree μ.1 = X.ρ} / Nat.card (X.Mon D) * rk Y := by
    simp only [T, Power.rk_sum, apply_ite rk, rk_bot, ← sum_filter, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
  have le (Z : (κ → ℕ) → E.L.Sub Unit) : T (Z m) ≤ X.spread D Z (X.ρ + m ∘ X.π) := fun x h => Power.mem_sum.2 fun μ =>
    (show _ ≤ X.slot Z _ μ.1 by split_ifs with e; exacts [(slot_eq (by rw [e, add_comm])).ge, bot_le]) (Power.mem_sum.1 h μ)
  have window {a α} (e : a + X.weight α = m) : a ≤ D := le_of_comp (le_self_add.trans ((ray_degree e).trans_le w))
  have md : m ≤ D := window (α := 0) (by simp)
  have move {a α i} (e : a + X.weight (α + Pi.single i 1) = m) : a + Pi.single (X.line i) 1 + X.weight α = m := by rw [← e, weight_step]; abel
  have sup : T (E.top m) ⊔ I.obj (X.ρ + m ∘ X.π) = X.spread D E.top (X.ρ + m ∘ X.π) := by
    refine (sup_le (le _) (I.le_top _)).antisymm fun x h => gen_induction h (· ∈ _) (zero_mem _) (fun _ _ => add_mem) fun a α β e v h => ?_
    induction α using step_induction generalizing a v with
    | zero =>
      obtain rfl : a = m := by simpa using e
      refine le_sup_left (a := T _) (Power.mem_sum.2 fun μ => ?_)
      rw [gen, basic_zero, tensor_monomial, ← coef_val, coef_term (β.2.trans_le r)]
      by_cases e : μ.1 = β.1 <;> simp [e, β.2, ‹v ∈ E.top a›]
    | step α c i =>
      simpa using sub_mem (i _ (move e) _ (E.act_top rfl (window (move e)) (X.y_mem c) h))
        (le_sup_right (a := T (E.top m)) (X.gen_sub_mem E β (mem_univ c) e w h))
  have y (α : X.σ → ℕ) : ∏ c, X.y c ^ α c ∈ N.sec (X.weight α) := by
    induction α using step_induction with
    | zero => simpa using N.one_mem
    | step α c i => rw [prod_step, weight_step]; exact N.mul_mem i (X.y_mem c)
  have inf : T (E.top m) ⊓ I.obj (X.ρ + m ∘ X.π) = T (E.bot m) := by
    have mem {Y x} : x ∈ T Y ↔ ∀ μ : X.Mon D, X.coef μ.1 x ∈ Y ∧ (pencilDegree μ.1 ≠ X.ρ → X.coef μ.1 x = 0) :=
      Power.mem_sum.trans (forall_congr' fun μ => by rw [← coef_val]; split_ifs with p <;> simp +contextual [p])
    refine le_antisymm (fun x ⟨t, h⟩ => mem.2 fun μ => ⟨?_, (mem.1 t μ).2⟩)
      (le_inf (fun x t => mem.2 fun μ => (mem.1 t μ).imp_left (E.bot_le _ ·)) ((le _).trans (I.bot_le _)))
    obtain ⟨Φ, k⟩ := X.exists_on_gen (L := E.L) D fun α β =>
      if β.1 = μ.1 then .mk' _ (map_add (E.act (m - X.weight α) m (∏ c, X.y c ^ α c))) else 0
    replace k {a α} (e : a + X.weight α = m) (β v) : Φ (X.gen D α β v) = if β.1 = μ.1 then E.act a m (∏ c, X.y c ^ α c) v else 0 := by
      rw [k e w, ← eq_tsub_of_add_eq e]; split_ifs <;> rfl
    have u (ν : X.Mon D) : Φ (X.term D ν.1 (X.coef ν.1 x)) = if ν.1 = μ.1 then X.coef ν.1 x else 0 := by
      by_cases p : pencilDegree ν.1 = X.ρ
      · simpa [gen, tensor_monomial, E.act_one md (mem.1 t ν).1] using k (a := m) (α := 0) (by simp) ⟨_, p⟩ (X.coef ν.1 x)
      · simp [(mem.1 t ν).2 p]
    have e := congrArg Φ (sum_term x)
    rw [map_sum, Fintype.sum_eq_single μ fun ν n => (u ν).trans (ite_eq_right fun e => n (Subtype.ext e)), u, ite_eq_left rfl] at e
    rw [e]
    refine X.ray_multiples E w h ((E.bot m).group.comap Φ) (fun a α β e v h => ?_) fun c _ a α β e v h => ?_
    · rw [AddSubgroup.mem_comap, k e]; split_ifs; exacts [E.act_bot e md (y α) h, zero_mem _]
    · rw [AddSubgroup.mem_comap, map_sub, k e, k (move e), prod_step, E.act_mul rfl (move e) md (y α) (X.y_mem c) h, sub_self]; exact zero_mem _
  have := rk_sup_add_inf (T (E.top m)) (I.obj (X.ρ + m ∘ X.π))
  rw [sup, inf, rank, rank] at this
  show rk (X.spread D E.top _) - rk (I.obj _) = _ * (_ - _)
  linarith

end SteinbergRankThree.Picard.Slices.Nets.Cover
