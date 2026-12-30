import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.StarWidth
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.NegativeTwist

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms Filter Topology Function Finset
open SteinbergRankThree (AdicField)
open scoped ENNReal

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Variety K 𝔾 Lam.Point} (h : IsLam S)
include h

set_option maxHeartbeats 800000

theorem IsLam.negative_star {c₁ ε : ℝ} (c₀ : 0 < c₁) (ε₀ : 0 < ε) : ∃ θ > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {R : Minors.Roots K V} {g} {F : Forest 𝔾 V E} {X : Star V S} {w t c} {a : Fin m → V}, X.In F → (∀ e, F.tip e ∈ X.leaves) → w ∈ (mod S R g F).dom →
      (∀ i, a i ∈ X.all) → t.Pos → c ∈ Set.Ioc 0 c₁ → X.total w + t ≤ c • t → (θ • t - 2 • X.slack).Pos → ∀ j < 2 * 𝔾.m,
        letI v i : V → Width := Pi.single (a i) ((c / m) • t)
        ∀ᶠ x in (cox R).regulars v ∅, (cox R).coh (mod S R g F) 2 v x w j ≤ .ofReal (ε * (X.mass R w * 𝔾.vol t)) := by
  let D := 2 * 𝔾.m
  obtain ⟨n, s₁, n₀⟩ := (((tendsto_const_div_atTop_nhds_zero_nat ((5 * (D * c₁ + 1)) ^ D)).eventually_le_const (by positivity : 0 < ε / 3)).and
    (eventually_ge_atTop 1)).exists
  have n₁ : (1 : ℝ) ≤ n := by simpa
  let A := (2 * D + 3) * c₁
  obtain ⟨θ, ⟨s₂, θ₁⟩, θ₀ : 0 < θ⟩ := ((((ContinuousAt.eventually_lt (f := fun θ : ℝ => (2 * n + 3) ^ D * ((D + 1) * ((A + θ) ^ D - A ^ D))) (x₀ := 0)
    (g := fun _ => ε / 3) (by fun_prop) (by fun_prop) (by simpa)).and (eventually_le_nhds (by positivity : (0 : ℝ) < (n : ℝ)⁻¹))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  refine ⟨θ, θ₀, ?_⟩
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat ((2 * n + 3) ^ D * (D * c₁ + 1 + 4 * c₁) ^ D)).eventually_le_const (by positivity : 0 < ε / 3),
    eventually_gt_atTop 0] with m s₃ m₀ V E _ _ _ R g F X w t c a k all dom mem t₀ ⟨p, hi⟩ lo thin j lt
  let v (i) : V → Width := Pi.single (a i) ((c / m) • t)
  let Y := (n : ℝ)⁻¹ • (c • t - X.total w)
  have G := h.good (R := R) (g := g) k.small
  have t₁ := t₀.le; have P₀ := X.slack_nonneg
  have U := mul_nonneg (X.mass_nonneg (R := R) (nonneg_of_dom dom)) (𝔾.vol_pos t₀).le
  have fv (i) : (cox R).Free (⊤ : Submonoid (cox R).R) (v i) := (free_single (e := id) _ (t₀.smul (by positivity))).mono (by simp)
  have Y₀ : θ • t ≤ Y := by simp only [Y]; grw [θ₁, ← le_sub_iff_add_le'.2 lo]
  have Y₁ : Y ≤ (n : ℝ)⁻¹ • c₁ • t := by simp only [Y]; grw [sub_le_self _ (X.total_nonneg (nonneg_of_dom dom)), hi]
  have Y₂ : Y.Pos := fun j => (t₀.smul θ₀ j).trans_le (Y₀ j)
  have fy := free_single (R := R) (e := id) X.root Y₂
  have off {u} (o : u ∉ X.all) (i) : v i u = 0 := Pi.single_eq_of_ne (ne_of_mem_of_not_mem (mem i) o).symm _
  have tm (i) : X.total (m • v i) = c • t := by rw [map_nsmul, X.total_single (mem _)]; match_scalars; field_simp
  have tv : X.total (∑ i ∈ ∅ᶜ, v i) = c • t := by simp only [v, map_sum, X.total_single (mem _), sum_const, compl_empty, card_fin]; match_scalars; field_simp
  have z₀ := (Cox.free_sum fv ∅ᶜ).nonneg
  have near : 0 ≤ (A + θ) ^ D - A ^ D := sub_nonneg.2 (by gcongr ?_ ^ _; linarith)
  have top (l) (i : l ∈ Iic j) : ∀ᶠ x in (cox R).regulars v ∅, ∀ k, (cox R).coh (mod S R g F) 2 v x (w + (n + 1 + l) • Pi.single X.root Y) k ≤
      .ofReal ((((D * c₁ + 1) / n) ^ D + (D * c₁ + 1 + 4 * c₁) ^ D / m + (D + 1) * ((A + θ) ^ D - A ^ D)) * (X.mass R w * 𝔾.vol t)) := by
    have d := G.add_mem dom (nsmul_nonneg fy.nonneg (n + 1 + l))
    have tw : X.total (w + (n + 1 + l) • Pi.single X.root Y) = c • t + (l + 1) • Y := by
      rw [map_add, map_nsmul, X.total_single (mem_insert_self ..)]; simp only [Y]; match_scalars <;> field_simp <;> ring
    have ow (u) (o : u ∉ X.all) : (w + (n + 1 + l) • Pi.single X.root Y : V → Width) u = w u := by simp [(ne_of_mem_of_not_mem (mem_insert_self ..) o).symm]
    have Z₀ : θ • t ≤ (l + 1) • Y := Y₀.trans (le_self_nsmul Y₂.le (by simp))
    have Z₁ : (l + 1) • Y ≤ (D * c₁ / n) • t := (nsmul_le_nsmul_left Y₂.le ((mem_Iic.1 i).trans_lt lt : l + 1 ≤ D)).trans (by grw [Y₁]; exact le_of_eq (by module))
    simp only [id] at d
    generalize w + (n + 1 + l) • Pi.single X.root Y = w', (l + 1) • Y = Z at d tw ow Z₀ Z₁
    obtain ⟨u, du, out, e, move⟩ := k.exists_moves h all d z₀ (fun u o => by simp [off o])
      (by rw [tw, tv, add_sub_cancel_left]; exact fun j => (thin j).trans_le (sub_le_sub_right Z₀ _ j)) thin
    have tu : X.total u + X.slack ≤ ((D * c₁ + 1) / n) • t := by
      grw [show X.total u + X.slack = Z + θ • t - X.slack by rw [tw, tv] at e; linear_combination (exp := 1) e, sub_le_self _ P₀, Z₁, θ₁]
      exact le_of_eq (by module)
    rw [← map_add] at e
    filter_upwards [k.coh_le h all (ρ := 2) (b := ∅) (c := A) (θ := θ) (t := t) d (G.add_mem du z₀) move (fun u o => by simp [off o, out u o]) fv (by simp)
      (by simp) one_le_two (e ▸ le_add_of_nonneg_right thin.le) (by
        grw [tw, tv, Z₁, div_le_self (by positivity) n₁, hi]; exact le_of_eq (by simp only [A, D]; module)) (by rw [e]; exact le_of_eq (by abel)),
      G.higher_le (ρ := 2) (b := ∅) fv (by simp) (by simp) one_le_two du fun _ => m,
      G.coh_le (ρ := 2) (b := ∅) fv (by simp) (by simp) one_le_two du] with x l₁ l₂ l₃ i
    replace l₁ := l₁ nofun {i}
    simp only [sum_singleton, prod_empty, Nat.cast_one, one_mul, Star.mass_congr ow] at l₁
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine l₁.trans (add_le_add ?_ (by simp [D]))
    obtain rfl | ne := eq_or_ne 0 i
    · refine (sum_singleton ..).ge.trans ((l₃ nofun {0}).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ ((k.size_le h du (w := w) (by simp +contextual [out, ow]) tu).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) U)))))
      simp [filter_eq', Cox.twice, G.cuts_empty]
    refine (sum_singleton ..).ge.trans ((l₂ nofun {i} (by simpa)).trans (ENNReal.ofReal_le_ofReal ?_))
    have big (i) := have b := nsmul_nonneg (fv i).nonneg m
      k.size_le h (G.add_mem (G.add_mem (G.add_mem du (nsmul_nonneg z₀ 2)) b) b) (w := w) (c := D * c₁ + 1 + 4 * c₁) (t := t)
        (by simp +contextual [out, ow, off]) (by
          rw [map_add, map_add, map_add, tm, map_nsmul, tv]; simp only [add_right_comm _ _ X.slack]
          grw [tu, div_le_self (by positivity) n₁, hi]; exact le_of_eq (by module))
    grw [sum_le_sum fun i _ => div_le_div_of_nonneg_right (big i) (sq_nonneg _)]
    simp only [prod_empty, Nat.cast_one, one_mul, sum_const, compl_empty, card_fin, nsmul_eq_mul]
    generalize X.mass R w * 𝔾.vol t = U at *
    grw [← show (m : ℝ) ≤ m + 1 by simp, ← show 0 ≤ ((D * c₁ + 1) / n) ^ D by positivity]
    exact le_of_eq (by simp only [zero_add, D]; field_simp)
  filter_upwards [(eventually_all_finset _).2 top, Cox.eventually_deg] with x top d
  have l := fy.coh_le_pow d G dom j (fun l i => top l (mem_Iic.2 i)) 0 (by simp)
  rw [zero_nsmul, add_zero, show (2 * (n + 1 : ℕ) + 1 : ℝ≥0∞) ^ j = .ofReal ((2 * n + 3) ^ j) by norm_cast, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc] at l
  refine l.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ U))
  have le : (2 * n + 3 : ℝ) ^ j ≤ (2 * n + 3) ^ D := pow_le_pow_right₀ (by linarith) lt.le
  rw [mul_add, mul_add, ← add_thirds ε]
  refine add_le_add (add_le_add (le_trans ?_ s₁) (by grw [le, ← s₃, mul_div_assoc])) (by grw [le]; exact s₂.le)
  rw [le_div_iff₀' (by positivity), ← mul_assoc]
  grw [show (n : ℝ) * (2 * n + 3) ^ j ≤ (5 * n) ^ D from le_trans (by rw [pow_succ']; gcongr <;> linarith) (pow_le_pow_right₀ (by linarith) (show j + 1 ≤ D from lt)),
    ← mul_pow]
  exact le_of_eq (congrArg (· ^ D) (by field_simp))

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder I] [Fintype I] {R : Minors.Roots K V} {g : V → 𝔾} {F : Forest 𝔾 V E}
  {X : Star V S} {w : V → Width} {t : Width} {v : I → V → Width} {e : ℝ≥0∞}

theorem IsLam.negative_forest (t₀ : t.Pos) (e₀ : 0 < e) {N : Set V} {ω : Width} {L : ℝ} (sub : N ⊆ X.leaves) (off : ∀ i, ∀ a ∉ X.leaves, v i a = 0)
    (base : ∀ {E : Type} [Fintype E] {F : Forest 𝔾 V E} {w}, X.In F → (∀ e, F.tip e ∈ X.leaves) → w ∈ (mod S R g F).dom → (∀ a, w a ≤ L • t) →
      (∀ a ∈ N, w a ≤ ω) → ∀ j < 2 * 𝔾.m, ∀ᶠ x in (cox R).regulars v ∅, (cox R).coh (mod S R g F) 2 v x w j ≤ e) (n : ℕ) {c : ℝ} (k : X.In F)
    (root : ∀ e, F.src e ∉ X.leaves ∧ F.tip e ≠ X.root) (dom : w ∈ (mod S R g F).dom) (c₁ : 1 ≤ c) (hi : c * ((2 * 𝔾.m + 1) * S.bound) ^ n ≤ L)
    (le : ∀ a, w a ≤ c • t) (narrow : ∀ a ∈ N, ∀ j, w a j < ω j) {j : ℤ} (lt : j < 2 * 𝔾.m) (count : #{e | F.tip e ∉ X.leaves} + j < n) :
    ∀ᶠ x in (cox R).regulars v ∅, (∀ i c, IsScalar (Lam.rate⁻¹ • v i) (x i c).1) →
      (cox R).coh (mod S R g F) 2 v x w j ≤ (((2 * 𝔾.m + 3) * 2 ^ (2 * 𝔾.m + 1) + 3) ^ n : ℕ) * e := by
  classical
  have b₁ := S.one_le_bound; have t₁ := t₀.le
  induction n using Nat.strong_induction_on generalizing E w c j with | _ n ih
  obtain neg | pos := lt_or_ge j 0
  · exact .of_forall fun _ _ => (multiCubeCohomologyDim_of_neg neg).trans_le bot_le
  lift j to ℕ using pos
  obtain none | some := ({e | F.tip e ∉ X.leaves} : Finset E).eq_empty_or_nonempty
  · refine (base k (by simpa using none) dom (fun a => ?_) (fun a m j => (narrow a m j).le) j (by omega)).mono fun x l _ =>
      l.trans (le_mul_of_one_le_left' (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by simp))))
    grw [le, ← hi, ← one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) b₁), mul_one]
  obtain _ | n := n
  · omega
  obtain ⟨d, depth⟩ := F.depth
  obtain ⟨s, thick, max⟩ := exists_max_image _ (d <| F.tip ·) some
  simp only [mem_filter, mem_univ, true_and] at thick max
  have leaf (f) : F.src f ≠ F.tip s := fun eq => (depth f).not_ge (eq ▸ max f fun m => by
    obtain ⟨_, a, b, -⟩ := k.edge m; exact (root s).2 (eq ▸ F.injective b ▸ a))
  obtain ⟨κ, ⟨κ₁, κ₂⟩, κ₀ : 0 < κ⟩ := ((((eventually_all.2 fun j => eventually_le_nhds (t₀ j)).and (N.toFinite.eventually_all.2 fun a m => eventually_all.2 fun j =>
    ContinuousAt.eventually_lt (f := fun κ : ℝ => w a j + 2 * 𝔾.m * κ) (g := fun _ => ω j) (by fun_prop) (by fun_prop) (by simpa using narrow a m j))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨u, P, free, size, lift⟩ := h.exists_lifts k.small dom leaf κ₀
  have G := h.good (R := R) (g := g) k.small
  have up {l : ℕ} (p : l ≤ j + 1) : w + l • u ∈ (mod S R g F).dom ∧ (∀ a, (w + l • u) a ≤ (c * ((2 * 𝔾.m + 1) * S.bound)) • t) ∧
      ∀ a ∈ N, ∀ j, (w + l • u) a j < ω j := by
    have m (a i) : (w + l • u) a i ≤ w a i + 2 * 𝔾.m * u a i := by
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : l ≤ 2 * 𝔾.m)) (free.nonneg a i)
    refine ⟨G.add_mem dom (nsmul_nonneg free.nonneg l), fun a i => (m a i).trans ?_, fun a o i => (m a i).trans_lt (lt_of_le_of_lt ?_ (κ₂ a o i))⟩
    · have := t₀ i
      have x : w a i ≤ S.bound * (c * t i) := (le a i).trans (le_mul_of_one_le_left (a := S.bound) (b := c * t i) (by positivity) b₁)
      have y : u a i ≤ S.bound * (c * t i) := (size a i).trans (by split; exacts [by grw [le _ i]; rfl, by grw [← b₁, ← c₁, κ₁ i]; simp])
      grw [x, y]; exact le_of_eq (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    · grw [size a i, ite_eq_right (by rintro (rfl | rfl); exacts [(root s).1 (sub o), thick (sub o)])]
  let e' : ℝ≥0∞ := (((2 * 𝔾.m + 3) * 2 ^ (2 * 𝔾.m + 1) + 3) ^ n : ℕ) * e
  by_cases v₀ : 0 ≤ v
  swap; exact Cox.eventually_deg.mono fun x d => (v₀ fun i => (cox R).nonneg (d i 0)).elim
  have corner (y : Finset I) : w ≤ w + ∑ i ∈ y, v i := le_add_of_nonneg_right (sum_nonneg fun i _ => v₀ i)
  obtain ⟨δ, layer, δ₀ : 0 < δ⟩ := (((tendsto_finsetSum univ fun (y : Finset I) _ => ENNReal.Tendsto.const_mul (a := (∏ i ∈ yᶜ, (2 : I → ℕ) i : ℕ))
    (h.tendsto_layer k.small (upper_dom (corner y) dom) s) (.inr (ENNReal.natCast_ne_top _))).eventually_le_const (u := e')
      (by simp only [mul_zero, sum_const_zero]; positivity)).and self_mem_nhdsWithin).exists
  have less := ((F.cell s).inside_lower δ₀).le
  have k₂ : X.In (F.put s ((F.cell s).lower δ)) := ⟨fun e => (k.small e).mono (F.cell_update_le less e), fun m =>
    (k.edge m).imp fun f r => ⟨r.1, r.2.1, (update_of_ne (by rintro rfl; exact thick (r.2.1 ▸ m)) ..).trans r.2.2⟩⟩
  have k₃ : X.In (F.sub (· ≠ s)) := ⟨fun _ => k.small _, fun m => let ⟨f, r⟩ := k.edge m; ⟨⟨f, by rintro rfl; exact thick (r.2.1 ▸ m)⟩, r⟩⟩
  have c₂ : 1 ≤ c * ((2 * 𝔾.m + 1) * S.bound) := one_le_mul_of_one_le_of_one_le c₁ (one_le_mul_of_one_le_of_one_le (by simp) b₁)
  rw [pow_succ', ← mul_assoc] at hi
  have fewer : #{e : {e // e ≠ s} | F.tip e ∉ X.leaves} < #{e | F.tip e ∉ X.leaves} := (card_map (.subtype _)).ge.trans_lt <|
    card_lt_card ((ssubset_iff_of_subset (by intro; simp +contextual)).2 ⟨s, by simpa⟩)
  filter_upwards [Cox.eventually_deg, (eventually_all_finset (Icc (0 : ℤ) j)).2 fun i m => have u := up (l := 1) (by simp)
      ih n (by simp) k₃ (fun _ => root _) (dom_mono (F.load_sub _) u.1) c₂ hi u.2.1 u.2.2 (j := i) ((mem_Icc.1 m).2.trans_lt lt)
        (by rw [mem_Icc] at m; dsimp only; omega),
    (eventually_all_finset (Ico (0 : ℤ) j)).2 fun i m => (eventually_all_finset (Iic (j + 1))).2 fun l p => have u := up (mem_Iic.1 p)
      ih n (by simp) k₂ root (dom_mono (F.vertexWeight_update_le less) u.1) c₂ hi u.2.1 u.2.2 (j := i) ((mem_Ico.1 m).2.trans lt)
        (by rw [mem_Ico] at m; dsimp only; omega)] with x d l₃ l₂ o
  have G₂ := h.good (R := R) (g := g) k₂.small
  refine (Cox.coh_le_of_lifts (e := e') (N := mod S R g F) d G.1 ⟨{ G₂.1 with }, G.upper, fun n m => G₂.exact n (dom_mono (F.vertexWeight_update_le less) m)⟩
    (isMod (S := S)).bot (fun _ => null_le_null_update_cell less) (fun _ => null_mono Subtype.val fun e => ⟨rfl, rfl, F.cell_update_le less e⟩)
    free (lift δ δ₀) (fun i c => ⟨o i c, off i _ thick⟩) dom (fun y => ⟨corner y, by simp [off _ _ thick]⟩) j (fun i p => ?_) (fun i p l q => ?_) layer).trans ?_
  · exact (lt_or_ge i 0).elim (fun z => (multiCubeCohomologyDim_of_neg z).trans_le bot_le) fun z => by simpa only [one_nsmul] using! l₃ i (mem_Icc.2 ⟨z, p⟩) o
  · exact (lt_or_ge i 0).elim (fun z => (multiCubeCohomologyDim_of_neg z).trans_le bot_le) fun z => l₂ i (mem_Ico.2 ⟨z, p⟩) l (mem_Iic.2 q) o
  rw [pow_succ' _ n, Nat.cast_mul, mul_assoc]; push_cast [e']
  have le : j ≤ 2 * 𝔾.m := by omega
  gcongr <;> norm_cast

end SteinbergForms.Scalar
