import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.FrameExtension
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {α κ μ ν : Type} [Finite κ] [Finite μ] [Finite ν] [PolyClosed R] [Q.Linear] {a b c m σ : ℝ}

theorem _root_.RankTwoForms.Planes.Acts.IsIdeal.window_window {L : Lin} [Ranked L] {𝒜 : Acts Q R L} {Γ : L.Sub ν} (h : 𝒜.IsIdeal Γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (l : b + m ≤ c) (fit : c ≤ Nat.card κ) (fit' : m ≤ Nat.card μ) : 𝒜.window μ (𝒜.window κ Γ a c) b m = 𝒜.window μ Γ (a + b) m := by
  refine eq_of_le_of_rk_le (fun y w => ?_) ?_
  · rw [Acts.window, 𝒜.window_sup_deep ha (add_nonneg hb hm) l fit] at w
    simp only [Acts.window, Lin.Map.mem_preimage, ← add_assoc] at w ⊢
    have p t := Planes.IsPoly.X_pow (R := R) (Q.short_len t)
    have q := Planes.IsPoly.X_pow (R := R) ((Q.short_len (a + b)).mono (.of_forall fun i => Nat.sub_le _ (Q.len a i + Q.len b i)))
    have u := sub_mem w (le_sup_right (a := Γ) (𝒜.deep_anti (by linarith) (𝒜.times_times_sub (κ' := κ) (p a) (p b) (Q.ratio_len ha) (fun _ => dvd_rfl) y)))
    rw [Acts.raise, Acts.raise, sub_sub_cancel] at u
    have v := 𝒜.times_times_sub' (κ' := ν) (κ'' := ν) q ((p a).mul (p b)) y
    rw [𝒜.deep_eq_bot le_rfl, Lin.Sub.mem_bot, sub_eq_zero] at v
    have k := h.sup (𝒜.isIdeal_deep (a := a + b + m) (by positivity)) q _ u
    rw [Acts.mul, v] at k
    simpa only [Acts.times, Acts.raise, ← pow_add, Nat.sub_add_cancel (len_add_le Q ha hb _)] using k
  · rw [𝒜.rk_window _ hb hm fit', 𝒜.rk_window _ (add_nonneg ha hb) hm fit', 𝒜.count_window _ ha hb (by linarith) fit,
      𝒜.count_window _ ha (add_nonneg hb hm) l fit, add_assoc]; simp

variable (Q R) in
def layerUnits (hm : 0 ≤ m) : Differential Q R (m + m) where
  degree i j := Q.len m i + min j.2 (Q.len m i) - j.1
  symbol i j := if j.1 < Q.len m i then C ((-1) ^ j.1) * (binomial (j.1 - 1) j.1 * binomial (Q.len (m + m) i) (Q.len (m + m) i - j.1)) else 0
  le := .of_forall fun i j => by
    have := len_add_le Q hm hm i
    refine ⟨by omega, ?_⟩
    split; exacts [(natDegree_C_mul_le ..).trans ((natDegree_mul_le_of_le (natDegree_binomial_le ..) (natDegree_binomial_le ..)).trans (by omega)), by simp]
  eval j k a s s' := by
    simp only [apply_ite (eval _), eval_mul, eval_C, eval_zero]
    refine SumClosed.ite (fun l => ?_) fun _ => SumClosed.zero
    have t := (Q.short_len m).mono (l.mono fun _ => le_of_lt)
    exact RingClosed.mul (Powers.one.neg t) (RingClosed.mul (binomial_mem (t.mono (by simp)) t s s') (binomial_mem (Q.short_len _) ((Q.short_len (m + m)).mono (by simp)) s s'))

theorem cut_layerUnits {L : Lin} [Ranked L] {𝒜 : Acts Q R L} {ℬ : Acts (Q.mul Q) R L} (w : 𝒜.Widens ℬ) (hm : 0 ≤ m) (l : m ≤ 1) (e y) :
    𝒜.cut Unit (m + m) (ℬ.opers Unit Unit (layerUnits Q R hm).entry y) = 𝒜.cut Unit (m + m) (𝒜.raise Unit Unit m (ℬ.swap e (𝒜.cut Unit m y))) := by
  have s : Acts.IsOpers R fun i j p => X ^ min j.2 (Q i) * C (p.coeff j.1) := fun j =>
    (IsOper.mul (.X_pow (Width.Linear.short.mono (.of_forall fun _ => min_le_right ..)))).comp ⟨fun _ => ⟨by simp, by simp [smul_eq_C_mul]⟩, fun p => .const (p.coeffs _)⟩
  have : ℬ.swap e = ℬ.opers Unit Unit fun i j p => X ^ min j.2 (Q i) * C (p.coeff j.1) := by
    rw [Acts.swap, Acts.opers]; congr 1; ext i p q
    simp [Acts.opersMatrix, Acts.exchange, Matrix.one_apply, Prod.ext_iff, Fin.ext_iff, ite_and, apply_ite (coeff · p.1.1)]
  have p := IsOper.mul (Planes.IsPoly.X_pow (R := R) (Q.short_len m))
  have s' : Acts.IsOpers R fun i j p => X ^ min j.2 (Q i) * C ((p %ₘ X ^ Q.len m i %ₘ X ^ (Nat.card Unit * Q i)).coeff j.1) :=
    fun j => (s j).comp ((IsOper.cut _).comp (.cut _))
  rw [this, ← 𝒜.rem_X_pow (Q.ratio_add (Q.ratio_len hm) (Q.ratio_len hm)), Acts.cut_eq, Acts.rem, Acts.rem, Acts.raise, w.opers_oper s (.cut _), w.oper_opers s' p,
    w.oper_opers (Differential.isOpers _) (.cut _), w.oper_opers (fun j => p.comp ((IsOper.cut _).comp (s' j))) (.cut _)]
  refine DFunLike.congr_fun (Acts.opers_congr (fun j => (IsOper.cut _).comp ((IsOper.cut _).comp (Differential.isOpers _ j))) (.of_forall fun i j p _ => ?_)) y
  have two := len_add_le Q hm hm i
  have one : Q.len m i ≤ Q i := by simpa [Width.len] using Q.len_mono l i
  have v k (h : k ≤ Q.len (m + m) i) : ((layerUnits Q R hm).symbol i j).eval (k : Qbar) = if j.1 < Q.len m i ∧ k = j.1 then 1 else 0 := by
    have b n r := eval_binomial (F := Qbar) n r k 0
    simp only [Nat.cast_zero, sub_zero, add_zero] at b
    by_cases g : j.1 < Q.len m i <;> simp only [layerUnits, g, ite_true, ite_false, eval_mul, eval_C, b, h, eval_zero, true_and, false_and]
    obtain u | u | u := lt_trichotomy k j.1
    · simp [Nat.le_sub_one_of_lt u, u.ne, Nat.choose_eq_zero_of_lt (show j.1 - 1 - k < j.1 by omega)]
    · rw [← u]; cases k <;> simp [← mul_pow]
    · simp [u.ne', Nat.choose_eq_zero_of_lt (show Q.len (m + m) i - k < Q.len (m + m) i - j.1 by omega)]
  ext k
  simp only [coeff_modByMonic_X_pow, Differential.entry, coeff_X_pow_mul', coeff_euler, coeff_C, Nat.card_unique, one_mul]
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  rw [v _ (by omega)]; simp only [layerUnits]; grind

variable {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {A : α → K.Sub Unit} {S : Set Site} {D : α →₀ ℝ}

variable (𝒜 S) in
structure Ordinary.Twice where
  second : Ordinary Q R K
  both : Ordinary (Q.mul Q) R K
  left : 𝒜.Widens both.toActs
  right : second.WidensRight both.toActs
  disjoint : Disjoint (𝒜.sites ∪ S) second.sites
  off : Disjoint (𝒜.sites ∪ both.sites) S

theorem Row.exists_le_window (x : Row α 𝒜) (t : 𝒜.Twice S) (o : ∀ k, On S (A k)) (z : 0 ≤ D) (ha : 0 ≤ a) (hm : 0 ≤ m) (l : m + m ≤ 1)
    (thick : ∀ k ∈ D.support, m + m ≤ D k) : ∃ Y ≤ x.window Unit A D (a + m) m, On (t.second.sites ∪ S) Y ∧
      exc (t.second.res.polys Unit m) Y ≤ exc ⊤ (x.window Unit A (D + D) a m) := by
  obtain ⟨𝒜', ℬ, w, w', d, f⟩ := t
  have e i : Nat.card Unit * Q i = Q i := by simp
  have fit : m + m ≤ Nat.card Unit := by simpa
  have ⟨o₁, o₂, o₃⟩ : (∀ k, On 𝒜.sitesᶜ (A k)) ∧ (∀ k, On 𝒜'.sitesᶜ (A k)) ∧ ∀ k, On ℬ.sitesᶜ (A k) := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> sites [o k]
  have v := Ordinary.widens_res w; have v' := Ordinary.widensRight_res w'
  let x' := x.widen e w w'
  have r : ValuedField.red (ℬ.swap e).graph = (ℬ.res.swap e).graph := ℬ.red_op _ _ (Entries.one.submatrix ..)
  have s k y (h : y ∈ (A k).pow Unit) : ℬ.swap e y ∈ (A k).pow Unit := ℬ.op_mem_pow _ _ (Entries.one.submatrix ..) (ℬ.stable (o₃ k)) h
  have there := Row.image_window_le (x := x) (x' := x') rfl e r (fun y => (w.match_unit w' e y).1) (fun y => (v.match_unit v' e y).1) s o₁ o₂ (add_nonneg z z) ha
  have back := Row.image_window_le (x := x') (x' := x) rfl e r (fun y => (w.match_unit w' e y).2) (fun y => (v.match_unit v' e y).2) s o₂ o₁ (add_nonneg z z) ha
  simp only [Nat.card_unique, Nat.cast_one, one_smul, one_mul, Lin.Map.image_le_iff] at there back
  have cut y : ℬ.res.swap e (𝒜.res.cut Unit m y) = 𝒜'.res.cut Unit m (ℬ.res.swap e y) := (v.match_unit v' e y).1 (.jet .zero _)
  refine ⟨(𝒜'.res.cut Unit m).image (x'.window Unit A (D + D) a 1), Lin.Map.image_le_iff.2 fun y h => Lin.Map.mem_preimage.2 ?_,
    Class.HasMap.image (On.inl (𝒜'.on_res_oper (.jet .zero _))) (x'.on_window o (add_nonneg z z)), ?_⟩
  · rw [Row.window, ← (x.isIdeal_fibre o₁ z).window_window ha hm hm le_rfl fit (by linarith), ← v.swap_swap e y, ← cut]
    refine Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, (layerUnits Q R hm).window_le x w o₁ o₃ z (add_nonneg hm hm) thick ha (add_nonneg hm hm) fit
      (Lin.Map.mem_image.2 ⟨_, Lin.Map.preimage_mono _ (sup_le_sup_left (𝒜.res.deep_anti (by linarith)) _) (Lin.Map.mem_preimage.1 (back h)), rfl⟩), _, ?_, add_sub_cancel ..⟩)
    rw [Acts.mem_deep, map_sub, cut_layerUnits v hm (by linarith) e, sub_self]
  · refine le_trans (excess_mono₃ (Lin.Map.image_mono _ fun y _ => Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_top, v.swap_swap e y⟩) ?_)
      (((𝒜'.res.cut Unit m).excess_image_le₄ ..).trans ((ℬ.res.swap e).excess_image_le₄ ..))
    rw [Row.window, ← 𝒜.res.window_sup_deep (m := 1) ha hm (by linarith) (by simp), Lin.Map.image_le_iff, Lin.Map.image_le_iff]
    refine sup_le (there.trans (Lin.Map.preimage_mono _ ((Lin.Map.gc _).le_u_l _))) fun y h => ?_
    rw [Lin.Map.mem_preimage, Lin.Map.mem_preimage, ← cut, 𝒜.res.mem_deep.1 h, map_zero]; exact zero_mem _

theorem Row.corank_window_sup_le (x : Row α 𝒜) (t : 𝒜.Twice S) (o : ∀ k, On S (A k)) (z : 0 ≤ D) (p : 0 ≤ σ) (ha : 0 < a) (l : a < b) {X : K.Res.Sub κ}
    (h : On (t.second.sites ∪ S)ᶜ X) : exc ⊤ (x.window κ A D b (Nat.card κ) ⊔ X) ≤ (σ + x.torsion A (D + D) σ / a) * exc ⊤ X := by
  have d := t.disjoint; have f := t.off
  have o' k : On 𝒜.sitesᶜ (A k) := by sites [o k]
  have lim := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, ⟨one, thick⟩, small, pos⟩ := (((add_zero (0 : ℝ) ▸ lim.add lim).eventually ((eventually_le_nhds one_pos).and (D.support.eventually_all.2 fun k s =>
    eventually_le_nhds ((z k).lt_of_ne' (Finsupp.mem_support_iff.1 s))))).and ((lim.eventually_le_const (sub_pos.2 l)).and (eventually_gt_atTop 0))).exists
  obtain ⟨hm, whole⟩ : 0 < (n : ℝ)⁻¹ ∧ (Nat.card κ * n : ℕ) * (n : ℝ)⁻¹ = Nat.card κ := ⟨by positivity, by push_cast; field_simp⟩
  generalize (n : ℝ)⁻¹ = m at *
  have fit : m ≤ Nat.card Unit := by rw [Nat.card_unique, Nat.cast_one]; linarith
  have i := x.isIdeal_fibre o' z
  obtain ⟨Y, le, y, r⟩ := x.exists_le_window t o z ha.le hm.le one thick
  have e : exc (t.second.res.polys Unit m) Y ≤ m * (σ + x.torsion A (D + D) σ / a) := by
    rw [excess_of_ge₂ le_top, rk_top] at r; linear_combination r + x.le_rk_window o' (add_nonneg z z) p hm.le fit ha le_rfl
  have key (j : ℕ) (g : j * m ≤ Nat.card κ) :
      𝒜.res.count (x.window κ A D b (Nat.card κ) ⊔ X) (j * m) ≤ (σ + x.torsion A (D + D) σ / a) * 𝒜.res.count X (j * m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_one_mul] at g ⊢
      have c : 0 ≤ j * m := by positivity
      have u : Y ⊔ 𝒜.res.window Unit X (j * m) m ≤ 𝒜.res.window Unit (x.window κ A D b (Nat.card κ) ⊔ X) (j * m) m :=
        sup_le (le.trans <| (i.window_le (by positivity) (by linarith) hm.le fit).trans <|
          (i.window_window (ha.trans l).le c hm.le g le_rfl fit).ge.trans (𝒜.res.window_mono le_sup_left)) (𝒜.res.window_mono le_sup_right)
      have s : 𝒜.sites ⊆ (t.second.sites ∪ S)ᶜ := by sites
      have on {T} {X : K.Res.Sub κ} (s : 𝒜.sites ⊆ T) (h : On T X) : On T (𝒜.res.window Unit X (j * m) m) :=
        Class.HasMap.preimage (On.mono (𝒜.on_res_oper (.mul (.X_pow (Q.short_len _)))) s) (Class.sup _ h (On.mono 𝒜.on_deep s))
      have q := t.second.on_res_polys (κ := Unit) (v := m)
      have k := excess_mono₃ (le_refl (t.second.res.polys Unit m ⊓ ⊤)) (u.trans (bot_sup_eq _).ge)
      rw [excess_inf_sup_of_on_compl₂ (On.inl q) y (Class.top _) (on s h), excess_inf_sup_of_on_compl₂ q (Class.bot _) (Class.top _)
        (on (by sites) (Class.sup _ (On.compl (x.on_window o z) d.symm) (by sites))), excess_bot₂, Acts.rk_polys _ hm.le fit] at k
      grw [e, mul_assoc, mul_le_mul_iff_right₀ hm, excess_of_ge₂ le_top, excess_of_ge₂ le_top, rk_top, 𝒜.res.rk_window _ c hm.le fit, 𝒜.res.rk_window _ c hm.le fit] at k
      · linarith [ih (by linarith)]
      exact exc_nonneg ..
  simpa only [whole, Acts.count, 𝒜.res.deep_eq_bot le_rfl, sup_bot_eq] using key _ whole.le

theorem Row.HasJets.excess_top_jets_sup_le_mul [Infinite α] {x : Row α 𝒜} (j : x.HasJets A σ) (t : 𝒜.Twice S) (c : S.Countable) (o : ∀ k, On S (A k)) {X : K.Res.Sub κ} (h : On Sᶜ X) :
    exc ⊤ (x.jets κ A (Nat.card κ) ⊔ X) ≤ σ * exc ⊤ X := by
  have z := (Nat.card κ).cast_nonneg (α := ℝ)
  wlog h' : On t.second.sitesᶜ X generalizing X
  · obtain ⟨g, T, f, -, -, d, k⟩ := exists_perm_fresh (𝒜.countable.union c) t.second.countable X
    rw [← (perm g).excess_hom_eq, ← (perm g).excess_hom_eq ⊤ X, Hom.map_sup, On.fixed (j.on_jets z le_rfl o) f, Lax.map_top]
    exact this (On.mono (On.image h g) (by rintro _ ⟨s, n, rfl⟩ m; exact n (g.injective (f _ (.inr m)) ▸ m))) (On.compl k (Set.disjoint_union_right.2 ⟨t.disjoint.symm, d⟩))
  have e := j.error.comp (tendsto_smul_largeMassFilter two_pos)
  refine le_of_tendsto_of_tendsto (((continuous_excess₃ continuous_const (continuous_id.sup continuous_const)).tendsto _).comp (j.tendsto z le_rfl))
    (by simpa only [mul_zero, add_zero] using ((e.const_mul 8).const_add σ).mul_const (exc ⊤ X)) ?_
  filter_upwards [eventually_le_half_mass α 0] with D ⟨z, p, _⟩
  refine (x.corank_window_sup_le t o z j.mem.1 (half_pos p) (half_lt_self p) (Set.compl_union .. ▸ On.inter h' h)).trans (mul_le_mul_of_nonneg_right ?_ (exc_nonneg ..))
  grw [x.torsion_le_error (add_nonneg z z), Function.comp, mass_smul, two_smul]; exact le_of_eq (by ring)

end RankTwoForms.Integers.Orbits
