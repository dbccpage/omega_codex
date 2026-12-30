import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.NewtonHermiteInterpolation
import Gln.GaussianModel.RankTwo.Points.Rows.Defs
import Gln.GaussianModel.RankTwo.Points.Rows.LengthLimits

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Rows Filter Topology Finset Lin.Sub ValuedField
open GaussianFoundations.Motives (Qbar on_redAt)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {θ v : ℝ}

theorem tends_ball {Θ} (T : F.AtDepth Θ) (o : 0 ≤ θ) (l : θ ≤ Θ) : T.Tends (fun i => (T.D i).ball θ) (fibMod Θ (ball θ)) := by
  obtain ⟨X, le, t⟩ := Far.AtDepth.exists_ball T o
  have p := T.pos
  rwa [← eq_of_le_of_rk_le le (ge_of_tendsto t.rk (T.eq.mono fun i ⟨_, _, e⟩ => ?_))]
  rw [(T.D i).rk_ball o (e.symm ▸ l), e, rk_fibMod _, rkMod_of_le (ball_le_ball o), len_ball_ball l]; simp [sub_div, p.ne']

theorem exists_compare (o : 0 < θ) (hv : 0 ≤ v) (J : (F.K.Red θ).Sub Unit) : ∃ T : Set Site, T.Countable ∧ ∀ (Φ : Frame W (.N τ)) (κ : Type) [Finite κ]
    {α : Type} [Fintype α] {ε r : ℝ} {E : ℕ} (c : α ⊕ α → F.I → Qbar) (A : α ⊕ α → F.I → L.Sub Unit) [∀ a, HasLim (A a)], Disjoint T Φ.sites →
    v ≤ Nat.card κ → 0 ≤ ε → Fintype.card α * ε = v → 2 * E * ε ≤ θ → (∀ a i, On Φ.sitesᶜ (A a i)) → (∀ a i, rk (A a i) = 1 - r) →
    (∀ᶠ i in F.𝒰, Apart (IntegralAtPrime W (F.p i)) (F.p i) univ (fun a => c (.inl a) i) E ∧ Apart (IntegralAtPrime W (F.p i)) (F.p i) univ (fun a => c (.inr a) i) 0) →
    θ * ε * ∑ a, exc J (redMod θ (F.limit.lim (A (.inr a)))) + v * r * (θ - 2 * E * ε) ≤ θ * ε * ∑ a, exc J (redMod θ (F.limit.lim (A (.inl a)))) +
      len (ball 0) (ball θ ⊔ univ.inf fun a => ball (θ + v) ⊔ sub (F.explicit Φ κ ε (fun i => (F.p i : ℕ) * c a i) ⊔ (F.limit.lim (A a)).pow κ)) := by
  have p : 0 < θ + v := by positivity
  obtain ⟨T⟩ := F.nonempty_atDepth p
  have le : twist v (raiseMod J) ≤ ball v := by simpa using twist_le_twist (le_refl v) (raiseMod_le_ball J)
  have le' := le.trans (ball_le_ball hv)
  obtain ⟨Y, _, S, s, t, -, y⟩ := Far.AtDepth.exists_pair T le' le' le_rfl (twist_le _ le_rfl)
  have t := t.inf (tends_ball F T hv (by linarith))
  rw [inf_of_le_left ((fibMod _).mono le)] at t
  refine ⟨S, s, fun Φ κ _ α _ ε r E c A _ d b e m l a k h => ?_⟩
  have j x i : On Φ.sites (Φ.jet κ ((F.p i : ℕ) * c x i) ε).ker := Class.relPreimage _ (Φ.on_oper (.jet (.adm _) _)) (Class.bot _)
  have _ x := HasLim.of_on Φ.finite.countable (j x)
  have u (f : α → α ⊕ α) := (tendsto_finsetSum univ fun x _ => t.exc (T.tends_red (A (f x)))).const_mul ε
  have w := (Far.AtDepth.Tends.top).exc (((tends_ball F T o.le (by linarith)).pow κ).sup
    (.finsetInf univ fun x => T.tends_red fun i => (Φ.jet κ ((F.p i : ℕ) * c x i) ε).ker ⊔ (A x i).pow κ))
  have key := le_of_tendsto_of_tendsto ((u .inr).add_const (v * r * (1 - (2 * E * ε + v) / (θ + v)))) ((u .inl).add w) <| by
    filter_upwards [T.eq, h] with i ⟨q, _, z⟩ h
    rw [← q] at h ⊢
    have := h.1.compare (κ := κ) (T.D i) Φ h.2 (by simp) (Class.inf _ (On.compl (y i).1 d.symm) ((T.D i).on_ball _)) (fun x => a (.inl x) i)
      (fun x => on_redAt (a (.inr x) i)) (fun _ => k ..) e m m b hv inf_le_right (by linarith)
    have n := le_excess_ball_sup_jet_kernels (κ := κ) (ε := ε) (s := univ) (c := (c · i)) (T.D i) Φ (by simp) (Sum.rec (h.1.1 · <| mem_univ _) (h.2.1 · <| mem_univ _) · |> fun h _ => h)
      (a · i) hv o.le z.le
    rw [zeros, ← univ_disjSum_univ, inf_disjSum, univ_disjSum_univ] at n
    exact le_of_eq_of_le (congrArg (fun x => _ + v * r * (1 - _ / x)) z.symm) (this.trans (add_le_add le_rfl n))
  have tw (X : F.K.Sub Unit) : exc (fibMod (θ + v) (twist v (raiseMod J))) (redMod (θ + v) X) = θ * exc J (redMod θ X) / (θ + v) := by
    have := raiseMod_le_ball J
    conv_rhs => rw [← fibMod_raiseMod J]
    rw [← fibMod_sub, ← fibMod_sub, excess_fibMod _ _, excess_fibMod _ _, inf_of_le_left le', inf_of_le_left this, mul_div_cancel₀ _ o.ne', ← len_twist v (raiseMod J) _]
    simp [add_comm]
  have inf (X : α ⊕ α → F.K.Sub κ) (s : Finset _) : (s.inf fun a => redMod (θ + v) (X a)) = fibMod (θ + v) (s.inf fun a => ball (θ + v) ⊔ sub (X a)) := by
    induction s using cons_induction with
    | empty => simp
    | cons a s _ ih => rw [inf_cons, inf_cons, fibMod_inf le_sup_left _, ih, sup_comm, fibMod_sup_ball _, fibMod_sub]
  simp only [tw, ← sum_div, ← mul_sum, fun x => F.limit.lim_sup_pow disjoint_compl_right (.of_forall (j x)) (.of_forall (a x))] at key
  rw [inf, ← Lax.map_pow, ball_pow, ← fibMod_sup (ball_le_ball o.le), ← (fibMod (θ + v)).map_top, excess_fibMod _ _, top_inf_eq,
    sup_of_le_left (le_sup_of_le_left (ball_le_ball (by linarith)))] at key
  field_simp at key
  unfold Far.explicit; linarith

end RankTwoForms.Mass.Discs
