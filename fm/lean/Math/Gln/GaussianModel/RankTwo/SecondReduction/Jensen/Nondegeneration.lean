import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Function

variable {K : Lin} [Tensor K] [ValuedField K] {P κ : Type} {w : Weight P} {A : P → K.Sub Unit} {S : Set Site}

variable (w A) in
def Tame (S : Set Site) (ϵ : ℝ) : Prop := ∃ (α : Type) (s : Finset α) (c : α → ℝ) (B : α → K.Sub Unit) (C : ℝ),
  (∀ Y, On S Y → |(w fun z => exc ⊤ (Y ⊔ A z)) - ∑ i ∈ s, c i * exc ⊤ (Y ⊔ B i)| ≤ ϵ) ∧
  ∀ θ L, 0 ≤ θ → Lies S L → L ∈ Set.Icc (ball θ) (ball 0) → |(w fun z => len (ball 0) (L ⊔ sub (A z))) - ∑ i ∈ s, c i * len (ball 0) (L ⊔ sub (B i))| ≤ ϵ * θ + C

def loss {ι : Type} [Finite ι] (θ : ℝ) (X C : K.Sub ι) : ℝ := exc X C - excMod θ X C

theorem bdd_loss {ι : Type} [Finite ι] {θ : ℝ} (pos : 0 < θ) (X : P → K.Sub ι) (C) : Bdd fun z => loss θ (X z) C := by
  simp only [loss, excMod_eq_excess _ _ pos]; fun_prop

theorem bdd_loss' {θ : ℝ} (pos : 0 < θ) (Y) (X : P → K.Sub Unit) : Bdd fun z => loss θ Y (X z) := by simp only [loss, excMod_eq_excess _ _ pos]; fun_prop

theorem pi_update {L : Lin} [Finite κ] [DecidableEq κ] (X : κ → L.Sub Unit) (i B) :
    Lin.Sub.pi (update X i B) = B.map (.of fun x k => if k.1 = i then x () else 0) ⊔ .pi (update X i ⊥) := by
  refine le_antisymm (fun x m => Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_map.2 ⟨fun u => x (i, u), by simpa using Lin.Sub.mem_pi.1 m i, rfl⟩,
    _, Lin.Sub.mem_pi.2 fun k => ?_, add_sub_cancel ..⟩)
    (sup_le (map_le_iff.2 fun x m => Lin.Sub.mem_pi.2 fun k => ?_) fun x m => Lin.Sub.mem_pi.2 fun k => ?_)
  · have := Lin.Sub.mem_pi.1 m k; clear m; by_cases k = i <;> simp_all [Pi.zero_def]
  · by_cases k = i <;> simp_all
  · have := Lin.Sub.mem_pi.1 m k; clear m; by_cases k = i <;> simp_all

theorem exists_loss_eq [Finite κ] [DecidableEq κ] {X : κ → K.Sub Unit} {C θ} (i : κ) (pos : 0 ≤ θ) (o : ∀ k, On S (X k)) (c : On S C) :
    ∃ Y L, On S Y ∧ Lies S L ∧ L ∈ Set.Icc (ball θ) (ball 0) ∧
      ∀ B, loss θ (.pi (update X i B)) C = loss θ (.pi (update X i ⊤)) C + len (ball 0) (L ⊔ sub B) / θ - exc ⊤ (Y ⊔ B) := by
  obtain ⟨e, D, d, eq, eq'⟩ : ∃ (e : Mat Unit (κ × Unit)) (D : _), On S D ∧ (∀ B, .pi (update X i B) = B.map e ⊔ D) ∧ ∀ B, lat (.pi (update X i B)) = (lat B).map e ⊔ lat D :=
    ⟨_, _, Class.pi _ fun k => by by_cases k = i <;> simp [*], pi_update X i, fun B => by
      simpa only [lat_pi, apply_update fun _ => lat, lat_bot] using pi_update (lat <| X ·) i (lat B)⟩
  obtain ⟨L, def_L⟩ : ∃ L, L = (lat D ⊔ (sub C ⊔ ball θ)).comap e ⊓ ball 0 := ⟨_, rfl⟩
  have mem : L ∈ Set.Icc (ball θ) (ball 0) := def_L ▸ ⟨le_inf ((ball_le_comap e θ).trans (by gcongr; order)) (ball_le_ball pos), inf_le_right⟩
  refine ⟨(D ⊔ C).comap e, L, by sites, by rw [def_L]; sites, mem, fun B => ?_⟩
  have a (B) : exc (.pi (update X i B)) C = exc D C + rk ((D ⊔ C).comap e ⊔ B) - rk ((D ⊔ C).comap e) := by
    have := congrArg rk (map_inf_comap e B (D ⊔ C))
    have a := rk_exact e B; have b := rk_exact e (B ⊓ (D ⊔ C).comap e)
    rw [inf_assoc, inf_eq_right.2 (comap_mono e bot_le)] at b
    replace : exc (B.map e) (D ⊔ C) = exc B ((D ⊔ C).comap e) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
    simp only [exc, eq, sup_assoc, sup_comm B] at this ⊢; linarith
  have b (B) : len (lat (.pi (update X i B))) (sub C ⊔ ball θ) = len (lat D) (sub C ⊔ ball θ) + len (ball 0) L - len (ball 0) (L ⊔ sub B) := by
    rw [eq', len_sup_eq _ _ _, len_map _ _ _, ← len_inf_of_le (lat_le_ball B), ← def_L, len_eq_of_le_left (lat_le_ball B) L,
      ← len_inf' _ (L ⊔ _), sup_inf_assoc_of_le _ mem.2, sup_comm L, ← lat]; ring
  simp only [loss, excMod, a, b]; simp [exc]; ring

theorem smallLosses [HasLim A] (mass : w.mass ≤ 1) (h : ∀ S : Set Site, S.Countable → ∀ ϵ > 0, Tame w A S ϵ) : w.MeanLossTendstoZero A := by
  intro N C
  let fill {n} (X : Fin N → K.Sub Unit) (y : Fin n → P) (i : Fin N) := if h : i < n then A (y ⟨i, h⟩) else X i
  suffices ∀ n ≤ N, ∀ X, Tendsto (fun θ => w.pow n fun y => loss θ (.pi (fill X y)) C) atTop (𝓝 0) by simpa [fill, loss] using this N le_rfl ⊥
  intro n le
  induction n with
  | zero => exact fun X => by simpa [loss] using (tendsto_excMod_atTop (.pi (fill X Fin.elim0)) C).const_sub (exc (.pi (fill X Fin.elim0)) C)
  | succ n ih =>
    refine fun X => tendsto_order.2 ⟨fun a l => (eventually_gt_atTop 0).mono fun θ pos => l.trans_le (Weight.nonneg _ (fun _ => sub_nonneg.2 (reducedExcess_le_excess ..)) (bdd_loss pos ..)),
      fun ϵ pos => ?_⟩
    obtain ⟨S, cS, onC⟩ := exists_on C
    obtain ⟨T, cT, -, onA⟩ := exists_common_sites ⊤ A
    obtain ⟨U, cU, onX⟩ := exists_on_family X
    obtain ⟨α, s, c, B, t, rank, length⟩ := h _ (cS.union (cT.union cU)) (ϵ / 3) (by positivity)
    replace ih (B) := ih (by omega) (update X ⟨n, le⟩ B)
    filter_upwards [(((ih ⊤).const_mul (w.mass - ∑ i ∈ s, c i)).add (tendsto_finsetSum s fun i _ => (ih (B i)).const_mul (c i))).add
      (((tendsto_id.const_div_atTop t).const_add (2 * (ϵ / 3))).const_mul (w.mass ^ n)) |>.eventually_lt_const (u := ϵ) (by
        simp; nlinarith [pow_le_one₀ w.mass_nonneg mass (n := n)]), eventually_gt_atTop 0] with θ lt θ0
    refine lt_of_le_of_lt (((w.pow_succ_apply' ..).trans_le ((w.pow n).mono (g := fun y => (w.mass - ∑ i ∈ s, c i) * loss θ (.pi (fill (update X ⟨n, le⟩ ⊤) y)) C +
      ∑ i ∈ s, c i * loss θ (.pi (fill (update X ⟨n, le⟩ (B i)) y)) C + (2 * (ϵ / 3) + t / θ)) (fun y => ?_)
      (by simp only [loss, excMod_eq_excess _ _ θ0]; fun_prop) (by simp only [loss, excMod_eq_excess _ _ θ0]; fun_prop))).trans_eq (by simp; ring)) lt
    have a (z) : fill X (Fin.snoc y z) = update (fill X y) ⟨n, le⟩ (A z) := by
      ext1 i; simp only [fill, update_apply, Fin.snoc, Fin.ext_iff]; split_ifs <;> first | rfl | omega
    have b (B) : fill (update X ⟨n, le⟩ B) y = update (fill X y) ⟨n, le⟩ B := by
      ext1 i; simp only [fill, update_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
    obtain ⟨Y, L, onY, onL, mem, eq⟩ := exists_loss_eq (S := S ∪ (T ∪ U)) (X := fill X y) ⟨n, le⟩ θ0.le
      (fun k => by unfold fill; split; exacts [On.inr (On.inl (onA _)), On.inr (On.inr (onX _))]) (On.inl onC)
    simp only [a, b]; generalize loss θ (.pi (update (fill X y) _ ⊤)) C = x at eq
    simp only [eq, Weight.map_sub, Weight.map_add, Weight.const, Weight.div_const, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_div_assoc, ← sum_div]
    linear_combination (abs_le.1 (rank Y onY)).1 + θ⁻¹ * (abs_le.1 (length θ L θ0.le onL mem)).2 + ϵ / 3 * mul_inv_cancel₀ θ0.ne'

end RankTwoForms.Integers.Jensen
