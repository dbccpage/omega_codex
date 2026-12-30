import Gln.GaussianModel.RankTwo.Points.Grid.Filling.RowColumnToRectangle
import Gln.GaussianModel.RankTwo.Points.Grid.Filling.Multiples
import Gln.GaussianModel.RankTwo.Points.Grid.RandomGrids
import Gln.GaussianModel.RankTwo.Points.Grid.Action.Main

noncomputable section
namespace RankTwoForms

theorem Weight.sequence_comp {P : Type*} [Inhabited P] (w : Weight P) [w.IsMean] {k} {e : Fin k → ℕ} (h : StrictMono e) (f) :
    (w.sequence fun z => f fun j => z (e j)) = w.pow k f := by
  induction k with
  | zero => simp [Subsingleton.elim (fun j : Fin 0 => (_ : P)) Fin.elim0]
  | succ k ih =>
    have lt (j : Fin k) := h j.castSucc_lt_last
    rw [pow_succ_apply', ← ih (h.comp Fin.strictMono_castSucc)]
    refine (w.sequence_apply (n := e (.last k) + 1) fun z => f fun j => z ⟨e j, Nat.lt_succ_of_le (h.monotone j.le_last)⟩).trans <|
      .trans ?_ (w.sequence_apply fun z => w fun a => f (Fin.snoc (fun j => z ⟨_, lt j⟩) a)).symm
    rw [pow_succ_apply']; congr! 5 with z a
    funext j; cases j using Fin.lastCases <;> simp [Fin.snoc, lt]

namespace Points.Grid
open GaussianFoundations Maass Planes Filter Component ValuedField Finset

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ Λ' : Levels W} {M n k k' : ℕ}
  {A : F.Pt → F.K.Sub Unit} {V V' : Samp F.K F.Pt} {a b η t κ ρ ρ' : ℝ}

theorem drawMean_comp {e : Fin k → Fin n} {e' : Fin k' → Fin n} (h : StrictMono e) (h' : StrictMono e') (f : _ → _ → _ → ℝ) :
    (drawMean F fun ω => f ω.1.1 (ω.rows n <| e ·) (ω.cols n <| e' ·)) = F.lattice fun l => F.slope.pow k fun y => F.slope.pow k' (f l y) := by
  simp [drawMean, Draw.rows, Draw.cols, ← F.slope.sequence_comp (Fin.val_strictMono.comp h), ← F.slope.sequence_comp (Fin.val_strictMono.comp h')]

theorem eventually_on (A : F.Pt → F.K.Sub Unit) [HasLim A] : ∀ᶠ Λ in fresh W, ∀ z, On Λ.sitesᶜ (A z) := by
  obtain ⟨S, c, -, o⟩ := exists_common_sites ⊤ A
  filter_upwards [eventually_disjoint c] with Λ d; sites

theorem eventually_isCopy (A : F.Pt → F.K.Sub Unit) [HasLim A] :
    ∀ᶠ g in freshPerms ∅, IsCopy F (levels W) (sampledSystem₂ ⊤ A) ⊤ fun z => perm g⁻¹ (A z) := (eventually_map.1 (eventually_on A)).mono fun g h =>
  ⟨inferInstance, by simp, fun z => by have : On (g '' (levels W).sites)ᶜ (A z) := h z; simpa [on_perm, Equiv.image_eq_preimage_symm] using this,
    by simp, by simpa using sampled_perm g⁻¹ ⊤ A⟩

theorem fibreRank_eq (g l v) (s : Finset (Fin n)) (y : Fin n → F.I → ℕ) (A : Fin n → F.K.Sub Unit) :
    fibreRank F Λ M n l v ⊤ (y <| s.orderEmbOfFin rfl ·) (perm g⁻¹ <| A <| s.orderEmbOfFin rfl ·) =
      M * exc (red (polys F (Λ.move g) l (v / M))) (s.inf fun k => red (zeros F (Λ.move g) l (y k ·) n) ⊔ red (A k)) := by
  conv_rhs => rw [← s.map_orderEmbOfFin_univ rfl, inf_map]
  rw [fibreRank, ← (perm g).excess_hom_eq]; simp [Function.comp_def]

theorem FillsRows.eventually [HasLim A] (h : FillsRows F (levels W) (sampledSystem₂ ⊤ A) a η) (p : 0 ≤ η) : ∀ᶠ Λ in fresh W, ∀ᶠ (M : ℕ) (n : ℕ) in atTop,
    ∀ ⦃Λ'⦄ (E : Model F Λ Λ' M n) (s : Finset (Fin n)) (c), #s * (M / n : ℝ) ≤ a → (#s * (M / n) - η) * F.w (sampledSystem₂ ⊤ A).rank ≤
      M * drawMean F fun ω => E.fst.fill (η / M) (ω.rows n · ·.1) s fun r => A (ω.pt n r c) := by
  refine eventually_map.2 <| (eventually_isCopy A).mono fun g k => (h k).mono fun M h => h.mono fun n h _ E s c l => ?_
  rw [← mul_div_assoc] at l ⊢; refine (h _ ((div_le_iff₀ E.card_pos).1 l)).trans_eq ?_
  simp only [← Weight.const_mul, Rep.fill, E.polys_fst (div_nonneg p M.cast_nonneg), fun y : F.I → ℕ => E.zeros_fst (y ·) n, map_natCast, ← fibreRank_eq]
  exact (drawMean_comp (s.orderEmbOfFin rfl).strictMono (Subsingleton.strictMono fun _ : Fin 1 => c) fun l y x =>
    fibreRank F _ M n _ η ⊤ y fun r => perm g⁻¹ (A (F.point l (y r) (x 0)))).symm

theorem FillsColumns.eventually [HasLim A] (h : FillsColumns F (levels W) (sampledSystem₂ ⊤ A) a η) (p : 0 ≤ η) : ∀ᶠ Λ' in fresh W, ∀ᶠ (M : ℕ) (n : ℕ) in atTop,
    ∀ ⦃Λ⦄ (E : Model F Λ Λ' M n) (s : Finset (Fin n)) (r), #s * (M / n : ℝ) ≤ a → (#s * (M / n) - η) * F.w (sampledSystem₂ ⊤ A).rank ≤
      M * drawMean F fun ω => E.snd.fill (η / M) (ω.cols n · ·.1) s fun c => A (ω.pt n r c) := by
  refine eventually_map.2 <| (eventually_isCopy A).mono fun g k => (h k).mono fun M h => h.mono fun n h _ E s r l => ?_
  rw [← mul_div_assoc] at l ⊢; refine (h _ ((div_le_iff₀ E.card_pos).1 l)).trans_eq ?_
  simp only [← Weight.const_mul, Rep.fill, E.polys_snd (div_nonneg p M.cast_nonneg), fun y : F.I → ℕ => E.zeros_snd (y ·) n, map_natCast, ← fibreRank_eq]
  exact (drawMean_comp (Subsingleton.strictMono fun _ : Fin 1 => r) (s.orderEmbOfFin rfl).strictMono fun l y x =>
    fibreRank F _ M n _ η ⊤ x fun c => perm g⁻¹ (A (F.point l (y 0) (x c)))).symm

theorem Model.mean_le [HasLim A] (E : Model F Λ Λ' M n) {f g : Draw F → ℝ} {s : Finset (Fin n)} {r c : Fin n → Fin n}
    (h : (#s * (M / n) - η) * F.w (sampledSystem₂ ⊤ A).rank ≤ M * drawMean F g) (b : Bdd f) (b' : Bdd g)
    (l : ∀ᶠ ω in (drawMean F).ae, f ω ≤ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ k ∈ s, exc ⊤ (A (ω.pt n (r k) (c k))) - g ω)) :
    M / n / ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * drawMean F f ≤ η * F.w (sampledSystem₂ ⊤ A).rank := by
  have := E.card_pos
  have e (r c) : (drawMean F fun ω => exc ⊤ (A (ω.pt n r c))) = F.w (sampledSystem₂ ⊤ A).rank := by simpa only [Samp.rank_sampledSystem] using drawMean_pt F r c (sampledSystem₂ ⊤ A).rank
  grw [(drawMean F).mono_ae l]
  simp only [Weight.const_mul, Weight.map_sub, Weight.map_sum, e, sum_const, nsmul_eq_mul]
  calc _ = #s * (M / n) * F.w (sampledSystem₂ ⊤ A).rank - M * drawMean F g := by field_simp
    _ ≤ _ := by linarith

variable [HasModels F]

theorem FillsColumns.fillsRow (h : FillsColumns F (levels W) V a η) (p : 0 < η) (l : η < t) : F.grids.FillsRow V a t η := by
  rintro A _ rfl; refine eventually_grid.2 ?_
  filter_upwards [eventually_on A] with Λ o
  filter_upwards [eventually_on A, h.eventually p.le] with Λ' o' h
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop η] with M h big
  have m := p.trans_le big
  filter_upwards [h, tendsto_inv_atTop_nhds_zero_nat.eventually_le_const (div_pos p m)] with n h fine E r s mass
  refine E.mean_le (r := fun _ => r) (c := id) (h E s r mass) (.exc ..) (.exc ..) (E.ae_plot.mono fun ω ⟨P, e⟩ => ?_)
  have := E.disjoint; have := E.fst.on_polys
  simp only [e]
  exact E.exc_leadValues_le_inv_mul P E.snd s (fun _ => r) id (z := (ω.cols n · ·.1)) (A := fun c => A (ω.pt n r c)) (by sites) (div_pos p m).le
    (by rwa [div_mul_cancel₀ _ m.ne']) (E.a.le_fill_one E.fst (ω.rows n r ·.1) ((div_le_one m).2 big) fine) (by sites)
    (ValuedField.red.on (On.mono (E.fst.on_zeros ..) (by sites))) rfl fun _ => rfl

theorem FillsRows.fillsRow (h : FillsRows F (levels W) V a η) (p : 0 < η) (l : η < t) : F.grids.swap.FillsRow V a t η := by
  rintro A _ rfl; refine eventually_map.2 (eventually_grid.2 ?_)
  filter_upwards [eventually_on A, h.eventually p.le] with Λ o h
  filter_upwards [eventually_on A] with Λ' o'
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop η] with M h big
  have m := p.trans_le big
  filter_upwards [h, tendsto_inv_atTop_nhds_zero_nat.eventually_le_const (div_pos p m)] with n h fine E c s mass
  refine E.mean_le (c := fun _ => c) (r := id) (h E s c mass) (.exc ..) (.exc ..) (E.ae_plot.mono fun ω ⟨P, e⟩ => ?_)
  have := E.disjoint; have := E.snd.on_polys
  simp only [Cone.swap, e]
  exact E.exc_leadValues_le_inv_mul P E.fst s id (fun _ => c) (z := (ω.rows n · ·.1)) (A := fun r => A (ω.pt n r c)) (by sites) (div_pos p m).le
    (by rwa [div_mul_cancel₀ _ m.ne']) (E.b.le_fill_one E.snd (ω.cols n c ·.1) ((div_le_one m).2 big) fine) (by sites)
    (ValuedField.red.on (On.mono (E.snd.on_zeros ..) (by sites))) (inf_comm ..) fun _ => sup_comm ..

variable (V) in
structure IsWhole : Prop where
  size : V.size = 1
  rank (z) : V.rank z = F.w V.rank

theorem fills_mul (v : IsWhole V) (v' : IsWhole V') (p : 0 < κ) (l : 2 * κ < 1) (h : FillsRows F (levels W) V a (κ ^ 2))
    (h' : FillsColumns F (levels W) V' b (κ ^ 2))
    (near : (F.lattice fun l => F.slope fun y => F.slope fun x => F.slope fun x' =>
      dist (red (V.kernel (F.point l y x))) (red (V.kernel (F.point l y x')))) ≤ κ * F.w V.rank)
    (near' : (F.lattice fun l => F.slope fun y => F.slope fun y' => F.slope fun x =>
      dist (red (V'.kernel (F.point l y x))) (red (V'.kernel (F.point l y' x)))) ≤ κ * F.w V'.rank) : F.grids.Fills (V * V') a b (6 * κ) := by
  have copy {V : Samp F.K F.Pt} (v : IsWhole V) {S : Set Site} (c : S.Countable) : ∃ (A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ (∀ z, On T (A z)) ∧
      sampledSystem₂ ⊤ A = V ∧ (∀ z, exc ⊤ (A z) = F.w V.rank) ∧ ∀ z z', dist (red (V.kernel z)) (red (V.kernel z')) = dist (red (A z)) (red (A z')) := by
    obtain ⟨N, A, T, t, d, -, o, -, rfl⟩ := V.exists_off c; have := HasLim.of_on t o
    obtain rfl : N = ⊤ := top_unique (excess_eq_zero₂.1 (by simp [exc, by simpa using v.size]))
    obtain ⟨g, -, e⟩ := Samp.exists_perm ⊤ A
    exact ⟨A, T, t, d, o, rfl, fun z => by simpa using v.rank z, by simp [e]⟩
  obtain ⟨A, S, c, -, o, e, r, d⟩ := copy v Set.countable_empty
  obtain ⟨A', S', c', apart, o', e', r', d'⟩ := copy v' c
  have := HasLim.of_on c o; have := HasLim.of_on c' o'
  have rank : F.w (V * V').rank = F.w V.rank * F.w V'.rank := by simp [Samp.rank_mul', v.rank]
  have h := (e ▸ h).eventually (sq_nonneg κ); have h' := (e' ▸ h').eventually (sq_nonneg κ)
  have eq := sampled_mul_of_disjoint (N := ⊤) (N' := ⊤) apart (by simp) o (by simp) o'
  simp only [e, e', d, d', top_inf_eq] at h h' eq near near'
  rw [eq, Grids.fills_samp_iff, ← eq, rank]
  have z := F.w.nonneg (f := V.rank) (by simp); have z' := F.w.nonneg (f := V'.rank) (by simp)
  generalize F.w V.rank = ρ, F.w V'.rank = ρ' at *
  have row {n} (r c₀ c : Fin n) (l : c₀ ≤ c) : (drawMean F fun ω => exc (red (A (ω.pt n r c))) (red (A (ω.pt n r c₀)))) ≤ κ * ρ := by
    rcases l.eq_or_lt with rfl | l; · simp; positivity
    exact ((drawMean F).mono (fun _ => (excess_le_dist₂ ..).trans_eq (dist_comm ..)) (.exc ..) (.dist ..)).trans <|
      (drawMean_comp (e' := ![c₀, c]) (Subsingleton.strictMono fun _ : Fin 1 => r) (by simpa) fun l y x =>
        dist (red (A (F.point l (y 0) (x 0)))) (red (A (F.point l (y 0) (x 1))))).trans_le near
  have col {n} (r₀ r c : Fin n) (l : r₀ ≤ r) : (drawMean F fun ω => exc (red (A' (ω.pt n r c))) (red (A' (ω.pt n r₀ c)))) ≤ κ * ρ' := by
    rcases l.eq_or_lt with rfl | l; · simp; positivity
    exact ((drawMean F).mono (fun _ => (excess_le_dist₂ ..).trans_eq (dist_comm ..)) (.exc ..) (.dist ..)).trans <|
      (drawMean_comp (e := ![r₀, r]) (by simpa) (Subsingleton.strictMono fun _ : Fin 1 => c) fun l y x =>
        dist (red (A' (F.point l (y 0) (x 0)))) (red (A' (F.point l (y 1) (x 0))))).trans_le near'
  refine eventually_grid.2 ?_
  filter_upwards [eventually_disjoint (c.union c'), h] with Λ off h
  filter_upwards [eventually_disjoint (c.union c'), h'] with Λ' off' h'
  filter_upwards [h, h'] with M h h'
  filter_upwards [h, h', (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).eventually_le_const p] with n h h' fine E s t ms mt
  rcases s.eq_empty_or_nonempty with rfl | ns; · simp [lenAt]
  rcases t.eq_empty_or_nonempty with rfl | nt; · simp [lenAt]
  have good := (ae_good F n).mono fun _ g => g.eventually
  have x := E.a.le_mean_fill E.fst (y := fun ω : Draw F => (ω.rows n · ·.1)) (A := fun ω r => A (ω.pt n r (t.min' nt)))
    (good.mono fun _ g => g.mono fun _ h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ => h.comp Sum.inl_injective) (by sites) (fun _ _ => r _) z p (by linarith)
    fine ms (h E s _)
  have y := E.b.le_mean_fill E.snd (y := fun ω : Draw F => (ω.cols n · ·.1)) (A := fun ω c => A' (ω.pt n (s.min' ns) c))
    (good.mono fun _ g => g.mono fun _ h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ => h.comp Sum.inr_injective) (by sites) (fun _ _ => r' _) z' p (by linarith)
    fine mt (h' E t _)
  have main : (drawMean F fun ω => (E.fst.fill (κ / M) (ω.rows n · ·.1) s fun r => A (ω.pt n r (t.min' nt))) * (#t * ((n : ℝ)⁻¹ * ρ')) +
        #s * ((n : ℝ)⁻¹ * ρ) * E.snd.fill (κ / M) (ω.cols n · ·.1) t fun c => A' (ω.pt n (s.min' ns) c)) ≤ drawMean F fun ω =>
      lenAt (s ×ˢ t) 1 (lat ⊤) (fun k => (E.cone ω).ker k.1 k.2 ⊔ (A (ω.pt n k.1 k.2) ⊔ A' (ω.pt n k.1 k.2))) + ∑ k ∈ s ×ˢ t, (n : ℝ)⁻¹ ^ 2 *
        ((1 + 2 * κ) * ρ * ρ' + ρ * exc (red (A' (ω.pt n k.1 k.2))) (red (A' (ω.pt n (s.min' ns) k.2))) +
          ρ' * exc (red (A (ω.pt n k.1 k.2))) (red (A (ω.pt n k.1 (t.min' nt))))) := by
    refine (drawMean F).mono_ae (E.ae_plot.mono fun ω ⟨P, e⟩ => ?_) (by unfold Rep.fill; fun_prop)
    rw [e]
    exact E.fill_le_lenAt P (T := S) (A := fun r c => A (ω.pt n r c)) (A' := fun r c => A' (ω.pt n r c)) (by sites) (by sites) (fun _ _ => r _) (fun _ _ => r' _) p l ..
  simp only [Weight.map_add, Weight.const_mul, Weight.mul_const, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq, top_inf_eq] at main ⊢
  grw [← x, ← y, sum_le_card_nsmul (n := (n : ℝ)⁻¹ ^ 2 * (1 + 4 * κ) * ρ * ρ')] at main
  · simp only [card_product, nsmul_eq_mul, Nat.cast_mul] at main; linear_combination main
  · intro k m; rw [mem_product] at m
    grw [row _ _ _ (t.min'_le _ m.2), col _ _ _ (s.min'_le _ m.1)]; apply le_of_eq; ring

end Points.Grid
end RankTwoForms
