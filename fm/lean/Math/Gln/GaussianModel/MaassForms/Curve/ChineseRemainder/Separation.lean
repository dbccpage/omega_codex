import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Interpolation

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {σ : PartialFieldEmb v.const Ω'} {y y' : PPoint v.field Ω'} {ψ : Profile G} {A B : Ω.Sub ι} {ε : ℝ}

theorem dist_of_away (m : T ∈ v.frames) (e : y.Extends σ) (e' : y'.Extends σ) (l : 2 * ψ.mass ≤ T.width) (h : Away ψ y ψ y') :
    dist (y (T.K (ψ.about v.pt))) (y' (T.K (ψ.about v.pt))) = 2 * T.unit * ψ.mass := by
  have := rk_meet (y := (cond · y y')) (ψ := fun _ => ψ) m (Bool.forall_bool.2 ⟨e', e⟩) (by simp [Pairwise, h, h.symm])
  simp [meet, ← inf_assoc, inf_eq_right.2 (point_le m e ψ), l] at this
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, this, rk_point m, rk_point m, max_eq_left (by linarith [ψ.mass_nonneg])]; ring

variable (G) in
theorem exists_shrinking : ∃ α : ℕ → Profile G, Antitone α ∧ (∀ n, α n 1 = 1) ∧ ∀ V ∈ 𝓝 (1 : G), ∃ n, Function.support (α n) ⊆ V := by
  obtain ⟨V, b⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose ψ one s _ using fun n => exists_profile_nhds (b.mem n)
  refine ⟨fun n => n.rec (ψ 0) fun n α => α ⊓ ψ n, antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_, fun U u => ?_⟩
  · induction n <;> simp [(one _).self_of_nhds, *]
  · obtain ⟨n, l⟩ := b.mem_iff.1 u
    exact ⟨n + 1, fun g h => l (s n ((apply_pos.2 h).trans_le (min_le_right ..)).ne')⟩

omit [IsRich Ω] in
theorem exists_sum {K Q : ℕ → Ω.Sub Unit} {h : ℝ} (k : ∀ n, v.Subbundle₃ (K n)) (t : ∀ n, v.ht (K n) ≤ h) (l : Monotone K) (q : ∀ n, v.const (Q n))
    (r : ∀ n, rk (Q n) = (1 / 2) ^ n) (l' : Antitone Q) (i : ∀ n, Indep (K n) (Q n)) : ∃ B, v.Subbundle₃ B ∧ ∀ n, K n ⊓ Q n ≤ B ∧ B ≤ K n ⊔ Q (n + 1) := by
  have b n := Class.inf _ (k n) (v.const_iff.1 (q n)).1
  have s n : v.ht ((range n).sup fun n => K n ⊓ Q n) ≤ (∑ n ∈ range n, (1 / 2) ^ n) * h := by
    induction n with
    | zero => simp [(v.const_iff.1 (Class.bot _)).2]
    | succ n ih =>
      have c := v.Subbundle₃.finsetSup (s := range n) fun n _ => b n
      have e := v.ht_inf_pow (k n) (q n) (i n)
      rw [pow_unit, r] at e
      rw [sum_range_succ]; nth_rw 1 [range_add_one]; rw [sup_insert]
      linarith [v.ht_sup_inf (b n) c, v.ht_nonneg (Class.inf _ (b n) c), mul_le_mul_of_nonneg_left (t n) (r n ▸ rk_nonneg (Q n))]
  refine ⟨_, ((v.isClosed_ht_le (2 * h)).mem_of_tendsto ((tendsto_finsetSup fun n => K n ⊓ Q n).comp tendsto_finset_range) (.of_forall fun n =>
    ⟨Class.finsetSup _ fun n _ => b n, (s n).trans (mul_le_mul_of_nonneg_right (sum_geometric_two_le n) ((v.ht_nonneg (k 0)).trans (t 0)))⟩)).1,
    fun n => ⟨le_iSup (fun n => K n ⊓ Q n) n, iSup_le fun j => ?_⟩⟩
  exact (le_or_gt j n).elim (fun c => inf_le_left.trans (le_sup_of_le_left (l c))) fun c => inf_le_right.trans (le_sup_of_le_right (l' c))

variable (v) in
theorem exists_separating : ∃ B : Ω.Sub Unit, v.Subbundle₃ B ∧ ∀ V ∈ 𝓝 (1 : G), ∃ ψ : Profile G, Function.support ψ ⊆ V ∧ ∃ δ > 0,
    ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω') (y y' : PPoint v.field Ω'), y.Extends σ → y'.Extends σ → Away ψ y ψ y' → δ ≤ dist (y B) (y' B) := by
  obtain ⟨α, l, one, small⟩ := exists_shrinking G
  choose! f c _ le half using fun Q (q : v.const (Q : Ω.Sub Unit)) =>
    v.rich.exists_between (t := rk Q / 2) (Class.bot _) q bot_le (by rw [rk_bot]; linarith [rk_nonneg Q]) (by simp)
  obtain ⟨Q, zero, succ⟩ : ∃ Q : ℕ → Ω.Sub Unit, Q 0 = ⊤ ∧ ∀ n, Q (n + 1) = f (Q n) := ⟨fun n => n.rec ⊤ fun _ => f, rfl, fun _ => rfl⟩
  have q n : v.const (Q n) := by induction n <;> simp [*]
  have r n : rk (Q n) = (1 / 2) ^ n := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [succ, half _ (q n), ih]; ring
  have l' := antitone_nat_of_succ_le fun n => (succ n).trans_le (le _ (q n))
  obtain ⟨R, k, o⟩ := exists_on_family Q
  obtain ⟨T, m, w, d⟩ := v.exists_frame (2 * (α 0).mass) k
  have u := T.unit_pos
  have w0 : 0 ≤ T.width := by simp [w]
  have i n j := On.indep (T.on_K ((α n).about v.pt)) (o j) d
  obtain ⟨B, b, h⟩ := exists_sum (h := T.unit * ((α 0).mass * T.width + C.bound * ∫ g, α 0 g ^ 2)) (fun n => v.subbundle_kernel m (α n))
    (fun n => (v.ht_K_le m w0 _).trans (by
      have := C.bound_nonneg
      gcongr T.unit * (?_ * _ + _ * ?_)
      · exact mass_mono (l n.zero_le)
      · exact MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (by simpa [sq, weigh] using ((α 0).weigh (α 0) 1).integrable)
          (.of_forall fun g => pow_le_pow_left₀ (by simp) (le_def.1 (l n.zero_le) g) 2)))
    (fun _ _ h => T.K_anti (about_mono (l h) _)) q r l' fun n => i n n
  refine ⟨B, b, fun V n => ?_⟩
  obtain ⟨n, s⟩ := small V n
  have pos := mass_pos.2 (show α n ≠ 0 from fun z => by simpa [z] using one n)
  refine ⟨_, s, T.unit * (α n).mass * (1 / 2) ^ (n + 1), by positivity, fun {Ω' _} σ y y' e e' a => ?_⟩
  have K := v.field_K m (α n)
  have lo := y.mono (Class.inf _ K (v.const_le (q _))) (v.mem_field_of_bdl b) (h n).1
  have hi := y'.mono (v.mem_field_of_bdl b) (Class.sup _ K (v.const_le (q _))) (h n).2
  rw [y.map_inf_of_indep K (v.const_le (q _)) (i ..), e.eq (q _)] at lo
  rw [y'.map_sup_of_indep K (v.const_le (q _)) (i ..), e'.eq (q _)] at hi
  have I (y : PPoint v.field Ω') j := On.indep (on_point m y (α n)) (on_const σ (q j) (o j)) d
  have L := σ.mono (q _) (q _) (l' n.le_succ)
  have x := exc_pow_sup_inf_pow (I y n) (I y _) (I y' n) (I y' _) L
  have z := dist_of_away m e e' (by grw [w, mass_mono (l n.zero_le)]) a
  rw [dist_eq_two_mul_excess, rk_point m, rk_point m, add_sub_cancel_right, mul_assoc, mul_right_inj' two_ne_zero] at z
  simp only [pow_unit, z, σ.rk_eq (q _), r] at x
  refine le_trans (le_of_eq (by rw [x, Nat.succ_eq_add_one]; ring) |>.trans (le_refl (exc (σ (Q n.succ) ⊔ y (T.K ((α n).about v.pt)) ⊓ σ (Q n))
    (σ (Q n.succ) ⊔ y' (T.K ((α n).about v.pt)) ⊓ σ (Q n))))) ?_
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add, ← excess_le_dist₂, ← excess_inf_right_le (y B) _ (σ (Q n))]
  exact excess_mono₃ (le_inf lo inf_le_right) (by grw [hi, sup_comm, sup_inf_assoc_of_le _ L])

theorem thin_point (b : v.field B) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ B → ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω')
    (y : PPoint v.field Ω'), y.Extends σ → exc (σ (v.Γ T B)) ((y (T.K (α.about v.pt))).pow ι ⊔ y B) ≤ ε * α.mass * T.unit := by
  filter_upwards [thin_cell b p] with α h T m o Ω' _ σ y e
  have k := v.field_K m α
  grw [← h T m o v.pt, v.val_pt b, sup_comm, ← y.map_sup_pow b k (On.indep_compl (T.on_K _) o).symm, ← e.eq (v.const_Γ T B), sup_comm]
  exact y.exc_value_le₂ (v.const_le (v.const_Γ T B)) (Class.sup _ (Class.pow _ k) b)

theorem card_special (a : v.field A) (b : v.field B) (p : 0 < ε) : ∀ᶠ α in thin G, ∃ N, ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω')
    (y : Fin N → PPoint v.field Ω'), (∀ k, (y k).Extends σ) → (Pairwise fun a b => Away α (y a) α (y b)) → ∃ k, exc A B - ε < exc (y k A) (y k B) := by
  have q : 0 < ε / 8 := by positivity
  obtain ⟨A', a', dA⟩ := v.exists_subbundle_dist_lt₃ a q
  obtain ⟨B', b', dB⟩ := v.exists_subbundle_dist_lt₃ b q
  have fA := v.mem_field_of_bdl a'
  have fB := v.mem_field_of_bdl b'
  filter_upwards [thin_point fA q, thin_point fB q, thin_mass_pos] with α hA hB pos
  obtain ⟨N, big⟩ := exists_nat_gt ((v.ht A' + v.ht B') / (α.mass * (ε / 8)))
  rw [div_lt_iff₀ (by positivity)] at big
  obtain ⟨R, c, oA, oB⟩ := Site.exists_large ((eventually_on A').and (eventually_on B'))
  obtain ⟨T, m, w, d⟩ := v.exists_frame (N * α.mass) c
  replace oA := On.compl oA d
  replace oB := On.compl oB d
  refine ⟨N, fun {Ω' _} σ y e h => ?_⟩
  by_contra! n
  have z : meet σ y (fun _ => α) univ T = ⊥ := by simpa [w] using rk_meet m e h
  have H := rk_inf_pow_le (S := σ (v.Γ T A') ⊔ σ (v.Γ T B')) (r := rk (A' ⊔ B') - ε / 2) (ε := ε / 4 * α.mass * T.unit) (fun k => on_point m (y k) α)
    (fun k => ⟨y k A' ⊔ y k B', Class.sup _ ((y k).on fA oA) ((y k).on fB oB), by
      have := n k
      rw [exc, exc, (y k).rk_eq b] at this
      linarith [abs_le.1 ((abs_rk_sub_le ..).trans (dist_sup_sup A B A' B')) |>.2, (y k).dist_le a fA, (y k).dist_le b fB,
        abs_le.1 ((abs_rk_sub_le ..).trans (dist_sup_sup (y k A) (y k B) (y k A') (y k B'))) |>.1], by
      grw [sup_sup_distrib_left, excess_sup_sup, hA T m oA σ _ (e k), hB T m oB σ _ (e k)]; linarith⟩) univ (on_K σ m v.div_zero) z
  have S := Class.sup _ (v.const_Γ T A') (v.const_Γ T B')
  have k := v.const_K_zero m
  have w0 : 0 ≤ T.width := by rw [w]; positivity
  rw [← σ.map_sup (v.const_Γ ..) (v.const_Γ ..), ← σ.map_pow k, inf_eq_left.2 (σ.mono S (Class.pow _ k) (sup_le (v.Γ_le ..) (v.Γ_le ..))), σ.rk_eq S, σ.rk_eq k,
    T.rk_K_of_le (by simpa), mass_zero, card_univ, Fintype.card_fin] at H
  have s := rk_sup_add_inf (v.Γ T A') (v.Γ T B')
  have tA := v.dom_iff.2 ⟨fA, oA⟩
  have tB := v.dom_iff.2 ⟨fB, oB⟩
  rw [← v.Γ_inf m tA tB, v.rk_Γ m tA, v.rk_Γ m tB, v.rk_Γ m (Class.inf _ tA tB)] at s
  have i := v.h0_le_add (Class.inf _ fA fB) w0
  rw [v.h0_of_nonpos _ le_rfl] at i
  have : T.width * (rk (A' ⊔ B') - ε / 4) < v.h0 A' T.width + v.h0 B' T.width - v.h0 (A' ⊓ B') T.width := by
    linarith [v.le_ht a' T.width, v.le_ht b' T.width, congrArg (T.width * ·) (rk_sup_add_inf A' B'), congrArg (ε * ·) w, mul_nonneg w0 p.le]
  linarith [mul_lt_mul_of_pos_left this T.unit_pos, congrArg (ε * T.unit * ·) w]

end Maass.Curve.Remainder
