import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Interpolation

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} (σ : PartialFieldEmb v.const Ω') {y : PPoint v.field Ω'} {A : Ω.Sub ι} {ε : ℝ}

theorem exists_follow (m : T ∈ v.frames) (a : v.dom T A) {R} (o : On R A) (p : 0 < ε) : ∃ η > 0, ∀ (U : Ω'.Sub Unit) (Z : Ω'.Sub ι),
    On (T.sites ∪ R)ᶜ U → Z ≤ U.pow ι → Z ≤ (σ (T.K 0)).pow ι →
      (∀ᶠ β in thin G, ∀ᶠ x in remote v, exc Z ((σ (T.K (β.about x))).pow ι ⊔ σ (v.val x A)) ≤ η * rk U * β.mass) → rk Z ≤ (rk (v.Γ T A) + 2 * ε) * rk U := by
  classical
  obtain ⟨M, c⟩ := v.dist_inf_mark_sections_le m a p
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (|M| + 1)
  refine ⟨η, q, fun U Z u l l' h => ?_⟩
  obtain ⟨β, h, c, pos, one⟩ := (h.and ((c (|M| + 1)).and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos)))).exists
  obtain ⟨x, h, d⟩ := exists_cells β h.frequently
  have inj : x.Injective := fun i j e => by_contra fun n => pos.ne' <| by
    have := d n
    simp only [e, disjoint_self] at this; simpa using congrArg mass this
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, M ≤ n * β.mass ∧ n * β.mass ≤ |M| + 1 := ⟨_, (le_abs_self _).trans ((div_le_iff₀ pos).1 (Nat.le_ceil _)), by
    grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; linarith⟩
  replace c := c ((range n).image x) (by rw [coe_image]; rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ n; exact d (mt (congrArg x) n))
    (by rw [card_image_of_injective _ inj, card_range]; exact ⟨lo, hi⟩)
  replace c := (abs_le.1 ((abs_rk_sub_le ..).trans c)).2
  have f := (v.dom_iff.1 a).1
  have k := v.const_K_zero m
  have K i := v.const_K m ((h i).1.div β)
  have V i := v.const_val (h i).1 f
  rw [inf_image, Function.comp_def] at c
  generalize e : (T.K 0).pow ι ⊓ (range n).inf (fun i => T.mark (β.about (x i)) (v.val (x i) A)) = N at c
  unfold Frame.mark at e
  have cN : v.const N := by rw [← e]; in_class
  have oN : On (T.sites ∪ R) N := by
    have oK E : On (T.sites ∪ R) (T.K E) := On.inl (T.on_K E)
    have oA x : On (T.sites ∪ R) (v.val x A) := On.inr ((v.val x).on f o)
    rw [← e]; in_class
  have near : exc Z (σ N) ≤ ∑ _ ∈ range n, η * rk U * β.mass := by
    rw [← e]; simp (disch := (intros; in_class)) only [σ.map_inf, σ.map_finsetInf, σ.map_sup, σ.map_pow]
    grw [excess_inf_le₂, excess_eq_zero₂.2 l', zero_add]
    refine (excess_mono₃ le_inf_const le_rfl).trans ((exc_finsetInf_le_sum₂ ..).trans (sum_le_sum fun i _ => ?_))
    grw [← (h i).2, ← excess_inf_right_le Z (_ ⊔ σ _) ((σ (T.K 0)).pow ι), inf_eq_left.2 l', sup_inf_assoc_of_le _ (pow_mono (K_le σ m ((h i).1.div β)))]
  have := rk_mono (le_inf inf_le_right (inf_le_left.trans l) : Z ⊓ σ N ≤ _)
  rw [rk_inf_pow (On.indep_compl (on_const σ cN oN) u), σ.rk_eq cN] at this
  rw [excess_eq_rank_sub_rank_inf₂, sum_const, card_range, nsmul_eq_mul] at near
  linarith [mul_le_mul_of_nonneg_right (add_le_add c ((mul_le_mul_of_nonneg_right hi q.le).trans small.le)) (rk_nonneg U)]

theorem excess_quotient_le_mul {R R'} {K U K' N : Ω'.Sub Unit} {Γ X Z : Ω'.Sub ι} (d : Disjoint R R') (k : On R K) (u : On R U) (k' : On R' K') (n : On R' N)
    (g : On R'ᶜ Γ) (x : On Rᶜ X) (x' : On R'ᶜ X) (z : U ⊓ K = ⊥) (l : K' ≤ N) (h : Z ≤ (U ⊓ N).pow ι ⊓ (Γ ⊔ (K' ⊔ K).pow ι)) :
    exc Z (K'.pow ι ⊔ X) ≤ exc Γ (K.pow ι ⊔ X) * exc N K' := by
  have a := Fibres.left_inf_sup_right u k x
  have left (N : Ω'.Sub Unit) : N.left ι = (N.pow ι).right Unit := by ext; simp [Unique.forall_iff]
  simp only [left, ← right_sup, ← right_inf, right_inj, z, pow_bot, bot_sup_eq] at a
  have b := sup_inf_le (Z := Γ ⊔ K.pow ι) (Z' := U.pow ι) k' (by sites) (by sites)
  have c := exc_pow_sup_inf_pow (X := (Γ ⊔ K.pow ι) ⊓ U.pow ι) (X' := X) (Q := N) (Q' := K') (by sites) (by sites) (by sites) (by sites) l
  rw [Lin.Sub.pow_inf, Lin.Sub.pow_sup] at h
  refine ((excess_mono₃ ?_ (sup_le_sup_left inf_le_left _)).trans c.le).trans ?_
  · grw [← sup_inf_assoc_of_le _ (pow_mono l), ← b, h, sup_left_comm]; exact le_of_eq (by ac_rfl)
  · rw [← excess_of_ge₂ l]
    refine mul_le_mul_of_nonneg_right ((excess_mono₃ le_rfl ?_).trans ((excess_inf_right_le _ (K.pow ι ⊔ X) _).trans ?_)) (exc_nonneg ..)
    · exact (le_inf (inf_le_right.trans le_sup_left) inf_le_left).trans a.ge
    · grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, add_zero]

variable {σ}

theorem rk_Γ_inf_point (m : T ∈ v.frames) (a : v.dom T A) (e : y.Extends σ) (ψ : Profile G) :
    rk (σ (v.Γ T A) ⊓ (y (T.K (ψ.about v.pt))).pow ι) ≤ T.unit * v.h0 A (T.width - ψ.mass) := by
  obtain w | w := le_or_gt T.width ψ.mass
  · simp [T.K_eq_bot.2 (w.trans (mass_about ψ v.pt).ge), v.h0_of_nonpos A (sub_nonpos.2 w), rk_bot]
  have u := T.unit_pos
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨f, o⟩ := v.dom_iff.1 a
  obtain ⟨R, s, c, oR⟩ := On.exists_countable o
  obtain ⟨T', m', w', d⟩ := v.exists_frame (T.width - ψ.mass) (T.countable.union c)
  have u' := T'.unit_pos
  have dT : Disjoint T.sites T'.sites := by sites
  have o' : On T'.sitesᶜ A := by sites
  obtain ⟨η, q, follow⟩ := exists_follow σ m' (v.dom_iff.2 ⟨f, o'⟩) oR (ε := ε * T'.unit / T.unit / 4) (by positivity)
  obtain ⟨ρ, r, small⟩ := exists_pos_mul_lt (half_pos p) (Nat.card ι * T.unit)
  obtain ⟨α, δ, E, δ0, ⟨pos, cell⟩, div, mE, mul⟩ := exists_mul σ (Set.toFinite {0, ψ}) (sub_pos.2 w) T.width r (thin_mass_pos.and (thin_cell f (div_pos q u')))
  replace mul := mul T m T' m' dT le_rfl w' ψ (by simp) 0 (by simp) (by rw [add_zero]; linarith [E.mass_nonneg]) y e
  rw [point_zero m' e, add_zero] at mul
  have mS := v.sub_mem m div
  have oU : On T.sites _ := on_point mS y ψ
  have rU := rk_point mS y ψ
  rw [Frame.sub_unit, Frame.sub_width, show T.width - E.mass - ψ.mass = (α.lower δ).mass by linarith, max_eq_left pos.le] at rU
  have far : ∀ᶠ x in remote v, y ((T.sub E).K (ψ.about v.pt)) ⊓ σ (T.K ((α.lower δ).about x)) = ⊥ := by
    filter_upwards [remote_inf_eq_bot mS e (ψ := ψ) (φ := α.lower δ) (by rw [Frame.sub_width]; linarith), remote_rational v, remote_disjoint v (α.lower δ) E]
      with x h r j
    rwa [T.sub_K E ((α.lower δ).about x), T.K_add j.symm, σ.map_inf (v.const_K m div) (v.const_K m (r.div _)), ← inf_assoc,
      inf_eq_left.2 (show y _ ≤ σ (T.K E) by simpa using point_le mS e ψ)] at h
  generalize y ((T.sub E).K (ψ.about v.pt)) = U at mul oU rU far
  have oK := on_point m y ψ
  have rK := rk_point m y ψ
  rw [max_eq_left (sub_pos.2 w).le] at rK
  generalize y (T.K (ψ.about v.pt)) = K at mul oK rK
  have oN := on_K σ m' v.div_zero
  have oE := on_K σ m' div
  have oΓ := on_const σ (v.const_Γ T A) (v.on_Γ T oR)
  have rE : rk (σ (T'.K E)) = T'.unit * (α.lower δ).mass := by rw [σ.rk_eq (v.const_K m' div), T'.rk_K_of_le (by linarith)]; congr 1; linarith
  have inj := mul_rank_le_excess_diagonal σ m' m dT.symm (α := α.star) (r := rk U) δ0 oN le_rfl oU (far.mono fun x h => by simp [excess_eq_rank_sub_rank_inf₂, h, rk_bot])
  rw [Frame.D_symm, inf_comm, σ.rk_eq (v.const_K_zero m'), T'.rk_K_of_le (by rw [mass_zero]; linarith), mass_zero, w', rU] at inj
  have back : exc (K ⊓ σ (T'.K E)) (U ⊓ σ (T'.K 0) ⊔ σ (T.D T' α)) ≤ T.unit * T'.unit * (ρ * (α.lower δ).mass) := by
    have := rk_sup_le (K ⊓ σ (T'.K E)) (σ (T.D T' α))
    rw [(On.indep oK oE dT).rk_inf, rK, rE] at this
    rw [exc] at mul inj ⊢; rw [sup_left_comm]; linarith
  set S := σ (v.Γ T A) ⊓ K.pow ι with eS
  have lo := excess_le_rk_inf_add_excess (S ⊓ (σ (T'.K E)).pow ι) ((U ⊓ σ (T'.K 0)).pow ι) ((σ (T.D T' α)).pow ι)
  have hi := follow U ((U ⊓ σ (T'.K 0)).pow ι ⊓ (S ⊓ (σ (T'.K E)).pow ι ⊔ (σ (T.D T' α)).pow ι)) (by sites) (inf_le_left.trans (pow_mono inf_le_left))
    (inf_le_left.trans (pow_mono inf_le_right))
  replace hi := hi <| (thin_box σ m m' dT α δ0).mono fun β b => (far.and (remote_rational v)).mono fun x ⟨z, r⟩ => by
    have c := v.const_val r f
    refine (excess_quotient_le_mul (Γ := σ (v.Γ T A)) dT (on_K σ m (r.div _)) oU (on_K σ m' (r.div β)) oN (On.compl oΓ d) (on_const σ c ((v.val x).on f o))
      (on_const σ c ((v.val x).on f o')) z (K_le σ m' (r.div β)) (inf_le_inf_left _ (sup_le_sup (inf_le_left.trans inf_le_left) (pow_mono (b x r))))).trans ?_
    rw [excess_cell σ m f r, σ.exc_apply_apply (v.const_K_zero m') (v.const_K m' (r.div β))]
    refine (mul_le_mul (cell T m o x) (T'.excess_kernel_le ..) (exc_nonneg ..) (by positivity)).trans_eq ?_
    rw [tsub_zero, mass_about, rU]; field_simp
  have err : exc (S ⊓ (σ (T'.K E)).pow ι) ((U ⊓ σ (T'.K 0)).pow ι ⊔ (σ (T.D T' α)).pow ι) ≤ Nat.card ι * (T.unit * T'.unit * (ρ * (α.lower δ).mass)) := by
    grw [show S ≤ K.pow ι from inf_le_right, ← Lin.Sub.pow_inf, ← Lin.Sub.pow_sup, excess_pow, back]
  grw [hi, err, excess_eq_rank_sub_rank_inf₂, inf_assoc S, ← Lin.Sub.pow_inf, inf_comm (σ (T'.K E)), D_inf_K σ m m' dT div (by linarith [mass_lower_le α δ]), pow_bot, inf_bot_eq,
    rk_bot, rk_inf_pow (by rw [eS]; sites), rE, rU, v.rk_Γ m' (v.dom_iff.2 ⟨f, o'⟩), w'] at lo
  have k := div_mul_cancel₀ (ε * T'.unit) u.ne'
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right small.le (mul_pos u' pos).le, congrArg (· * (α.lower δ).mass) k]) (mul_pos u' pos)

end Maass.Curve.Remainder
