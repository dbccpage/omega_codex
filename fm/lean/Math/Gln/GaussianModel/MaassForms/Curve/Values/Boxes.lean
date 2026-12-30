import Gln.GaussianModel.MaassForms.Curve.Values.Basic

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

variable (v : C.Var)

def cost (A : Ω.Sub ι) (D : Divisor G P) (X : Ω.Sub ι) (w : ℝ) : ℝ := v.h0 A w - v.h0m {(D, X)} A w

theorem excess_sections_mark_eq_unit_mul (m : T ∈ v.frames) (a : v.dom T A) (d : v.Div D) (c : v.const X) (o : On T.sitesᶜ X) :
    exc (v.Γ T A) (T.mark D X) = T.unit * cost v A D X T.width := by
  rw [cost, mul_sub, ← v.rk_Γ m a, ← v.rk_Γ_marks ⟨by simp, by simpa, by simpa⟩ m (by simpa) a, excess_eq_rank_sub_rank_inf₂, Frame.marks, iInf_singleton,
    inf_of_le_right (mark_le T D X)]

theorem cost_h0_sub_mono (a : v.field A) (d : v.Div D) (c : v.const X) (l : w ≤ w') : cost v A D X w' - cost v A D X w ∈
    Set.Icc 0 (v.h0 A w' - v.h0 A (w' - D.mass) - (v.h0 A w - v.h0 A (w - D.mass))) := by
  obtain ⟨T, m, rfl, o, x⟩ := exists_off v.toGround w' A X
  obtain ⟨E, r, e, n⟩ := v.exists_div D (sub_nonneg.2 l)
  have m' := Ground.sub_mem m r
  have k {X : Ω.Sub ι} (x : On T.sitesᶜ X) : exc (v.Γ T A) (v.Γ T A ⊓ (T.K E).pow ι ⊔ T.mark D X) =
      exc (v.Γ T A) (T.mark D X) - exc (v.Γ (T.sub E) A) ((T.sub E).mark D X) := by
    rw [v.Γ_sub m ⟨a, o⟩ r, mark_sub x n, excess_inf_eq_of_le inf_le_right, excess_sup_eq_sub inf_le_left]
  have p := k x; have q := k (On _).bot
  rw [excess_sections_mark_eq_unit_mul v m ⟨a, o⟩ d c x, excess_sections_mark_eq_unit_mul v m' ⟨a, o⟩ d c x] at p
  rw [mark_bot, mark_bot, excess_sections_kernel_pow_of_div v m ⟨a, o⟩ d, excess_sections_kernel_pow_of_div v m' ⟨a, o⟩ d] at q
  simp only [Frame.sub_unit, Frame.sub_width, e, sub_sub_cancel, ← mul_sub] at p q
  exact ⟨nonneg_of_mul_nonneg_right (p ▸ exc_nonneg ..) T.unit_pos,
    le_of_mul_le_mul_left (p ▸ q ▸ excess_mono₃ le_rfl (sup_le_sup_left (le_mark ..) _)) T.unit_pos⟩

theorem dom_K (m : T ∈ v.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) : v.dom T' (T.K (ψ.about v.pt)) :=
  ⟨v.field_K m ψ, On.compl (T.on_K _) d.symm⟩

theorem Γ_K_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (E) : v.Γ T' (T.K E) ≤ T.K 0 ⊓ T'.K 0 := by
  simpa only [v.Γ_const m' (Ground.const_K_zero m) (On.compl (T.on_K _) d.symm), pow_unit] using v.Γ_mono T' (T.K_le E)

theorem Γ_K_follows (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) (p : 0 < ε) :
    ∀ᶠ β in thin G, ∀ᶠ y in far G P, exc (v.Γ T' (T.K (ψ.about v.pt))) (T'.mark (β.about y) (T.K (ψ.about y))) ≤ T'.unit * β.mass * ε := by
  filter_upwards [(v.tendsto_jets_Γ m' (dom_K v m d ψ)).eventually (gt_mem_nhds p), thin_mass_pos] with β h q
  rw [Frame.jets, div_div, div_lt_iff₀' (mul_pos T'.unit_pos q)] at h
  refine Tendsto.eventually_le_const h ?_
  simp only [excess_eq_rank_sub_rank_inf₂, Frame.mark, pow_unit]
  have g := Tracks.gen (l := far G P) (j := fun _ => .refl v.const) (B := kernels v.toGround) (A := kernels v.toGround v.pt)
  have := (tendsToType v.generic).tendsto_rk ((Tracks.const (v.const_Γ T' (T.K (ψ.about v.pt)))).inf
    ((g (⟨T', m'⟩, β)).sup ((g (⟨T, m⟩, ψ)).inf (.const (Ground.const_K_zero m')))))
  exact this.const_sub _

theorem excess_sections_diagonal_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (l : ψ.mass ≤ T.width) (p : 0 ≤ T'.width) {c V Δ}
    (r : T.Rules c V T' ψ Δ) : exc (v.Γ T' (T.K (ψ.about v.pt))) Δ ≤ T'.unit * (3 + T.unit * (ψ.mass * T.width + c * ∫ g, ψ g ^ 2)) := by
  have u := T'.unit_pos
  have q : 0 < (T'.width + 1)⁻¹ := by positivity
  obtain ⟨β, b, f, g⟩ := ((thin_Ioo one_pos).and ((Γ_K_follows v m m' d ψ q).and (thin_follows T ψ q))).exists
  have k := rk_le_of_far (S := v.Γ T' (T.K (ψ.about v.pt)) ⊔ T.K 0 ⊓ T'.K 0 ⊓ Δ) (r := rk (T.K (ψ.about v.pt)) + 2 * (T'.width + 1)⁻¹)
    (sup_le (v.Γ_le ..) (by simp [inf_le_of_left_le])) p b.1 (by positivity [rk_nonneg (T.K (ψ.about v.pt))]) (f.mono fun y f => by
      grw [excess_pow_le₂ (On.compl (T.on_K (ψ.about y)) d.symm), excess_sup_le₂, f, g T' d y _ fun _ => r.le_box]
      simp only [T.rk_K, Divisor.mass_about]; linarith).frequently
  have n := rk_nonneg (T.K (ψ.about v.pt)); have o := rk_le_one (T.K (ψ.about v.pt))
  grw [b.2] at k
  have e := r.exc_le
  rw [excess_eq_rank_sub_rank_inf₂, (On.indep (T.on_K 0) (T'.on_K 0) d).rk_inf, T.rk_K_of_le (by simpa using ψ.mass_nonneg.trans l), T'.rk_K_of_le (by simpa),
    Divisor.mass_zero] at e
  rw [T.rk_K_of_le (by simpa), Divisor.mass_about] at k o
  refine (excess_mono₃ le_rfl (inf_le_right (a := T.K 0 ⊓ T'.K 0))).trans ?_
  rw [exc]
  linear_combination k + e + T'.unit * o + 2 * T'.unit * mul_inv_cancel₀ (inv_pos.1 q).ne'

theorem Γ_le_box (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (b : IsBox ψ D E) (r : v.Div D) (r' : v.Div E) :
    v.Γ T' (T.K (ψ.about v.pt)) ≤ T.box T' D E := by
  obtain l | l := le_or_gt T.width ψ.mass
  · simp [T.K_eq_bot.2 (l.trans_eq (ψ.mass_about v.pt).symm), v.Γ_const m' v.const.bot (On _).bot]
  have c := Ground.const_K m r
  have k {U : Frame Ω G P} (u : U ∈ v.frames) (d : Disjoint T.sites U.sites) := (excess_box_eq_mark d (Γ_K_le v m u d _) D E).trans
    (excess_sections_mark_eq_unit_mul v u (dom_K v m d ψ) r' c (On.compl (T.on_K _) d.symm))
  rw [← excess_eq_zero₂, ← (exc_nonneg ..).ge_iff_eq', k m' d]
  refine mul_nonpos_of_nonneg_of_nonpos T'.unit_pos.le (not_lt.1 fun p => ?_)
  obtain ⟨n, big⟩ := exists_lt_nsmul p (3 + T.unit * (ψ.mass * T.width + C.bound * ∫ g, ψ g ^ 2))
  obtain ⟨U, u, e, d⟩ := v.exists_frame (max T'.width 1 + n * E.mass) T.countable
  obtain ⟨Δ, h⟩ := C.compatible m.1 u.1 d.symm ψ
  have wide {j} (l : j ≤ n) : T'.width ≤ U.width - (j • E).mass ∧ 1 ≤ U.width - (j • E).mass := by
    have := E.mass_nonneg
    grw [← max_le_iff, e, Divisor.mass_nsmul, l, add_sub_cancel_right]
  replace h {j} (i : j ≤ n) := T.sub_zero ▸ h 0 (j • E) (by simpa using ψ.mass_nonneg.trans_lt l) (by linarith [(wide i).2])
  have mem (j : ℕ) : U.sub (j • E) ∈ v.frames := Ground.sub_mem u fun y h => r' y fun z => h (by simp [z])
  let f (j : ℕ) := exc (v.Γ (U.sub (j • E)) (T.K (ψ.about v.pt))) Δ
  have step (j) (i : j ∈ Finset.range n) : U.unit * cost v (T.K (ψ.about v.pt)) E (T.K D) T'.width ≤ f j - f (j + 1) := by
    replace i := (Finset.mem_range.1 i).le
    refine (mul_le_mul_of_nonneg_left (sub_nonneg.1 (cost_h0_sub_mono v (v.field_K m ψ) r' c (wide i).1).1) U.unit_pos.le).trans ((k (mem j) d.symm).ge.trans ?_)
    simp only [f, succ_nsmul, ← U.sub_sub, v.Γ_sub (mem j) (dom_K v m d.symm ψ) r', pow_unit]
    have l := Γ_K_le v m (mem j) d.symm (ψ.about v.pt)
    generalize v.Γ (U.sub (j • E)) (T.K (ψ.about v.pt)) = S at l
    refine (excess_mono₃ le_rfl (sup_le ((inf_le_inf_right Δ l).trans ((h i).le_box b))
      (le_sup_of_le_right (inf_le_inf_right _ (l.trans inf_le_left))))).trans_eq ?_
    rw [sup_comm, excess_sup_eq_sub inf_le_left, inf_comm S Δ, excess_inf_eq_of_le le_rfl, excess_inf_eq_of_le inf_le_left]
  have s := Finset.sum_le_sum step
  rw [Finset.sum_range_sub', ← Finset.mul_sum, Finset.sum_const, Finset.card_range] at s
  exact (mul_lt_mul_of_pos_left big U.unit_pos).not_ge (s.trans ((sub_le_self _ (exc_nonneg ..)).trans
    (excess_sections_diagonal_le v m (mem 0) d.symm l.le (zero_le_one.trans (wide n.zero_le).2) (h n.zero_le))))

end Maass.Values
