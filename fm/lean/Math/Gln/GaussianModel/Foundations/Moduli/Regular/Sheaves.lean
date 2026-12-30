import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Zeros.Crossings.TriangleRule

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Filter Topology Set MeasureTheory Rules GaussianFoundations.Flow GaussianFoundations.Cross

variable {L : Lin} [World L] {w ε : ℝ}

section
variable {Z : Flow} {C : Square L Z} [C.Wide] {φ : Z → ℝ}

theorem width_mul_excess_K_van (F : Rules.Factor C) (p : IsProfile φ) {J} (l : mass φ + C.degree J ≤ F.width) : F.width * exc (F.K φ) (F.van J) = C.degree J := by
  have := F.rk_van_K J p le_rfl
  rw [F.T_width, inf_top_eq, inf_comm] at this
  rw [excess_eq_rank_sub_rank_inf₂, mul_sub, this, F.rk_K p, max_eq_left, max_eq_left] <;> linarith [C.degree_nonneg J]

theorem eventually_h0_le (f : C.Fin φ) (J) (hε : 0 < ε) :
    ∀ᶠ F in wide C, F.width * h0 (F.K (Z.adj φ) ⊓ F.van J) (F.K (Z.adj φ)) (mass φ) ≤ ε := by
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt (half_pos hε) (C.degree J)
  filter_upwards [(tendsto_h1_adj f (lt_add_of_pos_right _ p)).eventually_le_const (half_pos hε), wide_gt (comass φ + C.degree J)] with F h big
  have d := C.degree_nonneg J; have pos := F.width_pos
  have b := F.bundle_kernel_of_finite f.adj
  have s : IsSubbundlePair (F.K (Z.adj φ) ⊓ F.van J) (F.K (Z.adj φ)) := ⟨by member, b, inf_le_left⟩
  have e₁ := F.ht_K_T f.adj (w := F.width) (by rw [mass_adj]; linarith) le_rfl
  have e₂ := F.ht_K_T f.adj (w := F.width - C.degree J) (by rw [mass_adj]; linarith) (by linarith)
  have e₃ := width_mul_excess_K_van F f.profile.adj (J := J) (by rw [mass_adj]; linarith)
  rw [← (F.ht_van_K J f.adj.1 le_rfl (by member)).2] at e₂
  rw [F.T_width, inf_top_eq, comass_adj] at e₁ e₂
  rw [inf_comm] at e₂; rw [excess_eq_rank_sub_rank_inf₂] at e₃
  grw [h0_mono s (le_add_of_nonneg_right p.le), eq_add_of_sub_eq (h0_sub_h1 ..), h1_quot_le (isSubbundlePair_bot s.1) s]
  linear_combination e₂ - e₁ + (mass φ + η) * e₃ + h + l.le

theorem tendsto_h0_sub (f : C.Fin φ) (J) (m : mass φ < w) :
    Tendsto (fun F => F.width * (h0 ⊥ (F.K (Z.adj φ)) w - h0 ⊥ (F.K (Z.adj φ) ⊓ F.van J) w)) (wide C) (𝓝 (C.degree J * (w - mass φ))) := by
  have t := tendsto_gap f m
  have := ((t.sub (t.comp (tendsto_atTop_add_const_right _ (-C.degree J) tendsto_id))).comp (tendsto_width (C := C))).add_const (C.degree J * (w - mass φ))
  rw [sub_self, zero_add] at this
  refine this.congr fun F => ?_
  have e := F.h0_van_K J f.adj.1 le_rfl w
  rw [F.T_width, inf_top_eq, inf_comm] at e
  rw [mul_sub F.width, e, F.h0_K f.adj.1, Square.V_adj f.1, Square.V_adj f.1]
  simp only [Function.comp, gap, id, ← sub_eq_add_neg]; ring

end

variable [Sheaves L] [Places L] {I K X Y : L.Sheaf Unit}

theorem mul_eq_inf (a : Sheaf.Apart I Y) (h : ∀ v, share Y v = sheafCorank Y) : I * Y = I ⊓ Y := by
  refine eq_of_le (mul_le_inf ..) (by simp [sat_mul a]) ?_
  have t v b : tail Y v b = sheafCorank Y := ((tail_le_share ..).trans (h v).le).antisymm (corank_le_tail ..)
  have k : sheafCorank (I ⊔ Y) = sheafCorank I * sheafCorank Y := by simpa using sheafCorank_sup_pow a.symm
  have e₁ := integral_locLen Y; have e₂ := integral_locLen (I ⊔ Y); have e₃ := integral_locLen I
  simp only [locLen, tail_sup a, t, k, ← sub_mul, sub_self, integral_zero, integral_mul_const, hiddenPart_sup a] at e₁ e₂ e₃
  rw [e₃, sheafCorank_unit, sheafCorank_unit] at e₂
  rw [height_mul a]
  linear_combination -height_sup_add_inf I Y - e₂ + (1 - rk (sat I)) * e₁

theorem H0_inf_sup_le {S} (k : Lies S K) (x : Lies S X) (y : Lies Sᶜ Y) (h : ∀ v, share Y v = sheafCorank Y) (s : sheaf (sat (K ⊓ X)) = K ⊓ X) (u w) :
    H0 ⊥ (K ⊓ (Y ⊔ X)) w ≤ H0 ⊥ (K ⊓ X) w + (H0 (K ⊓ X) K u + exc (sat K) (sat X) * H0 ⊥ Y (w - u)) := by
  have a {I : L.Sheaf Unit} (i : Lies S I := by in_class) := Lies.apart_compl i y
  have e : K ⊓ (Y ⊔ X) = K * Y ⊔ K ⊓ X := by
    have := (a k).sup_mul (a x)
    rw [mul_eq_inf a h, mul_eq_inf a h, mul_eq_inf a h] at this
    calc K ⊓ (Y ⊔ X) = K ⊓ ((K ⊔ X) ⊓ Y ⊔ X) := by rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self]
      _ = _ := by rw [this, sup_assoc, sup_eq_right.2 (inf_le_left (a := X)), inf_comm, sup_inf_assoc_of_le _ inf_le_left, mul_eq_inf a h, inf_comm X]
  have q := H0_quotProduct_le (F' := K ⊓ X) (by in_class) k (Class.bot _) y (by rw [s]; simp) (by simp) u (w - u)
  rw [← H0_quotSmul a inf_le_left bot_le, Sheaf.smul_bot, sup_bot_eq, ← mul_def, ← mul_def, add_sub_cancel, mul_eq_inf (I := K ⊓ X) a h] at q
  rw [e]
  grw [H0_subadd bot_le (le_sup_right (b := K ⊓ X)), H0_sup, show K * Y ⊓ (K ⊓ X) = K ⊓ X ⊓ Y by rw [mul_eq_inf a h]; order, q]
  have := mul_le_of_le_one_left (H0_nonneg (inf_le_left (a := K) (b := X)) u) (rk_le_one (sat Y))
  simpa [excess_eq_rank_sub_rank_inf₂, rk_bot]

variable {c : SmoothCurve L} {G : Rules.Factor c.square} {s : L.Sheaf Unit → L.Sub Unit} {φ : line → ℝ}

structure IsSec (G : Rules.Factor c.square) (s : L.Sheaf Unit → L.Sub Unit) : Prop where
  const (Y : L.Sheaf Unit) : c.square.Const (s Y)
  on {Y : L.Sheaf Unit} {S} : G.sites ⊆ S → Lies S Y → On S (s Y)
  inf {X Y : L.Sheaf Unit} : c.C.sheavesOff c.A G.sites X → c.C.sheavesOff c.A G.sites Y → s (X ⊓ Y) = s X ⊓ s Y
  rk_eq {Y : L.Sheaf Unit} {w : ℝ} : c.C.sheavesOff c.A G.sites Y → w ≤ G.width → G.width * rk (s Y ⊓ G.T w) = H0 ⊥ Y w
  sheaf {B} : G.Off B → Bdl B → s (sheaf B) = G.Γ B

theorem IsSec.mono (h : IsSec G s) (x : c.C.sheavesOff c.A G.sites X) (y : c.C.sheavesOff c.A G.sites Y) (l : X ≤ Y) : s X ≤ s Y :=
  inf_eq_left.1 (by rw [← h.inf x y, inf_eq_left.2 l])

theorem IsSec.Γ_le (h : IsSec G s) {B} (y : c.C.sheavesOff c.A G.sites Y) (l : Sheaf.sheaf B ≤ Y) (o : G.Off B := by member) (b : Bdl B := by member) :
    G.Γ B ≤ s Y := h.sheaf o b ▸ h.mono (Constants.sheavesOff_sheaf o.1 o.2) y l

omit [Places L] in
theorem H0_of_nonpos (Y : L.Sheaf Unit) (l : w ≤ 0) : H0 ⊥ Y w = 0 := le_antisymm (by simpa [l] using H0_bot_le Y w) (H0_nonneg bot_le w)

theorem exists_isSec (l : c.IsLeg G) : ∃ s, IsSec G s := by
  obtain ⟨f, g, e⟩ := l
  have d {Y : L.Sheaf Unit} (h : c.C.sheavesOff c.A G.sites Y) : c.C.sheavesOff c.A f.factor.sites (move g⁻¹ Y) := by
    simpa [e.sites, image_image] using c.C.sheavesOff_move g⁻¹ h
  refine ⟨fun Y => perm g (f.sec (move g⁻¹ Y)), fun _ => c.C.perm g (Class.pack _ f.const (Class.reindex _ (c.σ.const_Γ ..))), fun {Y S} l y => ?_,
    fun x y => by simp [f.sec_inf (d x) (d y)], fun {Y w} y l => ?_, fun {B} o b => ?_⟩
  · rw [e.sites, image_subset_iff] at l
    exact on_perm.2 (Class.pack _ (On.mono (On.inr f.on) l) (Class.reindex _ (On.mono (c.σ.on_Γ (Lies.image y g⁻¹))
      (union_subset (subset_union_left.trans l) (by simp)))))
  · obtain p | p := le_total w 0
    · simp [G.T_of_nonpos p, H0_of_nonpos Y p]
    have := f.off_Γ (d y); have := f.off (c.σ.on_T f.k w)
    rw [e.width] at l ⊢
    rw [e.T, ← Hom.map_inf, Emb.rk_eq, ← H0_move g⁻¹, Lax.map_bot, ← c.σ.rk_inf_T (f.dom (d y)) p l, ← f.rank_place (by in_class), f.place_inf₂, f.place_left_eq_pack]; rfl
  · have : On f.factor.sitesᶜ (perm g⁻¹ B) := (on_image_perm (g := g)).1 (by simpa [image_compl_eq g.bijective, e.sites] using o.2)
    rw [move_sheaf, ← f.Γ_eq ⟨⟨Constants.regular_perm _ o.1, this⟩, Invariant.bdl_perm _ b⟩ le_rfl rfl]
    exact (e.Γ _).symm.trans (by simp)

theorem IsSec.le_rk (h : IsSec G s) (y : c.C.sheavesOff c.A G.sites Y) (f : c.square.Fin φ) (l : w ≤ G.width) :
    H0 ⊥ Y (w - mass φ) ≤ G.width * rk (s Y ⊓ G.T w ⊓ G.K φ) := H0_le bot_le fun X _ le => by
  obtain ⟨S, n, x⟩ := exists_lies X
  have t := ((tendsto_const_nhds (x := (height X - (w - mass φ) * rk (sat X)) * comass φ - rk (sat X) * c.square.E (line.adj φ))).div_atTop
    (tendsto_width (C := c.square))).const_add (-height X + (w - mass φ) * rk (sat X))
  refine le_of_eq_of_le (by simp [rk_bot]) (le_of_tendsto t ?_)
  filter_upwards [wide_disjoint n, wide_disjoint G.countable, wide_off (s Y), wide_gt (comass φ)] with F dS d o big
  have b := F.bundle_kernel_of_finite f.adj; have := h.const Y
  have k : G.Off (F.K (line.adj φ)) := by member
  have k' := Constants.sheavesOff_sheaf k.1 k.2
  have a := Lies.apart x (lies_sheaf (F.on_K (line.adj φ))) dS
  have r := le_of_mul_le_mul_left ((F.rk_Γ (s Y ⊓ G.T w ⊓ G.K φ)).trans_le (h0_bot_le' _ F.width_pos.le)) F.width_pos
  rw [F.Γ_inf, F.Γ_eq (s Y ⊓ G.T w), Factor.symm d f.1, inf_right_comm, ← h.sheaf k b, ← h.inf y k'] at r
  refine le_trans (le_of_eq ?_) ((le_H0 bot_le ((mul_le_inf X _).trans (inf_le_inf_right _ le)) w).trans
    ((h.rk_eq (Class.inf _ y k') l).ge.trans (mul_le_mul_of_nonneg_left r G.width_pos.le)))
  have e₁ := F.ht_K_T f.adj (by simpa) le_rfl
  have e₂ := F.rk_K f.profile.adj
  rw [mass_adj, max_eq_left (by linarith)] at e₂
  simp only [F.T_width, inf_top_eq, mass_adj, comass_adj] at e₁
  simp only [height_mul a, rk_mul a, sat_sheaf b, height_sheaf b, height_bot, Lax.map_bot, rk_bot]
  rw [eq_div_of_mul_eq F.width_pos.ne' ((mul_comm ..).trans e₁), eq_div_of_mul_eq F.width_pos.ne' ((mul_comm ..).trans e₂)]
  have := F.width_pos; field_simp; ring

end GaussianFoundations.Moduli.Regular
