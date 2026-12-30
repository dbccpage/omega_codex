import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Basic

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {α ψ : Profile G} {E B : Divisor G P} {S N X : Ω.Sub ι} {ε r : ℝ} {g : ℝ → ℝ}

theorem excess_map₅ (f : Mat κ ι) (Y : Ω.Sub κ) (X : Ω.Sub ι) : exc (Y.map f) X = exc Y (X.comap f) := by
  have a := rk_exact f (Y ⊓ X.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at a
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f Y]

theorem tendsto_block {T : κ → Frame Ω G P} (m : ∀ i, T i ∈ v.frames) (ψ) (f : Mat (κ × Unit) ι) (s : v.const S) (c : v.const X) :
    Tendsto (fun y => exc S (X ⊔ (Frame.block T ψ y).map f)) (far G P) (𝓝 (exc S (X ⊔ (Frame.block T ψ v.pt).map f))) := by
  have e (Y) : exc S (X ⊔ Y) = exc Y (S ⊔ X) - exc Y X + exc S X := by simp only [exc, sup_comm Y, sup_assoc]; ring
  simp only [e, excess_map₅]
  exact ((v.generic κ T ψ _ m (by in_class)).sub (v.generic κ T ψ _ m (by in_class))).add_const _

theorem tendsto_K (m : T ∈ v.frames) (ψ : Profile G) (s : v.const S) (c : v.const X) :
    Tendsto (fun y => exc S (X ⊔ (T.K (ψ.about y)).pow ι)) (far G P) (𝓝 (exc S (X ⊔ (T.K (ψ.about v.pt)).pow ι))) := by
  simp only [pow_eq_right, reindex_eq_map]
  exact tendsto_block v (T := fun _ => T) (fun _ => m) (fun _ => ψ) _ s c

theorem frequently_rational : ∃ᶠ y in far G P, v.Rational y := (Points.unbounded v.base).mono fun _ ⟨g, e⟩ => e ▸ v.rational_base.smul g

theorem exists_cells (m : T ∈ v.frames) (ψ : Profile G) (s : v.const S) (c : v.const X) (o : On T.sitesᶜ X) (B) (p : 0 < ε) (n : ℕ) :
    ∃ E, v.Div E ∧ Disjoint E B ∧ E.mass = n * ψ.mass ∧ exc S (X ⊔ (T.K E).pow ι) ≤ n * exc S (X ⊔ (T.K (ψ.about v.pt)).pow ι) +
      exc S ((T.K 0).pow ι) + ε := by
  induction n generalizing ε with
  | zero =>
    refine ⟨0, v.div_zero, disjoint_bot_left, by simp, le_add_of_le_of_nonneg ?_ p.le⟩
    simpa using excess_mono₃ le_rfl le_sup_right
  | succ n ih =>
    obtain ⟨E, a, b, e, l⟩ := ih (half_pos p)
    obtain ⟨y, r, d, h⟩ := ((frequently_rational v).and_eventually ((eventually_disjoint ψ (E + B)).and
      ((tendsto_K v m ψ s c).eventually_le_const (lt_add_of_pos_right _ (half_pos p))))).exists
    rw [disjoint_add_right] at d
    refine ⟨ψ.about y + E, (r.div ψ).add a, disjoint_add_left.2 ⟨d.2, b⟩, by simp [e]; ring, ?_⟩
    rw [T.K_add d.1, sup_pow_inf (indep_K o _) (indep_K o _)]
    refine (excess_inf_le₂ ..).trans ?_
    push_cast; linarith

theorem excess_le_cells (m : T ∈ v.frames) (s : v.const S) (l : S ≤ (T.K 0).pow ι) (c : v.const X) (o : On T.sitesᶜ X) {n : ℕ}
    (h : T.width ≤ n * ψ.mass) : exc S X ≤ n * exc S (X ⊔ (T.K (ψ.about v.pt)).pow ι) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨E, -, -, e, k⟩ := exists_cells v m ψ s c o 0 p n
  simpa [T.K_eq_bot.2 (e ▸ h), excess_eq_zero₂.2 l] using k

theorem ceil_mul_le (p : 0 < α.mass) (h : 0 ≤ r) (x : P) :
    ⌈r / α.mass⌉₊ * exc S (X ⊔ (T.K (α.about x)).pow ι) ≤ T.unit * ((r + α.mass) * dev T x S X α) := by
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (exc_nonneg ..)).trans_eq ?_
  have := T.unit_pos
  rw [dev]; field_simp

theorem le_ceil_mul (p : 0 < α.mass) (r : ℝ) : r ≤ ⌈r / α.mass⌉₊ * α.mass := (div_le_iff₀ p).1 (Nat.le_ceil _)

theorem Sec.le (h : Sec T v.pt S X) (m : T ∈ v.frames) (s : v.const S) (l : S ≤ (T.K 0).pow ι) (c : v.const X) (o : On T.sitesᶜ X) : S ≤ X := by
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto (x := thin G)
    (by simpa using ((tendsto_mass_thin.const_add |T.width|).mul h).const_mul T.unit) (thin_mass_pos.mono fun α p => ?_)) (exc_nonneg ..))
  exact (excess_le_cells v m s l c o ((le_abs_self _).trans (le_ceil_mul p _))).trans (ceil_mul_le p (abs_nonneg _) _)

structure Level (T : Frame Ω G P) (N : Ω.Sub ι) (g : ℝ → ℝ) : Prop where
  mem : T ∈ v.frames
  const : v.const N
  le : N ≤ (T.K 0).pow ι
  out : ∃ B, ∀ E, v.Div E → Disjoint E B → exc N ((T.K E).pow ι) = T.unit * g E.mass

namespace Level

variable {v} (h : Level v T N g)
include h

theorem pt (ψ : Profile G) : exc N ((T.K (ψ.about v.pt)).pow ι) = T.unit * g ψ.mass := by
  obtain ⟨B, k⟩ := h.out
  refine tendsto_nhds_unique_of_frequently_eq (by simpa using tendsto_K v h.mem ψ h.const v.const.bot) tendsto_const_nhds ?_
  exact ((frequently_rational v).and_eventually (eventually_disjoint ψ B)).mono fun y ⟨r, d⟩ => by simpa using k _ (r.div ψ) d

theorem deviation_bot_eq (α) : dev T v.pt N ⊥ α = g α.mass / α.mass := by rw [dev, bot_sup_eq, h.pt, mul_div_mul_left _ _ T.unit_pos.ne']

theorem le_mul_valueExcess_add_excess (s : v.const S) (l : S ≤ (T.K 0).pow ι) (q : 0 < r) (p : 0 < α.mass) :
    g r ≤ (r + α.mass) * dev T v.pt S ⊥ α + exc N S / T.unit := by
  obtain ⟨B, k⟩ := h.out
  rw [← mul_le_mul_iff_right₀ T.unit_pos, mul_add, mul_div_cancel₀ _ T.unit_pos.ne']
  refine le_of_forall_pos_le_add fun ε z => ?_
  obtain ⟨E, a, b, e, i⟩ := exists_cells v h.mem α s v.const.bot (by simp) B z ⌈r / α.mass⌉₊
  have w : r ≤ E.mass := e ▸ le_ceil_mul p r
  have n := q.trans_le w
  have le : (r / E.mass) • E ≤ E := fun x => mul_le_of_le_one_left (E.nonneg x) (max_le ((div_le_one n).2 w) zero_le_one)
  have := k _ (a.mono le) (b.mono_left le)
  rw [mass_smul, max_eq_left (by positivity), div_mul_cancel₀ _ n.ne'] at this
  rw [bot_sup_eq, excess_eq_zero₂.2 l] at i
  linarith [excess_triangle₄ N S ((T.K E).pow ι), excess_mono₃ (le_refl N) (pow_mono (T.K_anti le)), ceil_mul_le (T := T) (S := S) (X := ⊥) p q.le v.pt]

theorem le_rk (s : Sec T v.pt N X) (o : On T.sitesᶜ X) (q : 0 < r) : g r ≤ r * rk X := by
  refine ge_of_tendsto (x := thin G) (by simpa using (tendsto_mass_thin.const_add r).mul (Tendsto.add_const (rk X) s)) ?_
  filter_upwards [thin_mass_pos] with α p
  refine (h.le_mul_valueExcess_add_excess h.const h.le q p).trans ?_
  rw [excess_self₃, zero_div, add_zero, ← excess_bot₂]; gcongr; exact deviation_le_add h.le o (by simp)

theorem deviation_le (s : v.const S) (l : S ≤ N) (q : 0 < r) (p : 0 < α.mass) :
    dev T v.pt N S α ≤ g α.mass / α.mass - g r / r + (α.mass * Nat.card ι + exc N S / T.unit) / r := by
  have e : dev T v.pt N S α = dev T v.pt N ⊥ α - dev T v.pt S ⊥ α := by simp only [dev, exc, bot_sup_eq, ← sup_assoc, sup_eq_left.2 l]; ring
  have : (g r - (α.mass * Nat.card ι + exc N S / T.unit)) / r ≤ dev T v.pt S ⊥ α := by
    rw [div_le_iff₀ q]
    linarith [h.le_mul_valueExcess_add_excess s (l.trans h.le) q p, mul_le_mul_of_nonneg_left (valueExcess_le_card (x := v.pt) (X := ⊥) (α := α) (l.trans h.le)) p.le]
  rw [sub_div] at this; rw [e, h.deviation_bot_eq]; linarith

theorem tens {Y : Ω.Sub κ} (c : v.const Y) (i : Indep N Y) (o : On T.sitesᶜ Y) : Level v T (N.tens Y) fun r => g r * rk Y :=
  ⟨h.mem, v.const.tens h.const c, inf_le_left.trans ((left_mono h.le).trans (pow_left _).le), h.out.imp fun B k E a b => by
    have := (indep_K o E).symm
    rw [← mul_assoc, ← k E a b, ← exc_tens_left_eq_mul_rk i (by indep), ← excess_inf_of_le₂ (Y := Y.right ι) (S := N.tens Y) inf_le_right]
    simp only [Lin.Sub.tens, pow_left]⟩

end Level

def diag (T T' : Frame Ω G P) (ψ : Profile G) : Ω.Sub Unit :=
  T.K 0 ⊓ T'.K 0 ⊓ ⨅ (A) (B) (_ : v.Div A ∧ v.Div B ∧ IsBox ψ A B), T.K A ⊔ T'.K B

theorem diag_le : diag v T T' ψ ≤ T.K 0 ⊓ T'.K 0 := inf_le_left

theorem diag_le_box (a : v.Div E) (b : v.Div B) (h : IsBox ψ E B) : diag v T T' ψ ≤ T.K E ⊔ T'.K B :=
  inf_le_right.trans (iInf₂_le_of_le E B (iInf_le _ ⟨a, b, h⟩))

theorem D_le_diag : T.D T' ψ ≤ diag v T T' ψ :=
  le_inf (T.D_le T' ψ) (le_iInf₂ fun _ _ => le_iInf fun h => (T.D_le_box T' h.2.2).trans (sup_le_sup inf_le_left inf_le_right))

theorem diag_le_symm : diag v T T' ψ ≤ diag v T' T ψ.star := le_inf ((diag_le v).trans (inf_comm ..).le)
  (le_iInf₂ fun _ _ => le_iInf fun h => (diag_le_box v h.2.1 h.1 (isBox_star.1 h.2.2)).trans (sup_comm ..).le)

theorem diag_mem {Q : Class Ω} (c : Q.Closed) (h : ∀ E, v.Div E → Q (T.K E)) (h' : ∀ E, v.Div E → Q (T'.K E)) : Q (diag v T T' ψ) :=
  Q.inf (Q.inf (h _ v.div_zero) (h' _ v.div_zero)) (c.iInf_mem fun _ => c.iInf_mem fun _ => c.iInf_mem fun k => Q.sup (h _ k.1) (h' _ k.2.1))

theorem const_diag (m : T ∈ v.frames) (m' : T' ∈ v.frames) (ψ) : v.const (diag v T T' ψ) :=
  diag_mem v v.const.closed (fun _ => v.const_K m) fun _ => v.const_K m'

theorem diag_inf_K (d : Disjoint T.sites T'.sites) (h : T.width ≤ E.mass + ψ.mass) : diag v T T' ψ ⊓ T.K E = ⊥ := by
  have k {φ β : Profile G} (h : ∀ x : P, IsBox ψ (φ.about x) (β.about x)) (ε : ℝ) (p : 0 < ε) :
      ∃ᶠ x in far G P, exc (diag v T T' ψ ⊓ T.K E) ((T.sub E).box T' (φ.about x) (β.about x)) ≤ ε := by
    refine ((frequently_rational v).and_eventually (eventually_disjoint φ E)).mono fun y ⟨r, f⟩ => (excess_eq_zero₂.2 ?_).trans_le p.le
    have i (A) : Indep (T'.K (β.about y)) (T.K A) := On.indep (T'.on_K _) (T.on_K _) d.symm
    have e := sup_pow_inf (i E) (i (φ.about y))
    simp only [pow_unit] at e
    rw [(T.sub E).box_eq T' d, Frame.sub_K, Frame.sub_K, add_zero, T.K_add f.symm, sup_comm, e]
    exact le_inf (le_inf (le_sup_of_le_right inf_le_right) (inf_le_left.trans ((diag_le_box v (r.div _) (r.div _) (h y)).trans (sup_comm ..).le)))
      (le_inf inf_le_right (inf_le_left.trans ((diag_le v).trans inf_le_right)))
  refine rk_eq_zero.1 (le_antisymm ((Frame.castelnuovo (T := T.sub E) (ψ := ψ) d (fun δ p => ((thin_isBox ψ p).mono fun β => k).frequently)
    fun δ p => ((thin_isBox (P := P) ψ.star p).mono fun β h => k fun x => isBox_star.1 (h x)).frequently).trans ?_) (rk_nonneg _))
  rw [max_eq_right (a := (T.sub E).width - _) (by simp only [Frame.sub_width]; linarith)]; simp

theorem diag_inf_K' (d : Disjoint T.sites T'.sites) (h : T'.width ≤ E.mass + ψ.mass) : diag v T T' ψ ⊓ T'.K E = ⊥ :=
  bot_unique ((inf_le_inf_right _ (diag_le_symm v)).trans (diag_inf_K v d.symm (by simpa)).le)

theorem sec_diag (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) :
    Sec T' v.pt (diag v T T' ψ) (T.K (ψ.about v.pt)) := .of_small fun ε p => by
  have t : Tendsto (fun δ => T.unit * (ψ.mass - (ψ.lower δ).mass)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ψ.tendsto_mass_lower.const_sub ψ.mass).const_mul T.unit).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, l, q⟩ := ((t.eventually_le_const p).and self_mem_nhdsWithin).exists
  filter_upwards [thin_isBox (P := P) ψ q] with β b
  have o (E) : On T'.sitesᶜ (T.K E) := On.compl (T.on_K E) d.symm
  have s : ψ.lower δ ≤ ψ := le_def.2 (by simp)
  have t := tendsto_block v (T := ![T, T']) (by simp [m, m']) ![ψ.lower δ, β] (.sumFst _) (const_diag v m m' ψ) v.const.bot
  simp only [Frame.block, map_sumFst_pi] at t
  have z : exc (diag v T T' ψ) (T.K ((ψ.lower δ).about v.pt) ⊔ T'.K (β.about v.pt)) = 0 :=
    tendsto_nhds_unique_of_frequently_eq (by simpa [Finset.univ_fin2] using t) tendsto_const_nhds
      ((frequently_rational v).mono fun y r => excess_eq_zero₂.2 (diag_le_box v (T := T) (T' := T') (r.div _) (r.div _) (b y)))
  refine (deviation_le_add (by simpa using (diag_le v).trans inf_le_right) (o ((ψ.lower δ).about v.pt)) (o _)).trans ?_
  rw [dev, pow_unit, z, zero_div, zero_add]
  exact (excess_le_dist₂ ..).trans ((T.dist_K_about_le ..).trans (by simpa [tsub_eq_zero_of_le s, mass_sub s] using l))

end Maass.Roch
