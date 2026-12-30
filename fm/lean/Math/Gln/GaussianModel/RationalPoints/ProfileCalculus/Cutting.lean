import Gln.GaussianModel.RationalPoints.ProfileCalculus.ExactLeadingTerms
import Gln.GaussianModel.RationalPoints.ProfileCalculus.LayerDecomposition
import Gln.GaussianModel.RationalPoints.Scalars.Basic
import Gln.GaussianModel.RationalPoints.Scalars.Tensor

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] {Z : Flow} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

private theorem loss_le {A B : L.Sub ι} {Q' Q : L.Sub Unit} {C r : ℝ} (h : IsSubbundlePair Q' Q) (low : SlopesGe 0 Q' Q (-C)) (b : Bdl B) (i' : Indep B Q')
    (i : Indep B Q) (rank : rk B ≤ r) (l : A ⊓ Q.pow ι ≤ Q'.pow ι ⊔ B) (t : ℝ) :
    h0 ⊥ (A ⊓ Q.pow ι) t ≤ h0 ⊥ (A ⊓ Q'.pow ι) t + ((rk Q - rk Q') * (h0 ⊥ B (t - C) + r * C) + r * (ht Q' - ht Q)) := by
  have e := (adds_layer (isSubbundlePair_bot b) h).symm.h0_eq t
  rw [bot_inf_eq, sup_bot_eq] at e
  refine (h0_subadd' (isSubbundlePair_bot (Bdl.pow h.1)) bot_le t).trans (add_le_add (h0_bot_mono (inf_le_inf_right _ inf_le_left) le_rfl) ?_)
  refine (h0_mono' (Bdl.pow h.1) le_sup_right (sup_le ((le_inf l inf_le_right).trans (sup_inf_assoc_of_le _ (pow_mono h.3)).le) le_sup_left) le_rfl).trans ?_
  have u := (integrable_slopes h).const_mul r; have v := integrable_const (μ := slopes Q' Q) (h0 ⊥ B (t - C) + r * C)
  refine e.trans_le ((integral_mono_of_nonneg (.of_forall fun _ => h0_bot_nonneg ..) (v.fun_add u) (((slopesGe_iff_ae h).1 low).mono fun x k => ?_)).trans_eq ?_)
  · dsimp only; nlinarith [h0_le_add' B (show t - C ≤ x + t by linarith)]
  · rw [integral_add v u, integral_const, slopes_univ h, integral_const_mul, integral_slopes h, smul_eq_mul]

private theorem tendsto_integral_hp {B : Z → L.Sub ι} {ψ : Z → ℝ} (c : Continuous B) (p : Integrable ψ) (t a : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, ψ z * (hp n (B z) t + a)) atTop (𝓝 (∫ z, ψ z * (h0 ⊥ (B z) t + a))) ∧ ∀ b, Continuous fun z => hp b (B z) t := by
  have k b : Continuous fun z => hp b (B z) t :=
    (LipschitzWith.of_le_add_mul' (f := fun X : L.Sub ι => hp b X t) |b| fun X Y => by grw [hp_le_hp_add_mul_exc b X Y, excess_le_dist₂]).continuous.comp c
  refine ⟨tendsto_integral_of_dominated_convergence _ (fun n => p.1.mul ((k n).add_const a).aestronglyMeasurable)
    (p.norm.mul_const (|t| * Nat.card ι + ‖a‖)) (fun n => .of_forall fun z => ?_) (.of_forall fun z => .const_mul _ (.add_const _ ?_)), k⟩
  · grw [norm_mul, norm_add_le, Real.norm_of_nonneg ((h0_bot_nonneg ..).trans (h0_le_hp n (B z) t))]; gcongr
    refine hp_le fun X x => ?_
    have := rk_nonneg X
    grw [← rk_le_card X, ← le_abs_self t]; linarith [ht_nonneg x, mul_nonneg (abs_nonneg (n : ℝ)) (exc_nonneg X (B z))]
  · refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (h0_le_hp ..), fun x l => ?_⟩
    obtain ⟨b, e⟩ := exists_hp_le (B z) t (half_pos (sub_pos.2 l))
    refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop |b|).mono fun n big => (hp_le fun X x => ?_).trans_lt (e.trans_lt (by linarith))
    have := exc_nonneg X (B z)
    grw [← le_hp x, big, Nat.abs_cast]

section
variable {k : Type} [Field k] [Module k L.M] [Scalars k L] (f : Matrix (ι × κ) μ k) {Y' : L.Sub κ} {X X' : L.Sub ι} {Q : L.Sub Unit}

private abbrev V (Y' : L.Sub κ) (X : L.Sub ι) : L.Sub μ := (X.left κ ⊔ Y'.right ι).scalarComap f

private theorem V_mono (l : X ≤ X') : V f Y' X ≤ V f Y' X' := by unfold V; gcongr

private theorem exc_V_le_card_mul : exc (V f Y' X) (V f Y' X') ≤ Nat.card κ * exc X X' := by
  grw [excess_scalarComap_le, excess_sup_sup, excess_left₂, excess_self₃, add_zero]

private theorem V_inf (i : Indep X Y') (j : Indep Q Y') : V f Y' X ⊓ Q.pow μ ≤ V f Y' (X ⊓ Q.pow ι) := by
  have e := layer_tens_inf (X' := Q.pow ι) .top_right i .top_right (by indep) le_top
  simp only [tens, right_top, inf_top_eq, pow_left, sup_comm (Y'.right ι)] at e
  unfold V; grw [e, scalarComap_inf, pow_le_scalarComap f]; gcongr; exact le_sup_left

private theorem h0_V_le {A : L.Sub μ} (n' : Neutral X') (n : Neutral X) (b : Bdl Y') (i' : Indep X' Y') (i : Indep X Y') (l : X' ≤ X)
    (le : A ≤ V f Y' X) (t : ℝ) : h0 ⊥ A t ≤ h0 ⊥ (A ⊓ V f Y' X') t + exc X X' * (ht Y' + |t| * Nat.card κ) := by
  have x := n.1; have x' := n'.1
  have q : IsSubbundlePair (X'.left κ ⊔ Y'.right ι) (X.left κ ⊔ Y'.right ι) := ⟨by in_class, by in_class, by gcongr⟩
  have e := ((slopesGe_neutral (Neutral.left (κ := κ) n) ⊥).of_sup (isSubbundlePair_bot (Bdl.left x)) q.1 bot_le
    (by rw [← sup_assoc, ← left_sup, sup_eq_left.2 l])).h0_eq q (w := |t|) (by simp)
  have r := excess_sup_sup (X.left κ) (Y'.right ι) (X'.left κ) (Y'.right ι)
  rw [excess_of_ge₂ q.3, excess_left₂, excess_self₃] at r
  refine h0_bot_le_of fun B c k => ?_
  have up := (le_h0 q (Bdl.sup (Bdl.kmap c) q.1) le_sup_right (sup_le (scalarMap_le_iff_le_scalarComap.2 (k.trans le)) q.3) t).trans (h0_mono q (le_abs_self t))
  rw [← exc, excess_scalarMap_eq_excess_scalarComap, excess_eq_rank_sub_rank_inf₂] at up
  simp only [excess_of_ge₂ l] at r ⊢
  have u := (adds_tens_quot x b).ht_eq; have u' := (adds_tens_quot x' b).ht_eq
  simp only [ht_top, n.2, n'.2] at u u'
  linear_combination up + e + |t| * r + le_h0_bot (Bdl.inf c (Bdl.kcomap (f := f) q.1)) (inf_le_inf_right _ k) t + ht_kfibre f c q.1 + u' - u

end

variable [Sheaves L] [Places L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {k : Type} [Field k] [Module k L.M] [Scalars k L] (F : Axis c)
  {Y : L.Sub ι} {Y' : L.Sub κ} {ψ : Z → ℝ} {a a' r w C : ℝ}

theorem cutting_exact {A : L.Sub μ} {B : Z → L.Sub μ} {g : Z → ℝ} {δ t : ℝ} (s : Smooth ψ) (compact : HasCompactSupport ψ)
    (m : c.spectrum.Margin ψ a a') (room : mass ψ + a < w) (l : w ≤ F.width) (large : comass ψ + a' < C) (p : 0 < δ) (cont : Continuous g)
    (h : ∀ z ∈ tsupport ψ, Bdl (B z) ∧ On F.sitesᶜ (B z) ∧ rk (B z) ≤ r ∧ h0 ⊥ (B z) (t - C) + r * C ≤ g z)
    (lead : ∀ z β φ, Thin δ z β → IsProfile φ → A ⊓ (F.K φ).pow μ ≤ (F.K (φ + β)).pow μ ⊔ B z) :
    F.width * (h0 ⊥ (A ⊓ (F.T w).pow μ) t - h0 ⊥ (A ⊓ (F.K ψ ⊓ F.T w).pow μ) t) ≤
      (∫ z, ψ z * g z) + r * ((w - mass ψ) * comass ψ + c.spectrum.energy ψ) := by
  obtain ⟨ε, pos, small⟩ := exists_between (lt_min (sub_pos.2 room) (sub_pos.2 large))
  obtain ⟨small, small'⟩ := lt_min_iff.1 small
  have := m.nonneg.1; have := F.width_pos
  have e := s.sub_le_integral compact m pos p cont (fun φ => F.width * (h0 ⊥ (A ⊓ (F.K φ ⊓ F.T w).pow μ) t + r * ht (F.K φ ⊓ F.T w))) ?_
  · rw [K_zero, top_inf_eq, (c.C.neutral (F.const_T w)).2] at e; linear_combination e + r * F.ht_K s (by linarith) l
  intro φ β z mem u q v thin le margin
  obtain ⟨b, o, rank, up⟩ := h z mem
  have i {Q : L.Sub Unit} (h : On F.sites Q) : Indep (B z) Q := (On.indep_compl h o).symm
  have sum := (u.add v).profile; have := sum.mass_mono s.profile le; have := u.profile.mass_add v.profile; have := v.profile.mass_nonneg
  have := u.profile.comass_mono s.profile (le_of_add_le_of_nonneg_left le v.2)
  have k := loss_le (A := A) (C := C)
    ⟨F.bundle_kernel_inf_truncation (u.add v) w, F.bundle_kernel_inf_truncation u w, inf_le_inf_right _ (F.K_anti u.profile sum (le_add_of_nonneg_right v.2))⟩
    (((F.slopesGe_K u margin (by linarith) l).quot bot_le).mono (by linarith)) b (i (by in_class)) (i (by in_class)) rank (by
      rw [sup_comm, ← (i (F.on_K le_rfl)).sup_pow_inf (i (F.on_T le_rfl)), Lin.Sub.pow_inf, ← inf_assoc, sup_comm]
      exact inf_le_inf (lead z β φ thin q) le_sup_right) t
  have e : F.width * (rk (F.K φ ⊓ F.T w) - rk (F.K (φ + β) ⊓ F.T w)) = mass β := by
    rw [mul_sub, F.rk_K_T u.profile l, F.rk_K_T sum l, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  linear_combination F.width * k + (h0 ⊥ (B z) (t - C) + r * C) * e + mass β * up

theorem cutting (s : Smooth ψ) (compact : HasCompactSupport ψ) (m : c.spectrum.Margin ψ a a') (room : mass ψ + a < w) (l : w ≤ F.width)
    (large : comass ψ + a' < C) (o : F.Off Y) (b : Bdl Y) (o' : F.Off Y') (b' : Bdl Y') (i : Indep Y Y') (f : Matrix (ι × κ) μ k) (t : ℝ) :
    let V (X : L.Sub ι) := (X.left κ ⊔ Y'.right ι).scalarComap f
    (∀ z ∈ tsupport ψ, rk (V (c.tr z Y)) ≤ r) →
      F.width * (h0 ⊥ (V (F.Γ Y) ⊓ (F.T w).pow μ) t - h0 ⊥ (V (F.Γ Y) ⊓ (F.K ψ ⊓ F.T w).pow μ) t) ≤
        (∫ z, ψ z * (h0 ⊥ (V (c.tr z Y)) (t - C) + r * C)) + r * ((w - mass ψ) * comass ψ + c.spectrum.energy ψ) := by
  change (∀ z ∈ tsupport ψ, rk (V f Y' (c.tr z Y)) ≤ r) → F.width * (h0 ⊥ (V f Y' (F.Γ Y) ⊓ _) t - h0 ⊥ (V f Y' (F.Γ Y) ⊓ _) t) ≤
    (∫ z, ψ z * (h0 ⊥ (V f Y' (c.tr z Y)) (t - C) + r * C)) + _
  intro rank
  obtain ⟨lim, cont⟩ := tendsto_integral_hp (B := fun z => V f Y' (c.tr z Y)) (by unfold V; fun_prop) s.profile.2 (t - C) (r * C)
  refine ge_of_tendsto (lim.add_const _) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (t - C)).mono fun price big => ?_)
  generalize (price : ℝ) = price at big ⊢; clear lim
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (F.width * (ht Y' + |t| * Nat.card κ) +
    Nat.card κ * (mass ψ * (|price| + C) + ((w - mass ψ) * comass ψ + c.spectrum.energy ψ)))
  obtain ⟨S, n, sub, y, y'⟩ := Site.exists_large ((Site.eventually_subset F.countable).and ((eventually_on Y).and (eventually_on Y')))
  obtain ⟨δ, q, N, Γ, X, h⟩ := exists_exact n sub y o b p
  obtain ⟨T, u, u'⟩ := i
  have i {ι : Type} [Finite ι] {X : L.Sub ι} (h : On (T ∪ F.sites ∪ Sᶜ) X) : Indep X Y' :=
    On.indep_compl h (by rw [Set.compl_union, Set.compl_union, compl_compl]; exact On.inter (On.inter u' o'.2) y')
  have j {X : L.Sub μ} (o : On S X) : Indep X N := On.indep_compl o h.on_N
  have iN := i (On.inr h.on_N); have iΓ := i (h.on u).1; have iY := i (On.inl (F.on_Γ Set.subset_union_right (On.inl u)))
  have neutral := c.C.neutral h.const_N; have pos := h.pos; have wide := F.width_pos
  have oN : On F.sitesᶜ N := On.mono h.on_N (Set.compl_subset_compl.2 sub)
  have oX z := c.on_tr z h.off.2
  have near z : exc (V f Y' (c.tr z X) ⊓ N.pow μ) (V f Y' (c.tr z Y) ⊓ N.pow μ) ≤ Nat.card κ * (η * rk N) := by
    have k := c.C.pow (κ := ι) h.const_N
    grw [excess_inf_le₂, excess_eq_zero₂.2 inf_le_right, V_inf f (i (c.on_tr z (h.on u).2)) iN, exc_V_le_card_mul, ← h.excess_inf_pow_le,
      ← (c.tr z).exc_apply_apply (c.Alg.inf h.off.1 (c.alg_of_const k)) o.1, (c.tr z).map_inf h.off.1 (c.alg_of_const k), c.tr_const k, add_zero]
  have total := F.cutting_exact (A := V f Y' Γ ⊓ N.pow μ) (B := fun z => V f Y' (c.tr z X) ⊓ N.pow μ) (t := t) (r := rk N * (r + Nat.card κ * η))
    s compact m room l large q ((((cont price).add_const (r * C)).add_const (Nat.card κ * η * (|price| + C))).const_mul (rk N)) (fun z mem => ?_)
    fun z β φ thin k => ?_
  · have first := h0_V_le f (A := V f Y' (F.Γ Y) ⊓ (F.T w).pow μ ⊓ N.pow μ) (c.C.neutral h.const) (by in_class) b' iΓ (by indep) h.le
      ((inf_le_inf_right _ inf_le_left).trans (V_inf f iY iN)) t
    have last : h0 ⊥ (V f Y' Γ ⊓ N.pow μ ⊓ (F.K ψ ⊓ F.T w).pow μ) t ≤ h0 ⊥ (V f Y' (F.Γ Y) ⊓ (F.K ψ ⊓ F.T w).pow μ ⊓ N.pow μ) t := by
      grw [inf_right_comm, V_mono f (h.le.trans inf_le_left)]
    rw [SmoothingHypothesisPrice.h0_inf_pow c.prices neutral (j (X := V f Y' (F.Γ Y) ⊓ _) (by in_class))] at first last
    have := ht_nonneg b'
    grw [h.excessSectionsLe, show V f Y' (F.Γ Y) ⊓ (F.T w).pow μ ⊓ N.pow μ ⊓ V f Y' Γ ≤ V f Y' Γ ⊓ N.pow μ ⊓ (F.T w).pow μ by order] at first
    have e : Integrable fun z => ψ z * (hp price (V f Y' (c.tr z Y)) (t - C) + r * C) := by
      simpa only [mul_comm (ψ _)] using (s.profile.isProfile compact).integrable_mul ((cont price).add_const (r * C))
    simp only [mul_left_comm (ψ _) (rk N), integral_const_mul, mul_add (ψ _) (_ + _)] at total
    rw [integral_add e (s.profile.2.mul_const _), integral_mul_const, ← mass.eq_1 ψ] at total
    exact le_of_mul_le_mul_left (by linear_combination total + F.width * (first + last) + rk N * small.le) pos
  · have := (c.bundle_translate_and_height h.off.1 h.bdl z).1; have := oX z; have := c.on_tr z y
    have k := j (X := V f Y' (c.tr z Y)) (by in_class)
    have := neutral.1
    refine ⟨by in_class, by in_class, ?_, ?_⟩
    · grw [rk_le_rk_add_excess (_ ⊓ _) (V f Y' (c.tr z Y) ⊓ N.pow μ), near, rk_inf_pow k, rank z mem]; linarith
    · grw [h0_le_hp price, hp_le_hp_add_mul_exc price (_ ⊓ _) (V f Y' (c.tr z Y) ⊓ N.pow μ), near,
        SmoothingHypothesisPrice.hp_inf_pow c.prices neutral k (big.trans (le_abs_self _))]; linarith
  · have := oX z
    have j {ι : Type} [Finite ι] {X : L.Sub ι} (h : On F.sitesᶜ X) : Indep X (F.K (φ + β)) := (On.indep_compl (F.on_K le_rfl) h).symm
    rw [inf_right_comm, sup_comm ((F.K _).pow μ), inf_sup_pow (j (by in_class)) (j (by in_class)), ← kcomap_sup_pow (j (by in_class))]
    refine inf_le_inf ((V_inf f iΓ (i (On.inl (On.inr (F.on_K le_rfl))))).trans ((V_mono f (h.leading thin k)).trans ?_)) le_sup_left
    rw [V, left_sup, pow_left, sup_rotate]

end GaussianFoundations.Points.Axis
