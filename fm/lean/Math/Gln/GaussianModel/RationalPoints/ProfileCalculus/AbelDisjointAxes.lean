import Gln.GaussianModel.RationalPoints.ProfileCalculus.ThinDiagonal
import Gln.GaussianModel.RationalPoints.ProfileCalculus.AbelMatchedSubspaces

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {B X X' : L.Sub ι} {A D E N N' Q : L.Sub Unit} {a a' ν θ : ℝ}

private theorem mod_inf_comap (z : N ⊓ D = ⊥) (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) :
    X ⊓ Y.comap f ⊓ N.pow ι ⊔ D.pow ι = (X ⊓ N.pow ι ⊔ D.pow ι) ⊓ (Y ⊓ N.pow κ ⊔ D.pow κ).comap f := by
  have e : (Y ⊓ N.pow κ ⊔ D.pow κ) ⊓ N.pow κ = Y ⊓ N.pow κ := by rw [sup_inf_assoc_of_le _ inf_le_right, ← pow_inf, inf_comm D, z]; simp
  replace e := congrArg (comap f) e
  have := pow_le_comap N f
  rw [sup_comm, sup_comm _ (D.pow ι), sup_inf_assoc_of_le _ ((pow_le_comap D f).trans (Lin.Sub.comap_mono f le_sup_right))]
  simp only [Lin.Sub.comap_inf] at e; congr 1; order

private theorem mod_map (i : Indep X N) (f : Mat ι κ) : X.map f ⊓ N.pow κ ⊔ D.pow κ = (X ⊓ N.pow ι ⊔ D.pow ι).map f ⊔ D.pow κ := by
  rw [Lin.Sub.map_sup, map_inf_pow i, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap D f))]

private theorem rk_mod (z : N ⊓ D = ⊥) (l : B ≤ N.pow ι) : rk (B ⊔ D.pow ι) = rk B + rk (D.pow ι) := by
  rw [← rk_sup_add_inf, show B ⊓ D.pow ι = ⊥ from le_bot_iff.1 (by grw [l, ← pow_inf, z, pow_bot]), rk_bot, add_zero]

private theorem carry (e : Bdl E) (low : ∀ B : L.Sub ι, Bdl B → B ≤ E.pow ι → ν * rk B ≤ ht B) (d : Bdl D) (flat : ht (D ⊓ E) ≤ ν * rk (D ⊓ E))
    (a : Bdl A) (lA : A ≤ E) (b : Bdl B) (lB : B ≤ E.pow ι) :
    ht ((B ⊔ D.pow ι) ⊓ A.pow ι) - ν * rk ((B ⊔ D.pow ι) ⊓ A.pow ι) ≤ ht B - ν * rk B + Nat.card ι * (ht A - ν * rk A) := by
  replace lA := pow_mono (κ := ι) lA
  have k : (B ⊔ (D ⊓ E).pow ι) ⊓ A.pow ι = (B ⊔ D.pow ι) ⊓ A.pow ι := by rw [pow_inf, ← sup_inf_assoc_of_le _ lB, inf_assoc, inf_eq_right.2 lA]
  have h₁ := ht_sup_add_inf b (Y := (D ⊓ E).pow ι) (by in_class)
  have h₂ := ht_sup_add_inf (X := B ⊔ (D ⊓ E).pow ι) (Y := A.pow ι) (by in_class) (by in_class)
  have r₁ := rk_sup_add_inf B ((D ⊓ E).pow ι); have r₂ := rk_sup_add_inf (B ⊔ (D ⊓ E).pow ι) (A.pow ι)
  rw [ht_pow (by in_class)] at h₁ h₂; rw [rk_pow] at r₁ r₂; rw [← k]
  linear_combination h₁ + h₂ - ν * r₁ - ν * r₂ + low (B ⊓ (D ⊓ E).pow ι) (by in_class) (inf_le_of_left_le lB) +
    low (B ⊔ (D ⊓ E).pow ι ⊔ A.pow ι) (by in_class) (by rw [pow_inf]; order) + (Nat.card ι : ℝ) * flat

private theorem stage (prices : SmoothingHypothesisPrice L) (e : Bdl E) (low : ∀ B : L.Sub ι, Bdl B → B ≤ E.pow ι → ν * rk B ≤ ht B) (d : Bdl D)
    (flat : ht (D ⊓ E) ≤ ν * rk (D ⊓ E)) (sum : a + a' = ν) (q : Bdl Q ∧ ht Q = a * rk Q) (lX : X ≤ Q.pow ι) (i : Indep X N) (iQ : Indep Q N)
    (i' : Indep X' N') (n : Bdl N ∧ ht N ≤ a' * rk N + θ) (n' : Bdl N' ∧ ht N' ≤ a * rk N' + θ) (zero : h0 ⊥ N a' ≤ 0) (lA : Q ⊓ N ≤ E)
    (lB : X' ⊓ N'.pow ι ≤ E.pow ι) (z : N ⊓ D = ⊥) (z' : N' ⊓ D = ⊥) (near : dist (X' ⊓ N'.pow ι ⊔ D.pow ι) (X ⊓ N.pow ι ⊔ D.pow ι) ≤ θ) (b t : ℝ) :
    rk N' * h0 ⊥ X' (t + a') ≤ rk N * hp b X (t + a) + (|b| + |t| + 2 * Nat.card ι) * θ := by
  have θ₀ := dist_nonneg.trans near
  have bP := subbundle_peak X' (t + a'); have lP := peak_le X' (t + a')
  have iP : Indep (peak X' (t + a')) N' := i'.imp fun _ h => ⟨on_peak h.1 _, h.2⟩
  rw [h0_eq_peak]; generalize peak X' (t + a') = P at *
  obtain ⟨bQ, hQ⟩ := q; obtain ⟨bN, hN⟩ := n; obtain ⟨bN', hN'⟩ := n'
  have h := carry (B := P ⊓ N'.pow ι) e low d flat (Bdl.inf bQ bN) lA (by in_class) (by grw [lP, lB])
  have rB := rk_mod z' (inf_le_right (a := P))
  rw [ht_inf_pow bP bN', iQ.ht_inf bQ bN, iQ.rk_inf, hQ] at h; rw [rk_inf_pow iP] at h rB
  replace near := (excess_mono₃ (sup_le_sup_right (inf_le_inf_right _ lP) _) le_rfl).trans ((excess_le_dist₂ ..).trans near)
  have bM : Bdl (P ⊓ N'.pow ι ⊔ D.pow ι) := by in_class
  have lD : D.pow ι ≤ P ⊓ N'.pow ι ⊔ D.pow ι := le_sup_right
  generalize P ⊓ N'.pow ι ⊔ D.pow ι = M at *
  have lN : M ⊓ (Q ⊓ N).pow ι ≤ N.pow ι := by rw [pow_inf]; order
  have lX' : X ⊓ N.pow ι ≤ (Q ⊓ N).pow ι := by rw [pow_inf]; order
  have rC := rk_mod z lN
  have r : |rk P * rk N' - rk (M ⊓ (Q ⊓ N).pow ι)| ≤ θ := by
    have k := (excess_mono₃ le_rfl (sup_le_sup_right lX' _)).trans near
    rw [← abs_of_nonneg (exc_nonneg ..), excess_eq_rank_sub_rank_inf₂, ← inf_sup_assoc_of_le _ lD, rC, rB] at k; simpa using k
  have ex : exc (M ⊓ (Q ⊓ N).pow ι) X ≤ θ := by
    refine (excess_mono₃ (le_inf inf_le_left lN) ?_).trans ((excess_inf_right_le _ _ (N.pow ι)).trans near)
    rw [sup_inf_assoc_of_le _ inf_le_right, ← pow_inf, inf_comm D, z]; simp
  have up := SmoothingHypothesisPrice.pow prices (isSubbundlePair_bot bN) Indep.bot_left i.symm (by simp) lN b a' (t + a)
  simp only [pow_bot, bot_sup_eq, rk_bot] at up
  grw [← le_h0_bot (X := M ⊓ (Q ⊓ N).pow ι) (by in_class) le_rfl, zero, ex] at up
  have k := (le_abs_self _).trans ((abs_mul t _).trans_le (mul_le_mul_of_nonneg_left r (abs_nonneg t)))
  subst sum
  linear_combination up + h + k + mul_le_mul_of_nonneg_left hN' (rk_nonneg P) + θ * rk_le_card P +
    (Nat.card ι : ℝ) * (mul_le_mul_of_nonneg_left hN (rk_nonneg Q) + θ * rk_le_one Q)

variable [Sheaves L] [Places L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {F G : Axis c} {R α ϑ φ : Z → ℝ} {w : ℝ}

variable (F) in
theorem ht_principal (s : Smooth R) (p : c.spectrum.Principal R) (l : w ≤ F.width) : ht (F.K R ⊓ F.T w) = comass R * rk (F.K R ⊓ F.T w) := by
  refine tendsto_nhds_unique (tendsto_sub_h0 (F.bundle_kernel_inf_truncation s w)) (tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (comass R)).mono fun t k => ?_))
  have e := F.h0_principal s p l t
  rw [← F.rk_K_T s.profile l, max_eq_left (sub_nonneg.2 k), mul_assoc, mul_right_inj' F.width_pos.ne'] at e; linarith

variable (F) in
theorem ht_Γ_principal_le (s : Smooth R) (p : c.spectrum.Principal R) (l : w ≤ F.width) (o : F.Off X) :
    ht (F.Γ X ⊓ (F.K R ⊓ F.T w).pow ι) ≤ comass R * rk (F.Γ X ⊓ (F.K R ⊓ F.T w).pow ι) := by
  refine (subbundle_of_h0_bound ((eventually_ge_atTop (comass R)).mono fun t k => le_of_mul_le_mul_left ?_ F.width_pos)).2
  obtain ⟨S, n, sub, oX⟩ := Site.exists_large ((Site.eventually_subset F.countable).and (eventually_on X))
  obtain ⟨H, wide, d⟩ := exists_wide c n t
  have e := h0_swap (d.mono_left sub) s.isOpen F.ideal_top o ⟨o.1, On.compl oX d.symm⟩ l wide
  have i : Indep (peak X (w - mass R)) (H.K (Z.adj R) ⊓ H.T t) := On.indep (on_peak oX _) (by in_class) d
  have b := H.bundle_kernel_inf_truncation s.adj t; have := H.width_pos
  have r := H.rk_K_T s.adj.profile wide
  rw [top_inf_eq, sub_zero] at e; rw [mass_adj, max_eq_left (sub_nonneg.2 k)] at r
  grw [e, ← le_h0_bot (Bdl.inf (subbundle_peak X (w - mass R)) (Bdl.pow b)) (inf_le_inf_right _ (peak_le ..)), ht_inf_pow (subbundle_peak ..) b i, rk_inf_pow i,
    H.ht_principal s.adj p.adj wide, comass_adj]
  linear_combination (t - comass R) * (F.rk_Γ_K o s.profile l).trans (h0_eq_peak ..) - (-ht (peak X (w - mass R)) + (w - mass R) * rk (peak X (w - mass R))) * r

private theorem ht_narrow (s : Smooth R) (p : c.spectrum.Principal R) (t : Smooth ϑ) (m : mass ϑ = 1) (small : mass α ≤ w)
    (a : c.square.Diagonal 1 α) (l : w + mass R ≤ F.width) (pos : 0 < θ) : ∀ᶠ x in atBot,
      Bdl (F.narrow R ϑ w α (Z.real x)) ∧ ht (F.narrow R ϑ w α (Z.real x)) ≤ comass R * rk (F.narrow R ϑ w α (Z.real x)) + θ := by
  have t' := t.smul (sub_nonneg.2 small)
  filter_upwards [(Real.tendsto_exp_atBot.mul_const (mass α * comass ((w - mass α) • ϑ) + c.spectrum.energy ((w - mass α) • ϑ))).eventually_le_const
    ((zero_mul _).trans_lt (mul_pos F.width_pos pos))] with x k
  have u := t'.shift (Z.real x)
  refine ⟨F.bundle_kernel_inf_truncation (s.add u) _, le_of_mul_le_mul_left ?_ F.width_pos⟩
  have e {f} (h : Smooth f) : c.spectrum.energy (R + f) = c.spectrum.energy f := by
    simp [Zeros.Spectrum.energy, Zeros.Spectrum.pair, Zeros.Spectrum.cls_add s.test h.test, p.cls]
  have n := mass_narrow s t m small (Z.real x)
  rw [rk_narrow s t m small _ a l, narrow, F.ht_K (s.add u) (by linarith [a.mass_pos]) l, n, e u, s.profile.comass_add u.profile, comass_shift,
    Zeros.Spectrum.energy_shift t'.test, exp_real]
  linear_combination k - comass R * mass α * div_self F.width_pos.ne'

namespace Setting
variable (s : Setting F G R ϑ w)
include s

theorem near_Γ (o : F.Off X) (o' : G.Off X) : Near F G R ϑ w (F.Γ X ⊓ (F.K R ⊓ F.T (w + mass R)).pow ι) (G.Γ X ⊓ (G.T w).pow ι) := by
  simpa using s.near o o' .zero

private theorem near_value {y : c.Point} (g : y.General) (q : Smooth φ) :
    Near F G R ϑ w (F.value y φ ⊓ (F.K R ⊓ F.T (w + mass R))) (G.value y φ ⊓ G.T w) := by
  have d := s.disjoint
  refine ⟨by in_class, by in_class, fun η p => ?_⟩
  obtain ⟨θ, θ₀, small⟩ := exists_pos_mul_lt p (G.width⁻¹ + 1 + F.width⁻¹)
  obtain ⟨W₁, h₁⟩ := F.value_near g q.isOpen (F.bundle_kernel q) θ₀
  obtain ⟨W₂, h₂⟩ := G.value_near g q.isOpen (G.bundle_kernel q) θ₀
  obtain ⟨H, wide, e⟩ := exists_wide c (F.countable.union G.countable) (max W₁ W₂)
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 e
  obtain ⟨β, h₁, h₂, b, le⟩ := ((h₁ H d₁ (le_of_max_le_left wide)).and <| (h₂ H d₂ (le_of_max_le_right wide)).and <|
    (c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le H.width_pos)).exists
  replace h₁ := h₁ R s.smooth.profile _ s.le; replace h₂ := h₂ 0 .zero _ s.le'
  rw [← le_div_iff₀' H.width_pos, symm (by assumption) q.isOpen] at h₁ h₂; rw [dist_comm] at h₁; rw [K_zero, top_inf_eq] at h₂
  have ρ := div_pos b.mass_pos H.width_pos
  have r : 1 - rk (H.value y β) = mass β / H.width := by
    have e := (H.ideal_value g.fine b.fin.profile.profile).rk_eq (A := (⊤ : L.Sub Unit)) (Class.top _) .zero le_rfl
    simp [le] at e; rw [eq_div_iff H.width_pos.ne']; linarith
  filter_upwards [s.eventually, (s.near_Γ (X := H.K (Z.adj φ)) (by in_class) (by in_class)).le _ (mul_pos θ₀ ρ)] with α n l u
  have k {X Y N V : L.Sub Unit} (D) {S} (x : On Sᶜ X) (y : On Sᶜ Y) (v : On Sᶜ V) (n : On S N) :
      dist (X ⊓ N ⊔ D ⊔ V) (Y ⊓ N ⊔ D ⊔ V) ≤ dist (X ⊔ V) (Y ⊔ V) * rk N := by
    have i {X : L.Sub Unit} (x : On Sᶜ X) := (On.indep_compl n x).symm
    have e {X} (x : On Sᶜ X) : X ⊓ N ⊔ D ⊔ V = (X ⊔ V) ⊓ N.pow _ ⊔ (D ⊔ V) := by rw [pow_unit, (i x).sup_inf (i v)]; order
    grw [e x, e y, dist_sup_sup, dist_self, add_zero, dist_inf_pow (i (Class.sup _ x v)) (i (Class.sup _ y v))]
  have i {X : L.Sub Unit} (x : On H.sitesᶜ X) : Indep X (H.value y β) := (On.indep_compl (H.on_value le_rfl) x).symm
  refine le_of_mul_le_mul_right ?_ ρ
  nth_rw 1 [← r, ← dist_sup_pow (i (by unfold narrow; in_class)) (i (by unfold narrow; in_class))]
  replace l := (dist_sup_sup _ (H.value y β) _ (H.value y β)).trans (add_le_add (l u) (dist_self _).le)
  simp only [pow_unit] at l ⊢
  refine (dist_triangle4 ..).trans ((add_le_add_three (k _ (S := G.sites) (by in_class) (by in_class) (by in_class) (on_narrow le_rfl)) l
    (k _ (S := F.sites) (by in_class) (by in_class) (by in_class) (on_narrow le_rfl))).trans ?_)
  grw [h₁, h₂, n.rk₁, n.rk₂]
  · linear_combination mul_le_mul_of_nonneg_right small.le (mul_pos n.diagonal.mass_pos ρ).le
  all_goals exact rk_nonneg _

theorem near_of_matched (h : Matched F G R w X X') : Near F G R ϑ w X X' := by
  have d := s.disjoint
  induction h with
  | @off ι _ M o o' =>
    refine ⟨by in_class, by in_class, fun η p => ((s.near_Γ (X := (⊤ : L.Sub ι)) (Class.top _) (Class.top _)).le η p).mono fun α l u => le_trans ?_ (l u)⟩
    have l₁ : F.sites ⊆ F.sites ∪ G.sites := Set.subset_union_left
    have l₂ : G.sites ⊆ F.sites ∪ G.sites := Set.subset_union_right
    have oM := Set.compl_union .. ▸ On.inter o o'
    generalize F.sites ∪ G.sites = S at *
    have e {A N D : L.Sub Unit} (a : On S (A ⊓ N)) (d : On S D) : M ⊓ A.pow ι ⊓ N.pow ι ⊔ D.pow ι = M ⊓ (A.pow ι ⊓ N.pow ι ⊔ D.pow ι) ⊔ D.pow ι := by
      rw [← pow_inf, ← Lin.Sub.pow_sup, inf_pow_sup (On.indep_compl a oM).symm (On.indep_compl d oM).symm, pow_inf]; order
    rw [e (by unfold narrow; in_class) (by in_class), e (by unfold narrow; in_class) (by in_class)]
    refine (dist_sup_sup ..).trans ((add_le_add (dist_inf_inf ..) le_rfl).trans (by simp))
  | Γ o o' => exact s.near_Γ o o'
  | K _ p => simpa using s.near (Y := (⊤ : L.Sub Unit)) (Class.top _) (Class.top _) p
  | @value y φ g p =>
    obtain ⟨f, smooth, t⟩ := p.exists_smooth_tendsto (Zeros.Spectrum.Growth.lie c.spectrum)
    have lim (H : Axis c) : Tendsto (fun n => H.value y (f n)) atTop (𝓝 (H.value y φ)) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (le_div_iff₀' H.width_pos).2 (H.dist_value_le g.fine (smooth n).profile p))
        (by simpa using t.div_const H.width))
    exact s.near_of_tendsto (fun n => s.near_value g (smooth n)) ((lim F).inf_nhds tendsto_const_nhds) ((lim G).inf_nhds tendsto_const_nhds)
  | inf_comap f _ _ h k =>
    refine ⟨Class.inf _ h.on (Class.comap _ k.on), Class.inf _ h.on' (Class.comap _ k.on'), fun η p => ?_⟩
    filter_upwards [s.eventually, h.le _ (half_pos p), k.le _ (half_pos p)] with α n l l' u
    grw [mod_inf_comap (n.inf₁ u), mod_inf_comap (n.inf₂ u), dist_inf_inf, dist_comap_le, l u, l' u]; linarith
  | map f _ h =>
    refine ⟨Class.map _ h.on, Class.map _ h.on', fun η p => (h.le η p).mono fun α l u => ?_⟩
    grw [mod_map (On.indep_compl (on_narrow le_rfl) h.on).symm, mod_map (On.indep_compl (on_narrow le_rfl) h.on').symm, dist_sup_sup,
      dist_map_le, l u, dist_self, add_zero]
  | lim _ t t' h => exact s.near_of_tendsto h t t'

theorem rk_eq (h : Matched F G R w X X') : F.width * rk X = G.width * rk X' := by
  replace h := s.near_of_matched h
  rw [mul_comm, mul_comm G.width, ← div_eq_div_iff G.width_pos.ne' F.width_pos.ne']
  refine eq_of_forall_dist_le fun η p => ?_
  obtain ⟨α, n, l⟩ := (s.eventually.and (h.le η p)).exists
  replace l := (abs_rk_sub_le ..).trans (l 1)
  rw [rk_mod (n.inf₂ 1) inf_le_right, rk_mod (n.inf₁ 1) inf_le_right, rk_inf_pow (On.indep_compl (on_narrow le_rfl) h.on).symm,
    rk_inf_pow (On.indep_compl (on_narrow le_rfl) h.on').symm, n.rk₁, n.rk₂] at l
  have pos := n.diagonal.mass_pos
  refine le_of_mul_le_mul_right (l.trans_eq' ?_) pos
  rw [Real.dist_eq, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]; congr 1; ring

theorem h0_eq (p : c.spectrum.Principal R) (m : Matched F G R w X X') (t : ℝ) : F.width * h0 ⊥ X (t + comass R) = G.width * h0 ⊥ X' t := by
  have h := s.near_of_matched m
  have d := s.disjoint; have r := s.smooth
  have both (b) {η} (pos : 0 < η) : h0 ⊥ X' t / F.width ≤ hp b X (t + comass R) / G.width + η ∧ h0 ⊥ X (t + comass R) / G.width ≤ hp b X' t / F.width + η := by
    obtain ⟨θ, θ₀, small⟩ := exists_pos_mul_lt pos (|b| + |t| + 2 * Nat.card ι)
    obtain ⟨α, n, l⟩ := (s.eventually.and (h.le θ θ₀)).exists
    have pα := n.diagonal.mass_pos
    obtain ⟨x, n₁, n₂⟩ := ((ht_narrow r p s.smooth' s.mass_one n.lt.le n.diagonal s.le (mul_pos θ₀ pα)).and
      (ht_narrow (F := G) .zero .zero s.smooth' s.mass_one n.lt.le n.diagonal (by simpa using s.le') (mul_pos θ₀ pα))).exists
    generalize Z.real x = u at *
    have i {H : Axis c} {R} {ι : Type} [Finite ι] {X : L.Sub ι} (o : On H.sitesᶜ X) : Indep X (H.narrow R ϑ w α u) :=
      (On.indep_compl (on_narrow le_rfl) o).symm
    have e := F.bundle_kernel_inf_truncation r (w + mass R)
    have low (B : L.Sub ι) (b : Bdl B) (l : B ≤ (F.K R ⊓ F.T (w + mass R)).pow ι) := comass_mul_le r.isOpen b (l.trans (pow_mono inf_le_left))
    have flat := F.ht_Γ_principal_le (X := G.K α) r p s.le (by in_class)
    have sub : F.narrow R ϑ w α u ≤ F.K R ⊓ F.T (w + mass R) := inf_le_inf_right _ (F.K_anti r.profile (smooth_narrow r s.smooth' n.lt.le u).profile
      (le_add_of_nonneg_right ((s.smooth'.smul (sub_nonneg.2 n.lt.le)).shift u).nonneg))
    rw [pow_unit] at flat; rw [comass_zero] at n₂
    have k₁ := stage c.prices e low (by in_class) flat (add_zero _) ⟨e, F.ht_principal r p s.le⟩ m.le.1 (i h.on) (i (by in_class)) (i h.on') n₂ n₁
      (h0_of_nonpos _ le_rfl).le inf_le_left (inf_le_of_right_le (pow_mono sub)) (n.inf₂ u) (n.inf₁ u) ((dist_comm ..).trans_le (l u)) b t
    have k₂ := stage c.prices e low (by in_class) flat (zero_add _) (by rw [zero_mul]; exact c.C.neutral (G.const_T w)) m.le.2 (i h.on') (i (by in_class))
      (i h.on) n₁ n₂ ((h0_bot_mono (by simpa using sub.trans inf_le_left) le_rfl).trans (F.h0_K_comass r.isOpen).le) (inf_le_of_right_le sub)
      (inf_le_of_left_le m.le.1) (n.inf₁ u) (n.inf₂ u) (l u) b t
    rw [n.rk₁, n.rk₂, add_zero] at k₁ k₂
    constructor <;> refine le_of_mul_le_mul_right ?_ pα
    · linear_combination k₁ + mass α * small
    · linear_combination k₂ + mass α * small
  have lim {Y : L.Sub ι} {a v t : ℝ} (q : 0 < v) (h : ∀ b, ∀ η > 0, a ≤ hp b Y t / v + η) : a ≤ h0 ⊥ Y t / v := by
    rw [le_div_iff₀ q]
    exact le_of_forall_pos_le_add fun η pos => (exists_hp_le Y t pos).elim fun b => ((le_div_iff₀ q).1 (le_of_forall_pos_le_add (h b))).trans
  rw [mul_comm, mul_comm G.width, ← div_eq_div_iff G.width_pos.ne' F.width_pos.ne']
  exact (lim F.width_pos fun b _ q => (both b q).2).antisymm (lim G.width_pos fun b _ q => (both b q).1)

end Setting
end GaussianFoundations.Points.Axis
