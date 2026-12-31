import Gln.GaussianModel.RationalPoints.ProfileCalculus.KernelSlopes
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Rules Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {F G H : Axis c}
  {A Y : L.Sub ι} {R α ϑ φ χ ψ : Z → ℝ} {w η : ℝ}

def narrow (F : Axis c) (R ϑ : Z → ℝ) (w : ℝ) (α : Z → ℝ) (u : Z) : L.Sub Unit := F.K (R + Z.shift u ((w - mass α) • ϑ)) ⊓ F.T (w + mass R)

theorem on_narrow {S u} (l : F.sites ⊆ S) : On S (F.narrow R ϑ w α u) := Class.inf _ (F.on_K l) (F.on_T l)

structure Setting (F G : Axis c) (R ϑ : Z → ℝ) (w : ℝ) : Prop where
  disjoint : Disjoint F.sites G.sites
  smooth : Smooth R
  smooth' : Smooth ϑ
  mass_one : mass ϑ = 1
  pos : 0 < w
  le : w + mass R ≤ F.width
  le' : w ≤ G.width

structure Near (F G : Axis c) (R ϑ : Z → ℝ) (w : ℝ) (X X' : L.Sub ι) : Prop where
  on : On G.sitesᶜ X
  on' : On F.sitesᶜ X'
  le : ∀ η > 0, ∀ᶠ α in c.square.thin, ∀ u,
    dist (X ⊓ (G.narrow 0 ϑ w α u).pow ι ⊔ (F.Γ (G.K α)).pow ι) (X' ⊓ (F.narrow R ϑ w α u).pow ι ⊔ (F.Γ (G.K α)).pow ι) ≤ η * mass α

section
variable (r : Smooth R) (t : Smooth ϑ) (m : mass ϑ = 1) (small : mass α ≤ w) (u : Z)
include r t small

theorem smooth_narrow : Smooth (R + Z.shift u ((w - mass α) • ϑ)) := r.add ((t.smul (sub_nonneg.2 small)).shift u)

include m

theorem mass_narrow : w + mass R - mass (R + Z.shift u ((w - mass α) • ϑ)) = mass α := by
  rw [r.profile.mass_add ((t.smul (sub_nonneg.2 small)).shift u).profile, mass_shift, mass_smul, m]; ring

theorem rk_narrow (a : c.square.Diagonal 1 α) (l : w + mass R ≤ F.width) : rk (F.narrow R ϑ w α u) = mass α / F.width := by
  rw [eq_div_iff F.width_pos.ne', mul_comm, narrow, F.rk_K_T (smooth_narrow r t small u).profile l, mass_narrow r t m small, max_eq_left a.mass_pos.le]

theorem narrow_inf (d : Disjoint F.sites G.sites) (a : c.square.Diagonal 1 α) (l : w + mass R ≤ F.width) : F.narrow R ϑ w α u ⊓ F.Γ (G.K α) = ⊥ := by
  have e := F.rk_Γ_K (A := G.K α) (by in_class) (smooth_narrow r t small u).profile l
  have z := G.h0_K_comass (ι := Unit) a.fin.1.isOpen
  rw [a.comass, pow_unit] at z
  rw [mass_narrow r t m small, z, pow_unit, inf_comm] at e
  exact rk_eq_zero.1 ((mul_eq_zero.1 e).resolve_left F.width_pos.ne')

end

structure Narrow (F G : Axis c) (R ϑ : Z → ℝ) (w : ℝ) (α : Z → ℝ) : Prop where
  diagonal : c.square.Diagonal 1 α
  lt : mass α < w
  rk₁ (u) : rk (F.narrow R ϑ w α u) = mass α / F.width
  rk₂ (u) : rk (G.narrow 0 ϑ w α u) = mass α / G.width
  inf₁ (u) : F.narrow R ϑ w α u ⊓ F.Γ (G.K α) = ⊥
  inf₂ (u) : G.narrow 0 ϑ w α u ⊓ F.Γ (G.K α) = ⊥

theorem Setting.eventually (s : Setting F G R ϑ w) : ∀ᶠ α in c.square.thin, Narrow F G R ϑ w α := by
  obtain ⟨d, r, t, m, p, l, l'⟩ := s
  replace l' : w + mass (0 : Z → ℝ) ≤ G.width := by simpa
  filter_upwards [c.square.eventually_diagonal one_pos, c.square.eventually_mass_le (half_pos p)] with α a k
  replace k := k.trans_lt (half_lt_self p)
  refine ⟨a, k, (rk_narrow r t m k.le · a l), (rk_narrow .zero t m k.le · a l'), (narrow_inf r t m k.le · d a l), fun u => ?_⟩
  rw [symm d.symm a.fin.1.isOpen, a.adj]; exact narrow_inf .zero t m k.le u d.symm a l'

theorem Setting.near_of_tendsto (s : Setting F G R ϑ w) {Y Y' : ℕ → L.Sub ι} {X X' : L.Sub ι} (h : ∀ n, Near F G R ϑ w (Y n) (Y' n))
    (t : Tendsto Y atTop (𝓝 X)) (t' : Tendsto Y' atTop (𝓝 X')) : Near F G R ϑ w X X' := by
  have o := On.of_tendsto t (.of_forall fun n => (h n).on); have o' := On.of_tendsto t' (.of_forall fun n => (h n).on')
  refine ⟨o, o', fun η p => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at t t'
  obtain ⟨n, k⟩ := (((t.div_const G.width).add (t'.div_const F.width)).eventually_le_const (u := η / 2) (by simpa)).exists
  filter_upwards [s.eventually, (h n).le _ (half_pos p)] with α a l u
  have i {H : Axis c} {R} {X : L.Sub ι} (o : On H.sitesᶜ X) : Indep X (H.narrow R ϑ w α u) := (On.indep_compl (on_narrow le_rfl) o).symm
  refine (dist_triangle4 _ (Y n ⊓ _ ⊔ _) (Y' n ⊓ _ ⊔ _) _).trans ((add_le_add_three (dist_sup_sup ..) (l u) (dist_sup_sup ..)).trans ?_)
  rw [dist_inf_pow (i o) (i (h n).on), dist_inf_pow (i (h n).on') (i o'), a.rk₁, a.rk₂, dist_self, dist_comm X]
  linear_combination mul_le_mul_of_nonneg_right k a.diagonal.mass_pos.le

omit [Sheaves L] [Places L] in
private theorem pow_sup_inf {Q Q' : L.Sub Unit} (i : Indep Y Q) (j : Indep Y Q') : (Y ⊔ Q.pow ι) ⊓ (Y ⊔ Q'.pow ι) = Y ⊔ (Q ⊓ Q').pow ι := by
  refine (eq_of_le_of_rk_le (by rw [pow_inf]; exact sup_inf_le) ?_).symm
  have e := rk_sup_add_inf (Y ⊔ Q.pow ι) (Y ⊔ Q'.pow ι)
  rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow i, rk_sup_pow j, rk_sup_pow (i.sup_right j)] at e
  rw [rk_sup_pow (i.inf_right j)]; linear_combination e + (rk Y - Nat.card ι) * rk_sup_add_inf Q Q'

omit [Sheaves L] [Places L] in
theorem adds_sup_inf_pow {P : L.Sub Unit} (q : IsSubbundlePair Y A) (b : Bdl P) (i : Indep Y P) (j : Indep A P) : Adds Y A ⊥ P Y (Y ⊔ A ⊓ P.pow ι) := by
  have prod := adds_pow_sub q b
  have := (adds_pow_quot q b).ht_eq; have := prod.ht_eq
  obtain ⟨y, a, l⟩ := q
  exact prod.alike (alike_of_sup_inf prod.isSubbundlePair_tensor ⟨y, by in_class, le_sup_left⟩ (sup_comm ..) (by order) (by simp at *; linarith))

private theorem third {ψ' w'} (d : Disjoint F.sites G.sites) (d₁ : Disjoint F.sites H.sites) (d₂ : Disjoint G.sites H.sites) (o : On H.sitesᶜ A)
    (p : OpenProfile ψ) : H.Γ (F.Γ A ⊓ (F.K ψ ⊓ F.T w).pow ι ⊓ (G.K ψ' ⊓ G.T w').pow ι) =
      F.Γ (A ⊓ (G.T w').pow ι ⊓ (H.Γ (G.K ψ') ⊓ H.K (Z.adj ψ)).pow ι) ⊓ (F.T w).pow ι := by
  simp only [Γ_inf, Lax.map_pow, pow_inf, symm d₁ p]
  rw [H.Γ_const (F.const_Γ A), H.Γ_const (F.const_T w), H.Γ_const (G.const_T w'), F.Γ_const (G.const_T w'), F.Γ_const (H.const_Γ _)]
  · ac_rfl
  all_goals in_class

private theorem excess_le_h0 {X : L.Sub (ι ⊕ ι)} {f : Mat (ι ⊕ ι) ι} {w'} (d : Disjoint F.sites G.sites) (fin : c.square.Fin χ) (l : w ≤ F.width) (o : F.Off A)
    (q : IsSubbundlePair ((G.K α ⊓ G.T w').pow ι) A) (le : A ≤ (G.T w').pow ι) (a : c.Alg X) (b : Bdl X)
    (h : ∀ H : Axis c, Disjoint F.sites H.sites → Disjoint G.sites H.sites → On H.sitesᶜ Y →
      (H.Γ X).map f ≤ F.Γ (A ⊓ (G.K α ⊔ H.K (Z.adj χ)).pow ι) ⊓ (F.T w).pow ι) :
    F.width * exc (X.map f) ((F.Γ (G.K α)).pow ι) ≤ h0 ((G.K α ⊓ G.T w').pow ι) A (w - mass χ) := by
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨S, n, s₁, s₂, oX, oY, oA⟩ := Site.exists_large ((Site.eventually_subset F.countable).and <| (Site.eventually_subset G.countable).and <|
    (eventually_on X).and <| (eventually_on Y).and (eventually_on A))
  obtain ⟨H, wide, e⟩ := exists_wide c n (F.width * ht X / η)
  have d₁ := e.mono_left s₁; have d₂ := e.mono_left s₂
  replace oX := On.compl oX e.symm; replace oA := On.compl oA e.symm; replace h := h H d₁ d₂ (On.compl oY e.symm)
  have i {X : L.Sub ι} (o : On H.sitesᶜ X) : Indep X (H.K (Z.adj χ)) := (On.indep_compl (H.on_K le_rfl) o).symm
  have iA := i oA; have iK := @i ((G.K α ⊓ G.T w').pow ι) (by in_class)
  have bP : Bdl (H.K (Z.adj χ)) := H.K_eq fin.adj.profile ▸ H.factor.bundle_kernel_of_finite fin.adj
  have oK : F.Off ((G.K α ⊓ G.T w').pow ι) := by in_class
  have oP : F.Off (H.K (Z.adj χ)) := by in_class
  have up : SlopesLe 0 ⊥ (H.K (Z.adj χ)) (-mass χ) := (slopesLe_iff (isSubbundlePair_bot bP)).2 (by simpa using (H.h0_K_comass (ι := Unit) fin.adj.1.isOpen).le)
  have sub : A ⊓ (G.K α ⊔ H.K (Z.adj χ)).pow ι ≤ (G.K α ⊓ G.T w').pow ι ⊔ A ⊓ (H.K (Z.adj χ)).pow ι := by
    have k := inf_sup_pow (@i ((G.K α).pow ι) (by in_class)) (@i ((G.T w').pow ι) (by in_class))
    rw [inf_comm A (pow ι (H.K _)), ← sup_inf_assoc_of_le _ q.3, pow_inf, k, Lin.Sub.pow_sup]; order
  have low : F.Γ ((G.K α ⊓ G.T w').pow ι) ⊓ (F.T w).pow ι ≤ (F.Γ (G.K α)).pow ι := by
    rw [← Lax.map_pow]; exact inf_le_of_left_le (F.Γ.mono (pow_mono inf_le_left))
  have near := H.le_rk_map_Γ (B := X.prod ((F.Γ (G.K α)).pow ι)) (by in_class) (by in_class) (f.comp .fst + .snd)
  rw [Lax.map_prod, map_fibre, map_fibre, H.Γ_const (X := pow ι _) (by in_class) (by in_class), ht_prod b (by in_class),
    Neutral.ht_eq (X := pow ι _) (by in_class), add_zero] at near
  grw [sub] at h; clear sub i
  generalize H.K (Z.adj χ) = P, (G.K α ⊓ G.T w').pow ι = K at *
  have far := mul_le_mul_of_nonneg_left (excess_mono₃ h low) F.width_pos.le
  rw [excess_of_ge₂ (inf_le_inf_right _ (F.Γ.mono le_sup_left)), mul_sub, F.rk_Γ_T oK l, F.rk_Γ_T (by in_class) l] at far
  have q' : IsSubbundlePair K (K ⊔ A ⊓ P.pow ι) := ⟨q.1, by have := q.1; have := q.2; in_class, le_sup_left⟩
  have slopes := (adds_sup_inf_pow q bP iK iA).symm.h0_le up w
  rw [rk_bot, sub_zero, neg_add_eq_sub] at slopes
  rw [div_le_comm₀ p H.width_pos] at wide
  unfold exc at *
  linear_combination mul_le_mul_of_nonneg_left near F.width_pos.le + far + wide + h0_subadd (isSubbundlePair_bot q.1) q' w + slopes +
    mul_le_of_le_one_left (h0_nonneg q (w - mass χ)) (rk_le_one P)

variable (c) in
private theorem exists_within (h : OpenProfile ψ) (p : 0 < η) : ∃ χ, c.square.Fin χ ∧ Within χ ψ ∧ χ ≤ ψ ∧ mass ψ - η < mass χ := by
  obtain ⟨n, l⟩ := (h.1.tendsto_mass.eventually_const_lt (sub_lt_self _ p)).exists
  obtain ⟨φ, w, m, -⟩ := (h.2 n).exists_within (sub_pos.2 l)
  obtain ⟨χ, e, w₁, w₂⟩ := c.square.exists_elementary w (h.2 n)
  exact ⟨χ, e.fin, w₂.mono (h.1.cut_le n), (w₂.le (h.2 n)).trans (h.1.cut_le n), by linarith [mass_mono w.1 w₂.1 (w₁.le e.isOpen)]⟩

open MeasureTheory in
theorem _root_.GaussianFoundations.Points.Profile.exists_smooth_tendsto (h : Profile ψ) (lie : Z.Lie) :
    ∃ f : ℕ → Z → ℝ, (∀ n, Smooth (f n)) ∧ Tendsto (fun n => Z.dist₁ (f n) ψ) atTop (𝓝 0) := by
  suffices k : ∀ η > 0, ∃ f, Smooth f ∧ Z.dist₁ f ψ ≤ 3 * η by
    choose f s l using fun n : ℕ => k (1 / (n + 1)) (by positivity)
    exact ⟨f, s, squeeze_zero (fun _ => dist₁_nonneg) l (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ))⟩
  intro η p
  obtain ⟨n, l₁⟩ := (h.tendsto_dist₁.eventually_le_const p).exists
  obtain ⟨g, q, co, -, l₂⟩ := (h.cut n).exists_continuous isOpen_univ (Set.subset_univ _) p
  obtain ⟨ε, ε₀, small⟩ := exists_pos_mul_lt p (volume.real (tsupport g))
  obtain ⟨f, s, -, -, l⟩ := exists_smooth_lt lie co q.3 q.1 ε₀
  have l₃ : Z.dist₁ f g ≤ ε * volume.real (tsupport g) := by
    rw [dist₁, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g) fun z m => by
      rw [abs_eq_zero, sub_eq_zero]; exact (l z).1.antisymm ((image_eq_zero_of_notMem_tsupport m).trans_le (s.nonneg z))]
    exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const q.3.measure_lt_top fun z _ => by
      rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [l z])
  refine ⟨f, s, ?_⟩
  grw [dist₁_triangle s.profile.2 q.2 h.2, dist₁_triangle q.2 (h.cut n).2 h.2, dist₁_comm g]; linarith

variable [c.Spectral] [c.spectrum.Growth]

private theorem Setting.excess_le_h0₂ (s : Setting F G R ϑ w) (o : F.Off Y) (b : Bdl Y) (q : Smooth φ) (p : 0 < η) : ∀ᶠ α in c.square.thin, ∀ u,
    F.width * exc (F.Γ Y ⊓ (F.K (R + φ) ⊓ F.T (w + mass R)).pow ι ⊓ (G.narrow 0 ϑ w α u).pow ι ⊔
        G.Γ Y ⊓ (G.K φ ⊓ G.T w).pow ι ⊓ (F.narrow R ϑ w α u).pow ι) ((F.Γ (G.K α)).pow ι) ≤
      h0 ((G.K α ⊓ G.T w).pow ι) ((G.K α ⊓ G.T w).pow ι ⊔ (Y ⊓ (G.T w).pow ι ⊔ G.Γ Y ⊓ (G.T w).pow ι)) (4 * η - mass φ) := by
  obtain ⟨d, r, t, m, pos, l, -⟩ := s
  obtain ⟨v, v₀, lt⟩ := exists_between (max_lt pos (sub_lt_self w p))
  rw [max_lt_iff] at v₀
  have tv := t.smul v₀.1.le
  obtain ⟨R', fR, -, lR, mR⟩ := exists_within c r.isOpen p
  obtain ⟨φ', fφ, wφ, lφ, mφ⟩ := exists_within c q.isOpen p
  obtain ⟨ϑ', fϑ, wϑ, lϑ, mϑ⟩ := exists_within c tv.isOpen p
  obtain ⟨δ, δ₀, lead₁⟩ := leading_shift c wϑ tv.isOpen
  obtain ⟨δ', δ₀', lead₂⟩ := leading c wφ q.isOpen
  filter_upwards [c.square.eventually_diagonal δ₀, c.square.eventually_diagonal δ₀', c.square.eventually_mass_le (sub_pos.2 lt)] with α a a' small u
  have bK : Bdl (G.K α) := G.K_eq a.fin.profile ▸ G.factor.bundle_kernel_of_finite a.fin
  have tu := (t.smul (show 0 ≤ w - mass α by linarith [v₀.1])).shift u
  have lu : Z.shift u (v • ϑ) ≤ Z.shift u ((w - mass α) • ϑ) := fun z => mul_le_mul_of_nonneg_right (by linarith) (t.nonneg _)
  have fu := (fϑ.shift u).1
  have fin := (Square.Subadditive.out (Square.Subadditive.out fR fφ).1 fu).1
  have sub : IsSubbundlePair ((G.K α ⊓ G.T w).pow ι) ((G.K α ⊓ G.T w).pow ι ⊔ (Y ⊓ (G.T w).pow ι ⊔ G.Γ Y ⊓ (G.T w).pow ι)) :=
    ⟨by in_class, by in_class, le_sup_left⟩
  have := F.bundle_kernel (r.add q); have := G.bundle_kernel q; have := F.bundle_kernel (r.add tu); have := G.bundle_kernel tu
  simp only [narrow, zero_add, mass_zero, add_zero]
  rw [Lin.Sub.sup_eq_map]
  refine (excess_le_h0 (Y := Y) d fin l (by in_class) sub (by simp [pow_inf]) (by in_class) (by in_class) fun H d₁ d₂ oY => ?_).trans (h0_mono sub ?_)
  · have anti {ψ χ} (p : Profile ψ) (q : c.square.Fin χ) (l : R' + φ' + Z.shift u ϑ' ≤ ψ + χ) :
        G.K (0 + α) ⊔ H.K (Z.adj ψ + Z.shift 1 (Z.adj χ)) ≤ G.K α ⊔ H.K (Z.adj (R' + φ' + Z.shift u ϑ')) := by
      grw [zero_add, shift_one, ← adj_add, H.K_anti fin.adj.profile.profile (p.add q.profile.profile).adj (adj_mono l)]
    rw [Lax.map_prod, ← Lin.Sub.sup_eq_map, third d d₁ d₂ oY (r.add q).isOpen, inf_right_comm (G.Γ Y)]
    nth_rw 1 [← F.Γ_const (G.const_Γ Y) (by in_class), third d d₁ d₂ (by in_class) (r.add tu).isOpen]
    refine sup_le ?_ ?_ <;> refine inf_le_inf_right _ (F.Γ.mono (inf_le_inf (by order) (pow_mono ?_)))
    · grw [← anti (r.add q).profile fu (add_le_add (add_le_add lR lφ) le_rfl), ← lead₁ d₂ u a.thin .zero (r.add q).profile.adj,
        G.K_anti (tv.shift u).profile tu.profile lu, K_zero, inf_top_eq]
    · grw [← anti (r.add tu).profile fφ (add_right_comm R' .. ▸ add_le_add (add_le_add lR (le_trans (fun _ => lϑ _) lu)) le_rfl),
        ← lead₂ d₂ a'.thin .zero (r.add tu).profile.adj, K_zero, inf_top_eq]
  · rw [mass_add (fR.profile.add fφ.profile) fu.profile, mass_add fR.profile fφ.profile, mass_shift]
    rw [mass_smul, m] at mϑ; linarith [v₀.2]

private theorem Setting.near_smooth (s : Setting F G R ϑ w) (o : F.Off Y) (o' : G.Off Y) (b : Bdl Y) (q : Smooth φ) :
    Near F G R ϑ w (F.Γ Y ⊓ (F.K (R + φ) ⊓ F.T (w + mass R)).pow ι) (G.Γ Y ⊓ (G.K φ ⊓ G.T w).pow ι) := by
  have d := s.disjoint; have pF := F.width_pos; have pG := G.width_pos
  have o₁ : On G.sitesᶜ (F.Γ Y ⊓ (F.K (R + φ) ⊓ F.T (w + mass R)).pow ι) := by in_class
  have o₂ : On F.sitesᶜ (G.Γ Y ⊓ (G.K φ ⊓ G.T w).pow ι) := by in_class
  refine ⟨o₁, o₂, fun η p => ?_⟩
  obtain ⟨θ, θ₀, small⟩ := exists_pos_mul_lt (show 0 < η * F.width / 4 by positivity) ((1 + 5 * Nat.card ι) / G.width)
  obtain ⟨B, price⟩ := exists_hp_le Y (w - mass φ + 4 * θ) θ₀
  obtain ⟨θ', θ₀', small'⟩ := exists_pos_mul_lt (show 0 < η * F.width / 4 by positivity) |B|
  obtain ⟨δ, δ₀, values⟩ := values o' θ₀'
  grw [h0_le_add' Y (v := w - mass φ) (by linarith), add_sub_cancel_left, rk_le_card Y] at price
  filter_upwards [s.eventually, s.excess_le_h0₂ o b q θ₀, G.factor.jets s.pos s.le' θ₀, c.square.eventually_diagonal δ₀] with α n le ⟨_, _, jets⟩ a u
  have pα := a.mass_pos
  have r := G.factor.rk_jets a.fin.profile n.lt.le s.le'
  simp only [← G.K_eq a.fin.profile, factor_T, factor_width] at jets r
  have i {Q : L.Sub Unit} (h : On G.sites Q) : Indep Q Y := On.indep_compl h o'.2
  have up := SmoothingHypothesisPrice.pow c.prices (A := Y) (Y' := G.K α ⊓ G.T w) (Y := G.T w) (X := (G.K α ⊓ G.T w).pow ι ⊔ (Y ⊓ (G.T w).pow ι ⊔ G.Γ Y ⊓ (G.T w).pow ι))
    (G.K_eq a.fin.profile ▸ G.factor.subq_K_inf_T (G.factor.bundle_kernel_of_finite a.fin) w) (i (by in_class)) (i (by in_class)) le_sup_left (by simp [pow_inf])
    B (-w) (w - mass φ + 4 * θ)
  have ex : exc ((G.K α ⊓ G.T w).pow ι ⊔ (Y ⊓ (G.T w).pow ι ⊔ G.Γ Y ⊓ (G.T w).pow ι)) ((G.K α ⊓ G.T w).pow ι ⊔ Y) ≤ θ' * mass α := by
    grw [← sup_assoc, excess_sup_le₂, excess_eq_zero₂.2 (sup_le_sup_left inf_le_left _), zero_add, ← values 1 α a.thin, c.tr_one, sup_comm,
      ← pow_sup_inf (i (by in_class)).symm (i (by in_class)).symm, ← excess_inf_right_le (G.Γ Y) _ ((G.T w).pow ι)]
    exact excess_mono₃ le_rfl (by order)
  grw [jets, r, price, ex] at up
  replace le := (le u).trans (up.trans_eq' (by congr 1; ring))
  have e₁ := F.rk_Γ_K o (s.smooth.add q).profile s.le; have e₂ := G.rk_Γ_K o' q.profile s.le'
  rw [s.smooth.profile.mass_add q.profile, ← sub_sub, add_sub_cancel_right] at e₁
  have r₁ := rk_inf_pow (On.indep_compl (on_narrow (R := 0) (ϑ := ϑ) (w := w) (α := α) (u := u) le_rfl) o₁).symm
  have r₂ := rk_inf_pow (On.indep_compl (on_narrow (R := R) (ϑ := ϑ) (w := w) (α := α) (u := u) le_rfl) o₂).symm
  have e {X X' D : L.Sub ι} (z : X ⊓ D = ⊥) (z' : X' ⊓ D = ⊥) : dist (X ⊔ D) (X' ⊔ D) = 2 * exc (X ⊔ X') D - rk X - rk X' := by
    have k := rk_sup_add_inf X D; have k' := rk_sup_add_inf X' D
    simp only [z, z', rk_bot] at k k'
    rw [dist_eq_two_mul_excess, exc, exc, ← sup_sup_distrib_right]; linarith
  rw [mul_comm, ← eq_div_iff (by positivity)] at e₁ e₂
  rw [e (by rw [inf_assoc, ← pow_inf, n.inf₂]; simp) (by rw [inf_assoc, ← pow_inf, n.inf₁]; simp), r₁, r₂, n.rk₁, n.rk₂, e₁, e₂]
  grw [(le_div_iff₀' pF).2 le]
  have k := mul_le_mul_of_nonneg_left (add_le_add small.le small'.le) (show 0 ≤ 2 * mass α / F.width by positivity)
  linear_combination k + η * mass α * div_self pF.ne'

theorem Setting.near (s : Setting F G R ϑ w) (o : F.Off Y) (o' : G.Off Y) (q : Profile φ) :
    Near F G R ϑ w (F.Γ Y ⊓ (F.K (R + φ) ⊓ F.T (w + mass R)).pow ι) (G.Γ Y ⊓ (G.K φ ⊓ G.T w).pow ι) := by
  obtain ⟨f, smooth, t⟩ := q.exists_smooth_tendsto (Zeros.Spectrum.Growth.lie c.spectrum)
  have k {H : Axis c} {v} (o : H.Off Y) (l : H.width ≤ v) : H.Off (peak Y v) ∧ H.Γ (peak Y v) = H.Γ Y :=
    ⟨⟨c.alg_peak o.1 _, on_peak o.2 _⟩, (H.Γ.mono (peak_le ..)).antisymm ((H.Γ_peak o).ge.trans (H.Γ.mono (peak_mono Y l)))⟩
  have a := k o (le_max_left _ G.width); have b := k o' (le_max_right F.width _)
  rw [← a.2, ← b.2]
  have lim {K : ℕ → L.Sub Unit} {K₀} {X : L.Sub ι} {T} (t : Tendsto K atTop (𝓝 K₀)) : Tendsto (fun n => X ⊓ (K n ⊓ T).pow ι) atTop (𝓝 (X ⊓ (K₀ ⊓ T).pow ι)) :=
    (Continuous.tendsto (f := fun K => X ⊓ (K ⊓ T).pow ι) (by fun_prop) _).comp t
  exact s.near_of_tendsto (fun n => s.near_smooth a.1 b.1 (subbundle_peak ..) (smooth n))
    (lim (F.tendsto_K (fun n => (s.smooth.add (smooth n)).profile) (s.smooth.profile.add q) (by simpa [dist₁] using t)))
    (lim (G.tendsto_K (fun n => (smooth n).profile) q t))

theorem dist_diagonal (d : Disjoint F.sites G.sites) (r : Smooth R) (t : Smooth ϑ) (m : mass ϑ = 1) (pos : 0 < w) (l : w + mass R ≤ F.width)
    (l' : w ≤ G.width) (o : F.Off Y) (o' : G.Off Y) (q : Profile φ) (p : 0 < η) : ∀ᶠ α in c.square.thin, ∀ u,
      dist (F.Γ Y ⊓ (F.K (R + φ) ⊓ F.T (w + mass R)).pow ι ⊓ (G.narrow 0 ϑ w α u).pow ι ⊔ (F.Γ (G.K α)).pow ι)
        (G.Γ Y ⊓ (G.K φ ⊓ G.T w).pow ι ⊓ (F.narrow R ϑ w α u).pow ι ⊔ (F.Γ (G.K α)).pow ι) ≤ η * mass α :=
  (Setting.near ⟨d, r, t, m, pos, l, l'⟩ o o' q).le η p

end GaussianFoundations.Points.Axis
