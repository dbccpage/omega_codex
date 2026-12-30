import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.SectionsAndKernel
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.ConstantSections

noncomputable section
namespace RankTwoForms.Square.Saturated
open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {ι : Type} [Finite ι]
  {A : L.Sub ι} {χ χ' Ψ : Posn → ℝ} {δ ε : ℝ}

variable (Q) in
theorem exists_model (a : Θ.field A) (e : 0 < δ) : ∃ M : Model Q ι, On M.H.sitesᶜ A ∧ ∃ r > 0, rk (M.H.K M.ρ) = 1 - r ∧
    exc M.sum (A ⊔ (M.H.K M.ρ).pow ι) ≤ δ * r ∧ exc (A ⊔ (M.H.K M.ρ).pow ι) M.sum ≤ δ * r := by
  have d : 0 < δ / 3 := by positivity
  obtain ⟨H, ⟨C, n, r, f⟩, o⟩ := ((exists_nearly (Q := Q) a d).and (wide_off A)).exists
  obtain ⟨η, p, h⟩ := eventually_thin_iff.1 (((follows_iff H n a).1 f).and (H.fills C d))
  obtain ⟨c, -, m⟩ := Q.exists_margin η
  have g := gentle_plateauOn (U := Metric.ball 0 (η / 2)) (d := η / 2) (R := η) fun σ m => by linarith [σ.abs_fst_le, mem_ball_zero_iff.1 m]
  obtain ⟨k, pos, k₁, k₂⟩ := ((eventually_lt_nhds p).and (ContinuousAt.eventually_lt (f := fun k => c * (k * ((datum.d + 1) * (η / 2)⁻¹ ^ 2))) (g := fun _ => H.width)
    (by fun_prop) (by fun_prop) (by simpa using H.width_pos))).exists_gt
  replace g := g.smul pos.le
  have v := volOf_pos (half_pos p)
  have t : Thin η (k • plateauOn _ _) := ⟨g.profile, (mul_pos v pos).trans_le ((mass_strip (ξ := 0) v.le).ge.trans
    (mass_mono (profile_strip pos.le) g.profile (Set.indicator_le' (fun σ m => by
      rw [Pi.smul_apply, plateauOn_eq_one (U := Metric.ball 0 _) (half_pos p) ((dist_lt_of_mem_boxAt m).trans_eq (sideOf_volOf (half_pos p).le))]; simp)
        fun σ _ => g.nonneg σ))), fun σ => (mul_le_of_le_one_right pos.le (plateauOn_le_one σ)).trans k₁.le, fun {σ} n => by
      obtain ⟨y, m, l⟩ := mem_of_plateauOn (right_ne_zero_of_mul n)
      linarith [dist_triangle σ y 0, dist_zero_right σ, Metric.mem_ball.1 m]⟩
  replace m := (m g).mono k₂.le le_rfl
  generalize k • plateauOn _ _ = ρ at *
  obtain ⟨x, y⟩ := h ρ t
  obtain ⟨s, y⟩ := y.exists
  have w := H.width_pos
  have key {X Y : L.Sub ι} (h : H.jets ρ X Y ≤ δ) : exc (X ⊔ (H.K ρ).pow ι) (Y ⊔ (H.K ρ).pow ι) ≤ δ * (mass ρ / H.width) := by
    rwa [← H.sup_K_jets, Factor.jets, div_le_iff₀ t.pos, ← le_div_iff₀' w, mul_div_assoc] at h
  refine ⟨⟨H, ρ, _, m, C, n⟩, o, _, div_pos t.pos w, by linarith [H.corank_kernel_eq_mass_div_width t.1 m.mass_le], key (by linarith), key ?_⟩
  rw [jets_shift_bot H n t.1] at y
  linarith [H.jets_swap (φ := ρ) C A, H.jets_off_bot t.1 t.pos m.mass_le o]

variable [HasCopies L]

theorem Model.exists_sections (M : Model Q ι) : ∃ N : Q.Factor → L.Sub ι, (∀ᶠ F in Q.wide, M.Off F ∧ M.sec F ≤ N F ∧ Full F (N F) M.sum) ∧
    Tendsto (fun F => (F, N F)) Q.wide (Q.sectionsOf M.sum) := by
  obtain ⟨N, h⟩ := Filter.skolem.1 (show ∀ᶠ F in Q.wide, ∃ N, M.Off F ∧ M.sec F ≤ N ∧ Full F N M.sum by
    filter_upwards [wide_off M.C, Q.wide_le (M.b + 3), show ∀ᶠ F in Q.wide, Disjoint M.H.sites F.sites from ⟨0, _, M.H.countable, fun _ _ => id⟩] with F o l d
    exact (Model.Off.exists_full ⟨d, o⟩ l).imp fun _ h => ⟨⟨d, o⟩, h⟩)
  refine ⟨N, h, tendsto_iff.2 ⟨tendsto_id, fun η e => ?_⟩⟩
  filter_upwards [h, Q.wide_le (ht M.sum / η)] with F ⟨_, _, h⟩ l
  refine ⟨h.neutral, le_of_mul_le_mul_left ?_ F.width_pos, (follows_iff F h.neutral M.mem).2 (h.into η e)⟩
  linarith [Rules.le_h0_bot M.bundle_sum le_rfl F.width, (div_le_iff₀ e).1 l, h.rk]

omit [HasCopies L] in
theorem tendsto_wide : Tendsto Prod.fst (Q.sectionsOf A) Q.wide := fun _ => eventually_wide

theorem eventually_layer (a : Θ.field A) (e : 0 < ε) : ∀ᶠ α in thin, ∀ χ u, Profile χ → ∀ᶠ x in Q.sectionsOf A,
    x.1.width * dist (x.1.between χ (χ + shift u α) x.2) (x.1.between χ (χ + shift u α) (Θ.tr u A)) ≤ ε * mass α := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e 9
  obtain ⟨M, off, r, pos, rK, near, near'⟩ := exists_model Q a d
  obtain ⟨N₁, full, t₁⟩ := M.exists_sections
  have t := tendsto_sup a M.mem tendsto_id (t₁.comp tendsto_wide)
  have m := Class.sup _ a M.mem; have k : Θ.field ((M.H.K M.ρ).pow ι) := Class.pow _ (M.H.K_mem _)
  filter_upwards [M.fills_layer (mul_pos d pos), eventually_thin d] with α fill th χ u p
  have q := th.1.shift u; have := th.pos
  have add := mass_add p q; rw [mass_shift] at add
  refine (eventually_copy (P := fun x => x.1.width * dist (x.1.between χ (χ + shift u α) x.2) (x.1.between χ (χ + shift u α) (Θ.tr u A)) ≤ ε * mass α)
    a M.H.countable off ?_).mono fun x ⟨g, e, k, h⟩ => by
      rw [← (perm g).dist_eq]
      simpa only [Factor.between, Hom.map_sup, Hom.map_inf, Lax.map_pow, k, ← (Θ.tr u).map_perm g a, e] using h
  filter_upwards [eventually_wide (full.and ((wide_off A).and (Q.wide_le (mass χ + mass α + M.b)))),
    (((tendsto_jets m (p.add q)).sub (tendsto_jets m p)).comp t).eventually_le_const (lt_add_of_pos_right _ (show 0 < δ * r * mass α by positivity)),
    ((tendsto_jets a (p.add q)).sub (tendsto_jets a p)).eventually_const_le (sub_lt_self _ (mul_pos d th.pos))] with ⟨F, N⟩ ⟨⟨o, le, _⟩, o', wide⟩ hi lo oN
  dsimp only [Function.comp, id] at *
  have w := F.width_pos; have l := F.K_add_le_left p q
  have s := rk_layer F p q (by rw [mass_shift]; linarith [M.b_nonneg]); rw [mass_shift] at s
  have oA := Θ.on_tr u a o'; have oM := Θ.on_tr u M.mem o.sum; have oK := off_K (ι := ι) o.1 (shift u M.ρ)
  replace fill := fill F χ u o p (by linarith)
  rw [← (Θ.tr u).exc_apply_apply M.mem (Class.sup _ a k), PHom.map_sup _ a k, tr_K_pow _ M.margin.tame.profile] at near
  rw [← (Θ.tr u).rk_eq (M.H.K_mem _), M.H.tr_K M.margin.tame.profile] at rK
  replace near' : rk (A ⊔ M.sum) - rk M.sum ≤ _ := (excess_mono₃ le_sup_left le_rfl).trans near'
  rw [add] at hi lo
  generalize χ + shift u α = ψ at *
  replace fill := (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl (between_mono F (le.trans (le_sup_right (a := N))))) w.le).trans fill
  have i {X : L.Sub ι} (x : On M.H.sitesᶜ X) : Indep (F.between χ ψ X) (M.H.K (shift u M.ρ)) :=
    M.H.indep_K (Class.sup _ (Class.inf _ x (off_K o.1.symm _)) (off_K o.1.symm _)) _
  have x : exc (F.between χ ψ N) (F.between χ ψ (Θ.tr u A)) * r ≤ exc (F.between χ ψ (N ⊔ N₁ F)) (F.between χ ψ (Θ.tr u A ⊔ (M.H.K (shift u M.ρ)).pow ι)) := by
    rw [show r = 1 - rk (M.H.K (shift u M.ρ)) by linarith, ← excess_sup_pow₂ (i oN) (i (Θ.on_tr u a off)), between_sup F oA oK]
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero]
    refine (excess_mono₃ (between_mono F le_sup_left) ?_)
    unfold Factor.between; order
  replace x := x.trans (excess_triangle₄ _ (F.between χ ψ (Θ.tr u M.sum)) _)
  rw [excess_between_eq_mul_sub_rank F oM (Class.sup _ oA oK) l, excess_swap₂ _ (F.between χ ψ (N ⊔ N₁ F)), rk_between_off F oM l, rk_between F _ l, (Θ.tr u).rk_eq M.mem] at x
  have y : F.width * exc (F.between χ ψ N) (F.between χ ψ (Θ.tr u A)) ≤ 4 * δ * mass α := le_of_mul_le_mul_left (by
    linear_combination F.width * x + fill + hi + mass α * (near + near') + (exc (Θ.tr u M.sum) (Θ.tr u A ⊔ (M.H.K (shift u M.ρ)).pow ι) - rk M.sum) * s) pos
  rw [dist_eq_two_mul_excess, rk_between_off F oA l, rk_between F _ l, (Θ.tr u).rk_eq a]
  linear_combination 2 * y + lo + rk A * s + mass α * small

theorem excess_layer_le {K : Lin} [Tensor K] {S : Set Site} {R : K.Sub Unit} {U V Z Y : K.Sub ι} (r : On S R) (u : On Sᶜ U) (v : On Sᶜ V) (z : On Sᶜ Z)
    (l : V ≤ U) (k : Z ≤ Y) : exc U Y - exc V Y ≤ (1 - rk R) * (exc U Z - exc V Z) + exc (U ⊓ R.pow ι) (Y ⊔ V) := by
  have e X : exc U X - exc V X = exc U (X ⊔ V) := by rw [exc, exc, exc, show U ⊔ (X ⊔ V) = U ⊔ X by order, sup_comm V]; ring
  have i {X : K.Sub ι} (x : On Sᶜ X) := (On.indep_compl r x).symm
  have h := rk_sup_inf_pow (i u) (i (Class.inf _ u (Class.sup _ z v))) inf_le_left
  have t := excess_triangle₄ U (U ⊓ (Z ⊔ V) ⊔ U ⊓ R.pow ι) (Y ⊔ V)
  grw [excess_sup_le₂, excess_eq_zero₂.2 (show U ⊓ (Z ⊔ V) ≤ Y ⊔ V by order), excess_of_ge₂ (show U ⊓ (Z ⊔ V) ⊔ U ⊓ R.pow ι ≤ U by order)] at t
  rw [e, e, excess_eq_rank_sub_rank_inf₂ U (Z ⊔ V)]; linarith

theorem eventually_clean (a : Θ.field A) (p : Profile χ) (q : Profile Ψ) (l : χ ≤ Ψ) (e : 0 < ε) :
    ∀ᶠ x in Q.sectionsOf A, ∀ v, x.1.width * drop v (x.2 ⊔ (x.1.K Ψ).pow ι) ((x.1.K χ).pow ι) ≤ ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (5 * mass Ψ + Nat.card ι + 3)
  obtain ⟨M, off, r, pos, rK, near, near'⟩ := exists_model Q a d
  obtain ⟨N₁, full, t₁⟩ := M.exists_sections
  replace t₁ := t₁.comp (tendsto_wide (A := A))
  have t := tendsto_sup a M.mem tendsto_id t₁
  have dr := mul_pos d pos
  have sat {ψ η} (p : Profile ψ) (e : 0 < η) : ∀ᶠ F in Q.wide, ∀ v, F.width * drop v (N₁ F) ((F.K ψ).pow ι) ≤ η := by
    filter_upwards [eventually_drop (ι := ι) p M.b e, full] with F h f using h _ _ f.2.2 fun _ => M.slopes
  refine (eventually_copy (P := fun x => ∀ v, x.1.width * drop v (x.2 ⊔ (x.1.K Ψ).pow ι) ((x.1.K χ).pow ι) ≤ ε) a M.H.countable off ?_).mono
    fun x ⟨g, _, k, h⟩ v => by
      rw [drop, ← (perm g).excess_hom_eq]
      simpa only [drop, Hom.map_sup, ← val_perm, (perm g).map_pow, k] using h v
  let g (x : Q.Factor × L.Sub ι) (v : L.Place) ψ := x.1.width * (exc (val v ((x.1.K ψ).pow ι)) (val v (x.2 ⊔ N₁ x.1 ⊔ (x.1.K Ψ).pow ι)) -
    r * exc (val v ((x.1.K ψ).pow ι)) (val v (x.2 ⊔ (x.1.K Ψ).pow ι)))
  obtain ⟨ψ, le, p', h, close⟩ := thin_induction p q l dr (P := fun ψ => ∀ᶠ F in Q.wide, ∀ N, On M.H.sitesᶜ N → ∀ v, g (F, N) v χ ≤ g (F, N) v ψ + 2 * (δ * r) * mass ψ)
    (.of_forall fun _ _ _ _ => le_add_of_nonneg_right (mul_nonneg (by positivity) p.mass_nonneg)) (by
      filter_upwards [M.fills_layer dr, eventually_thin d] with α fill th ψ u p _ ih
      have q := th.1.shift u
      filter_upwards [ih, full, Q.wide_le (mass ψ + mass α + M.b), sat (p.add q) (mul_pos dr th.pos)] with F ih ⟨o, le, _⟩ wide sat N oN v
      have w := F.width_pos; have oK := off_K (ι := ι) o.1.symm
      replace fill := fill F ψ u o p (by linarith)
      have x := excess_layer_le (on_val v (M.H.on_K (shift u M.ρ))) (on_val v (oK _)) (on_val v (oK _)) (on_val v (Class.sup _ oN (oK Ψ)))
        ((val v).mono (pow_mono (F.K_add_le_left p q))) ((val v).mono (sup_le_sup_right (le_sup_left (b := N₁ F)) _))
      rw [← val_inf_pow v (M.H.indep_K (oK _) _), Spec.rk_eq] at x
      nth_rw 1 [← M.H.tr_K M.margin.tame.profile, (Θ.tr u).rk_eq (M.H.K_mem _), rK] at x
      rw [mass_add p q, mass_shift]
      generalize ψ + shift u α = ψ' at *
      have y : exc (val v ((F.K ψ).pow ι ⊓ (M.H.K (shift u M.ρ)).pow ι)) (val v (N ⊔ N₁ F ⊔ (F.K Ψ).pow ι) ⊔ val v ((F.K ψ').pow ι)) ≤
          exc (F.between ψ ψ' (Θ.tr u M.sum)) (F.between ψ ψ' (M.sec F)) + drop v (N₁ F) ((F.K ψ').pow ι) :=
        (excess_triangle₄ _ (val v (N₁ F ⊔ (F.K ψ').pow ι)) _).trans (add_le_add (((val v).excess_spec_le ..).trans (excess_mono₃ (by rw [M.tr_sum, Factor.between]; order)
          (by rw [Factor.between]; order))) (excess_mono₃ le_rfl (sup_le_sup_right ((val v).mono (by order)) _)))
      have := ih N oN v
      dsimp only [g] at this ⊢
      linear_combination this + F.width * (x + y) + fill + sat v)
  filter_upwards [eventually_wide (h.and (sat p dr)),
    (((tendsto_jets (Class.sup _ a M.mem) q).comp t).sub ((tendsto_jets M.mem p).comp t₁)).eventually_le_const (lt_add_of_pos_right _ dr),
    ((tendsto_jets a q).sub (tendsto_jets a p)).eventually_const_le (sub_lt_self _ d), eventually_wide (Q.wide_le (mass Ψ))] with ⟨F, N⟩ ⟨h, sat⟩ hi lo wide oN v
  replace h := h N oN v; replace sat := sat v
  dsimp only [Function.comp, id, g] at *
  have w := F.width_pos; have m := mass_mono p q l; have := p.mass_nonneg; have := q.mass_nonneg
  have s : F.width * (rk ((F.K χ).pow ι) - rk ((F.K Ψ).pow ι)) = Nat.card ι * (mass Ψ - mass χ) := by
    rw [rk_pow, rk_pow]; linear_combination Nat.card ι * (F.rk_K p (m.trans wide) - F.rk_K q wide)
  have k := F.width_mul_exc_kernel_le p' q; rw [sup_eq_right.2 le] at k
  have x := ((val v).excess_spec_le ((F.K ψ).pow ι) (N ⊔ N₁ F ⊔ (F.K Ψ).pow ι)).trans (excess_mono₃ le_rfl le_sup_right)
  have y := rk_mono (sup_le_sup_right ((val v).mono (show N₁ F ≤ N ⊔ N₁ F ⊔ (F.K Ψ).pow ι by order)) (val v ((F.K χ).pow ι)))
  have z := exc_nonneg (val v ((F.K ψ).pow ι)) (val v (N ⊔ (F.K Ψ).pow ι))
  have r₀ := rk_sup_pow (M.H.indep_K off M.ρ)
  have r₁ := (rk_le_rk_add_excess ..).trans (add_le_add_right near _); have r₂ := (rk_le_rk_add_excess ..).trans (add_le_add_right near' _)
  have r₃ := (excess_mono₃ le_sup_left le_rfl).trans near'
  rw [r₀, rK] at r₁ r₂; rw [excess_pow] at x; rw [drop_eq] at sat
  rw [drop_eq, sup_assoc, ← pow_sup, sup_of_le_right (F.K_anti p q l)]
  simp only [exc, Spec.rk_eq, sup_comm (val v ((F.K χ).pow ι))] at h hi lo k x z r₃
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination h + hi + r * lo + sat + F.width * (x + y + r * z) + (Nat.card ι : ℝ) * (k + close) + (r - 1) * s + mass Ψ * (r₁ + r₃) + mass χ * r₂ +
    δ * r * (m + 2 * mass_mono p' q le) + r * small

instance inst : Q.Saturated where
  frequently a c o h := by
    obtain ⟨_, _, _, _, _, f⟩ := (exists_of_eventually a (eventually_copy (P := fun _ => False) a c o h)).exists
    exact f
  exist := exists_of_eventually
  jets := tendsto_jets
  layer := eventually_layer
  clean a p q l e := (eventually_clean a p q l e).mono fun x h v => by
    simpa only [drop, sup_assoc x.2, ← pow_sup, sup_of_le_right (x.1.K_anti p q l)] using h v
  generates {ι _ A χ χ' Ψ ε} a p p' q l l' e := by
    filter_upwards [eventually_clean a p q (l.trans l') (half_pos e), eventually_clean a p' q l' (half_pos e)] with ⟨F, N⟩ h h' v
    replace h := h v; replace h' := h' v
    have k : (F.K χ').pow ι ≤ (F.K χ).pow ι := pow_mono (F.K_anti p p' l)
    have k' : (F.K Ψ).pow ι ≤ (F.K χ').pow ι := pow_mono (F.K_anti p' q l')
    have i : F.between χ χ' N ≤ (N ⊔ (F.K Ψ).pow ι ⊔ (F.K χ').pow ι) ⊓ (F.K χ).pow ι := by rw [Factor.between]; order
    dsimp only at *
    rw [show F.between χ Ψ N = (N ⊔ (F.K Ψ).pow ι) ⊓ (F.K χ).pow ι by rw [sup_comm, sup_inf_assoc_of_le _ (k'.trans k), sup_comm]; rfl]
    generalize N ⊔ (F.K Ψ).pow ι = Z, (F.K χ').pow ι = V, (F.K χ).pow ι = U at *
    have x := excess_inf_right_le (val v (Z ⊔ V)) (val v Z ⊔ val v V) (val v U)
    nth_rw 1 [sup_comm (val v Z), sup_inf_assoc_of_le _ ((val v).mono k), sup_comm (val v V)] at x
    have y := (excess_mono₃ (((val v).mono i).trans ((val v).inf_le ..)) le_rfl).trans ((excess_triangle₄ ..).trans (add_le_add x (excess_sup_right_le _ (val v (Z ⊓ U)) _)))
    have s := rk_sup_add_inf (val v Z) (val v U)
    rw [excess_of_ge₂ ((val v).inf_le Z U)] at y; rw [drop_eq] at h; rw [drop] at h'
    simp only [Spec.rk_eq] at s y
    have := F.width_pos
    linear_combination h + h' + F.width * (y + s - rk_sup_add_inf Z U)

end RankTwoForms.Square.Saturated
