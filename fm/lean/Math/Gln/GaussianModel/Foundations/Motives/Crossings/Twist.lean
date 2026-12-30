import Gln.GaussianModel.Foundations.Motives.Crossings.Defs
import Gln.GaussianModel.Foundations.Motives.Crossings.Excess

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {w η : ℝ} {A A' B₁ B₂ ψ : Z → ℝ}

section
variable {C : Square L Z} {F F' : Factor C} (J : C.Div)

omit [Sheaves L] in
theorem tendsto_van : Tendsto (fun G => G.width * (1 - rk (G.van J))) (wide C) (𝓝 (C.degree J)) :=
  tendsto_const_nhds.congr' ((wide_gt (C.degree J)).mono fun G l => by simp [mul_sub, G.rk_van, l.le])

variable [C.Wide] [C.Subadditive] [C.Flat]

theorem le_len_T (a : C.Fin A) (m : mass A < w) (l : w ≤ F.width) : (F.width - w) * C.degree J ≤ F.width * C.len J (F.K A) (F.T w) := by
  have t := tendsto_van J
  have t := ((t.sub (tendsto_jets (fun G => G.const_van J) t a.adj.profile)).const_mul (F.width - w)).sub (tendsto_h1_adj a m)
  simp only [sub_zero] at t
  refine le_of_tendsto t ?_
  filter_upwards [wide_disjoint F.countable] with G d
  have h₁ := F.lead (G.reg_K _) (G.bundle_kernel_of_finite a.adj) (by member) (G.const_van J) (by member) ((mass_nonneg a.profile).trans m.le) l le_rfl
  have h₂ := G.excess_le_length (F.reg_K _) (F.bundle_kernel_of_finite a) (by member) (F.const_T w) (by member) 0 J
  rw [F.T_width, inf_top_eq, ← Factor.symm d a.1, sup_comm, exc] at h₁
  rw [G.van_zero, inf_top_eq, zero_add] at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ G.width_pos.le, mul_le_mul_of_nonneg_left h₂ F.width_pos.le]

theorem embed (d : Disjoint F.sites F'.sites) (f : C.Fin ψ) (hη : 0 < η) : ∀ᶠ α in C.thin, ∀ w, mass ψ + mass α < w → w ≤ F.width →
    mass α * (C.degree J - η) ≤ F.width * C.len J (F.K ψ ⊓ F.T w) (F'.Γ (F.K α)) := by
  obtain ⟨χ, wi, -, m⟩ := f.1.exists_within hη
  obtain ⟨δ, q, lead⟩ := Factor.leading (C := C) wi f.1
  filter_upwards [C.eventually_diagonal q] with α a w lt l
  have t := tendsto_van J
  have t' := (((t.sub (tendsto_jets (fun G => by member) t wi.1.adj)).sub_const η).const_mul (mass α)).sub (tendsto_h1_adj (w := w - mass α) f (by linarith))
  simp only [sub_zero] at t'
  refine le_of_tendsto t' ?_
  filter_upwards [wide_disjoint F.countable, wide_disjoint F'.countable] with G e₁ e₂
  have := F.width_pos
  grw [← G.excess_le_length (B := F.K ψ ⊓ F.T w) (by member) (F.bundle_kernel_inf_truncation f l).1 (by member) (F'.const_Γ (F.K α)) (by member) 0 J, G.van_zero, inf_top_eq, zero_add]
  have cN := G.const_van J
  have oN : On F.sitesᶜ (G.van J) := by member
  have oN' : On F'.sitesᶜ (G.van J) := by member
  have eE : G.Γ (F.K ψ ⊓ F.T w) = F.Γ (G.K (Z.adj ψ)) ⊓ F.T w := by rw [G.Γ_inf, G.Γ_eq (F.T w), Factor.symm e₁ f.1]
  have le : G.Γ (F.K ψ ⊓ F.T w) ≤ F.K α ⊔ G.K (Z.adj χ) := (G.Γ_mono inf_le_left).trans (by simpa using lead e₁ a.thin .zero .zero)
  have cE := G.const_Γ (F.K ψ ⊓ F.T w)
  have oE : On F'.sitesᶜ (G.Γ (F.K ψ ⊓ F.T w)) := by member
  generalize G.van J = N, G.Γ (F.K ψ ⊓ F.T w) = E at *
  have r₁ : rk (E ⊓ (N ⊔ F'.Γ (F.K α))) ≤ rk (E ⊓ (N ⊔ F.K α)) := by
    have := h0_bot_le (Class.inf _ (C.subbundle_of_const cE) (Class.sup _ (C.subbundle_of_const cN) (F.bundle_kernel_of_finite a.fin))) F'.width_pos.le
    rw [← F'.rk_Γ (E ⊓ (N ⊔ F.K α)), F'.Γ_inf, F'.Γ_eq E, F'.Γ_sup_const (F.indep' (A := N) (B := F.K α))] at this
    exact le_of_mul_le_mul_left this F'.width_pos
  have r₂ : exc E (F.K α) + (1 - rk (F.K α)) * (rk (G.K (Z.adj χ) ⊔ N) - rk N - rk (G.K (Z.adj χ))) ≤ exc E (F'.Γ (F.K α) ⊔ N) := by
    have := excess_sup_right_le (F.K α ⊔ G.K (Z.adj χ)) (E ⊔ F.K α) N
    rw [excess_of_ge₂ (sup_le le le_sup_left), excess_of_ge₂ (sup_le_sup_right (sup_le le le_sup_left) _), sup_assoc, sup_assoc,
      (F.indep (A := F.K α) (B := G.K (Z.adj χ) ⊔ N)).rk_sup, (F.indep (A := F.K α) (B := G.K (Z.adj χ))).rk_sup] at this
    rw [sup_comm N, sup_comm N] at r₁
    rw [excess_eq_rank_sub_rank_inf₂ E (_ ⊔ _), exc]; linarith [rk_sup_add_inf E (F.K α ⊔ N), (F.indep (A := F.K α) (B := N)).rk_sup]
  have r₃ : mass α * rk (G.K (Z.adj ψ)) - h1 ⊥ (G.K (Z.adj ψ)) (w - mass α) ≤ F.width * exc E (F.K α) := by
    rw [excess_eq_rank_sub_rank_inf₂, eE, inf_right_comm, mul_sub, F.rk_Γ_T (G.K (Z.adj ψ)) l, F.rk_Γ_K (G.K (Z.adj ψ)) a.fin.profile l, h0_eq, h0_eq]
    linarith [h1_nonneg (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj)) w]
  have r₄ : F.width * (1 - rk (F.K α)) = mass α := by
    rw [mul_sub, F.rk_K a.fin.profile, max_eq_left (by linarith [mass_nonneg f.profile])]; ring
  have r₅ : G.width * rk (G.K (Z.adj χ)) ≤ G.width * rk (G.K (Z.adj ψ)) + η := by
    rw [G.rk_K wi.1.adj, G.rk_K f.adj.profile, mass_adj, mass_adj]; grind
  have r₂ := mul_le_mul_of_nonneg_left r₂ F.width_pos.le
  grw [mul_add, ← r₃, ← mul_assoc, r₄] at r₂
  linarith [mul_le_mul_of_nonneg_left r₂ G.width_pos.le, mul_le_mul_of_nonneg_left r₅ a.mass_pos.le]

end

variable [Places L] {J : L.Place → ℝ}

theorem compare {D X₁ X₂ Y₁ Y₂ U V : L.Sub Unit} (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (d : Bdl D) (x₁ : Bdl X₁) (x₂ : Bdl X₂)
    (y₁ : Bdl Y₁) (y₂ : Bdl Y₂) (u : Bdl U) (v : Bdl V) (u₁ : X₁ ≤ U) (u₂ : X₂ ≤ U) (v₁ : Y₁ ≤ V) (v₂ : Y₂ ≤ V) :
    lenMod J (sheaf X₁ ⊔ sheaf X₂) ≤ lenMod J (sheaf Y₁ ⊔ sheaf Y₂) + (rk U * (∫ v, J v) - excMod J U D) +
      2 * (rk V * (∫ v, J v) - excMod J V D) + (∫ v, J v) * ((exc (X₁ ⊔ Y₁) D - rk Y₁) + (exc (X₂ ⊔ Y₂) D - rk Y₂)) := by
  have near {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (l : Y ≤ V) (H) (l' : sheaf Y ⊔ sheaf D ≤ H) :
      lenMod J (sheaf X ⊔ H) - lenMod J H ≤ rk V * (∫ v, J v) - excMod J V D + (∫ v, J v) * (exc (X ⊔ Y) D - rk Y) := by
    have h₁ := lenMod_sup_sub_le i (le_sup_right (a := sheaf X) (b := sheaf Y ⊔ sheaf D)) H
    have h₂ := lenMod_le_rk i p (sheaf X ⊔ (sheaf Y ⊔ sheaf D))
    rw [sup_assoc, sup_eq_right.2 l'] at h₁
    rw [Hom.map_sup, Hom.map_sup, sat_sheaf x, sat_sheaf y, sat_sheaf d] at h₂
    rw [exc, sup_assoc, excMod_eq i p v d]
    linarith [lenMod_sup_sub_le i (sheaf_mono v l) (sheaf D), lenMod_sheaf p v, lenMod_sheaf p y]
  linarith [near x₁ y₁ v₁ (sheaf X₂ ⊔ (sheaf Y₁ ⊔ sheaf Y₂ ⊔ sheaf D)) (by order), near x₂ y₂ v₂ (sheaf Y₁ ⊔ sheaf Y₂ ⊔ sheaf D) (by order),
    lenMod_sup_le i (sheaf Y₁ ⊔ sheaf Y₂) (sheaf D), lenMod_sup_sub_le i (sup_le (sheaf_mono u u₁) (sheaf_mono u u₂)) (sheaf D),
    lenMod_sheaf p u, lenMod_sheaf p d, excMod_eq i p u d,
    lenMod_mono i (show sheaf X₁ ⊔ sheaf X₂ ⊔ sheaf D ≤ sheaf X₁ ⊔ (sheaf X₂ ⊔ (sheaf Y₁ ⊔ sheaf Y₂ ⊔ sheaf D)) by order)]

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {F F' : Factor c.square}

theorem twist (d : Disjoint F.sites F'.sites) (j : c.Regular J) (a : c.square.Fin A) (a' : c.square.Fin A') (b₁ : c.square.Fin B₁)
    (b₂ : c.square.Fin B₂) (m₁ : mass B₁ < w) (m₂ : mass B₂ < w) (l : mass A + w ≤ F.width) (l' : mass A' + w ≤ F'.width) :
    F.width * lenMod J (cr F A B₁ B₂ (mass A + w)) ≤ F'.width * lenMod J (cr F' A' B₁ B₂ (mass A' + w)) := by
  have em {ψ η} := embed (ψ := ψ) (η := η) (C := c.square) ⟨J, j⟩ d; have em' {ψ η} := embed (ψ := ψ) (η := η) (C := c.square) ⟨J, j⟩ d.symm
  have n₁ := mass_nonneg b₁.profile; have pw := F.width_pos; have pw' := F'.width_pos
  rw [← sub_nonpos]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => η * ((F.width + 2 * F'.width) * ((∫ v, J v) + 1) + 8 * ∫ v, J v))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < w by linarith)] with η ⟨hη, lt⟩
  obtain ⟨V, v, mV⟩ : ∃ V, c.square.Fin V ∧ mass V = w - η := by
    obtain ⟨α, a⟩ := (c.square.eventually_diagonal one_pos).exists
    exact ⟨_, (a.fin.smul (div_pos (sub_pos.2 lt) a.mass_pos).le).1, by simp [a.mass_pos.ne']⟩
  have mv := mass_add a.profile v.profile; have mv' := mass_add a'.profile v.profile
  have cl {B} (b : c.square.Fin B) (m : mass B ≤ w) := close d (fin_add a b) (fin_add a' v) (fin_add a v) (fin_add a' b) (by abel)
    (by linarith [mass_add a.profile b.profile]) l (by linarith [mass_nonneg a'.profile]) l' hη
  obtain ⟨α, ⟨⟨g, sm⟩, em, em'⟩, c₁, c₂⟩ := ((((c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le (ε := η / (1 + η)) (by positivity))).and
    ((em (fin_add a v) hη).and (em' (fin_add a' v) hη))).and ((cl b₁ m₁.le).and (cl b₂ m₂.le))).exists
  rw [le_div_iff₀ (by positivity)] at sm; rw [Factor.symm d g.fin.1, g.adj] at em
  have pα := g.mass_pos; have pp := mul_pos pα hη
  have cut (F : Factor c.square) {A} (a : c.square.Fin A) (l : mass A + w ≤ F.width) {D}
      (em : ∀ w, mass (A + V) + mass α < w → w ≤ F.width → mass α * ((∫ v, J v) - η) ≤ F.width * excMod J (F.K (A + V) ⊓ F.T w) D) :
      ∃ U, Bdl U ∧ On F.sites U ∧ U ≤ F.K (A + V) ⊓ F.T (mass A + w) ∧ F.width * rk U = mass α * (1 + η) ∧
        F.width * (rk U * (∫ v, J v) - excMod J U D) ≤ mass α * η * ((∫ v, J v) + 1) := by
    have le : mass (A + V) + mass α * (1 + η) ≤ mass A + w := by linarith [mass_add a.profile v.profile]
    have r := F.rk_K_T (fin_add a v).profile (le.trans l); rw [add_sub_cancel_left, max_eq_left (by positivity)] at r
    refine ⟨_, (F.bundle_kernel_inf_truncation (fin_add a v) (le.trans l)).1, by member, inf_le_inf_left _ (F.T_mono le), r, ?_⟩
    rw [mul_sub, ← mul_assoc, r]; linarith [em _ (by linarith) (le.trans l)]
  obtain ⟨U, u, o, le, r, e⟩ := cut F a l em
  obtain ⟨U', u', o', le', r', e'⟩ := cut F' a' l' em'
  have bd {B} (b : c.square.Fin B) := (F.bundle_kernel_inf_truncation (fin_add a b) l).1; have bd' {B} (b : c.square.Fin B) := (F'.bundle_kernel_inf_truncation (fin_add a' b) l').1
  have cmp := compare j.integrable j.nonneg (F.neutral_Γ (F'.K α)).1 (Bdl.inf (bd b₁) u') (Bdl.inf (bd b₂) u') (Bdl.inf (bd' b₁) u)
    (Bdl.inf (bd' b₂) u) u' u inf_le_right inf_le_right inf_le_right inf_le_right
  have prod (F F' : Factor c.square) (d : Disjoint F.sites F'.sites) {U φ ψ w} (u : Bdl U) (o : On F'.sites U)
      (b : Bdl (F.K φ ⊓ F.T w)) (b' : Bdl (F.K ψ ⊓ F.T w)) : lenMod J (sheaf (F.K φ ⊓ F.T w ⊓ U) ⊔ sheaf (F.K ψ ⊓ F.T w ⊓ U)) =
        rk U * lenMod J (sheaf (F.K φ ⊓ F.T w) ⊔ sheaf (F.K ψ ⊓ F.T w)) := by
    have k φ := lies_sheaf (Class.inf _ (F.on_K φ) (F.on_T w))
    have ap := Lies.apart (Class.sup _ (k φ) (k ψ)) (lies_sheaf o) d
    rw [sheaf_inf b u, sheaf_inf b' u, ← sup_inf_sheaf F.sites _ _ U (k φ) (k ψ) (On.compl o d), ← mul_sheaf ap, mul_comm]
    exact lenMod_sheaf_smul u ap.symm J
  rw [prod F F' d u' o' (bd b₁) (bd b₂), prod F' F d.symm u o (bd' b₁) (bd' b₂)] at cmp
  have near {B X D} (b : c.square.Fin B) (m : mass B ≤ w) (c : F'.width * (F.width * exc (X ⊓ (F'.K (A' + V) ⊓ F'.T (mass A' + w)) ⊔
      F.K (A + V) ⊓ F.T (mass A + w) ⊓ (F'.K (A' + B) ⊓ F'.T (mass A' + w))) D) ≤
        mass α * (mass A + w + (mass A' + w) - (mass (A + B) + mass (A' + V)) + 3 * η)) :
      F'.width * (F.width * (exc (X ⊓ U' ⊔ F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U) D - rk (F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U))) ≤ mass α * η * 4 := by
    grw [← le, ← le', inf_comm U, mv', mV, mass_add a.profile b.profile] at c
    have k := F'.rk_K_T (fin_add a' b).profile l'
    rw [mass_add a'.profile b.profile, max_eq_left (by linarith)] at k
    rw [(On.indep (Class.inf _ (F'.on_K _) (F'.on_T _)) o d.symm).rk_inf]
    linarith [congrArg₂ (· * ·) k r, mul_le_mul_of_nonneg_left m pp.le]
  have : 0 ≤ ∫ v, J v := integral_nonneg_of_ae j.nonneg
  refine le_of_mul_le_mul_left ?_ (show 0 < mass α * (1 + η) by positivity)
  linear_combination F.width * F'.width * cmp + F.width * e' + 2 * F'.width * e + (∫ v, J v) * near b₁ m₁.le c₁ +
    (∫ v, J v) * near b₂ m₂.le c₂ - F.width * lenMod J (cr F A B₁ B₂ (mass A + w)) * r' +
    F'.width * lenMod J (cr F' A' B₁ B₂ (mass A' + w)) * r + mass α * η * ((F.width + 2 * F'.width) * ((∫ v, J v) + 1) + 8 * ∫ v, J v) * hη.le

variable (F)

theorem K_sup_T (a : IsProfile A) (m : mass A ≤ w) (l : w ≤ F.width) : F.K A ⊔ F.T w = ⊤ := F.eq_of_le le_top <| by
  have := congrArg (F.width * ·) (rk_sup_add_inf (F.K A) (F.T w))
  simp [mul_add, F.rk_K a, F.rk_T l, F.rk_K_T a l, m, m.trans l, (mass_nonneg a).trans m] at this ⊢; linarith

theorem clean_T (a : c.square.Fin A) (m : mass A < w) (l : w ≤ F.width) (v) : Clean (F.K A) (F.T w) v := by
  have t : (c.Reg ⊓ Bdl) (F.T w) := ⟨c.square.const_reg (F.const_T w), (F.neutral_T w).1⟩
  have e : exc (F.K A) (F.T w) = exc ⊤ (F.T w) := by rw [exc, exc, K_sup_T F a.profile m.le l, top_sup_eq]
  have k v : Clean ⊤ (F.T w) v := .symm (.of_le le_top)
  have := excAt_of_excMod c (X := F.K A) ⟨F.reg_K A, F.bundle_kernel_of_finite a⟩ t (Class.top _) t one_pos one_pos (by rw [e]) (fun J j => by
    rw [one_mul, one_mul, excMod_of_clean j.nonneg (.of_forall fun v _ => k v)]
    refine (e ▸ excMod_le_exc_mul_integral j.integrable j.nonneg _ _).antisymm (le_of_mul_le_mul_left (.trans (le_of_eq ?_) (le_len_T (C := c.square) ⟨J, j⟩ a m l)) F.width_pos)
    rw [← mul_assoc]; congr 1
    simp [exc, mul_sub, F.rk_T l, (mass_nonneg a.profile).trans m.le]) v 0
  exact e.trans_le ((k v).trans (by linarith))

theorem rk_K_eq (a : IsProfile A) (m : mass A ≤ F.width) : F.width * rk (F.K A) = F.width - mass A := by rw [F.rk_K a, max_eq_left (sub_nonneg.2 m)]

theorem excAt_twist (F' : Factor c.square) (a : c.square.Fin A) (a' : c.square.Fin A') (b₁ : c.square.Fin B₁) (b₂ : c.square.Fin B₂)
    (m : mass A + mass (B₁ ⊔ B₂) < F.width) (m' : mass A' + mass (B₁ ⊔ B₂) < F'.width) (v x) :
    F.width * excessAtDepth (F.K (A + B₁)) (F.K (A + B₂)) v x = F'.width * excessAtDepth (F'.K (A' + B₁)) (F'.K (A' + B₂)) v x := by
  suffices ∀ (F : Factor c.square) {A}, c.square.Fin A → mass A + mass (B₁ ⊔ B₂) < F.width → ∀ᶠ G in wide c.square,
      F.width * excessAtDepth (F.K (A + B₁)) (F.K (A + B₂)) v x = G.width * excessAtDepth (G.K B₁) (G.K B₂) v x from
    ((this F a m).and (this F' a' m')).exists.elim fun _ h => h.1.trans h.2.symm
  intro F A a m
  obtain ⟨w, e⟩ : ∃ w, mass A + w = F.width := ⟨_, add_sub_cancel ..⟩
  filter_upwards [wide_disjoint F.countable, wide_gt w] with G d l
  have b := (b₁.lattice b₂).1
  have m : mass (B₁ ⊔ B₂) < w := by linarith
  have m₁ := (mass_mono b₁.profile b.profile le_sup_left).trans_lt m; have m₂ := (mass_mono b₂.profile b.profile le_sup_right).trans_lt m
  have l' : mass (0 : Z → ℝ) + w ≤ G.width := by simpa using l.le
  have bd {F : Factor c.square} {A B} (a : c.square.Fin A) (b : c.square.Fin B) (l : mass A + w ≤ F.width) : (c.Reg ⊓ Bdl) (F.K (A + B) ⊓ F.T (mass A + w)) :=
    ⟨show c.square.Reg _ by member, (F.bundle_kernel_inf_truncation (fin_add a b) l).1⟩
  have r {F : Factor c.square} {A B} (a : c.square.Fin A) (b : c.square.Fin B) (l : mass A + w ≤ F.width) (m : mass B < w) :
      F.width * rk (F.K (A + B) ⊓ F.T (mass A + w)) = w - mass B := by simp [F.rk_K_T (fin_add a b).profile l, mass_add a.profile b.profile, m.le]
  have ex {F : Factor c.square} {A} (a : c.square.Fin A) (l : mass A + w ≤ F.width) :
      F.width * exc (F.K (A + B₁) ⊓ F.T (mass A + w)) (F.K (A + B₂) ⊓ F.T (mass A + w)) = mass (B₁ ⊔ B₂) - mass B₁ := by
    rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← F.K_sup (fin_add a b₁).profile (fin_add a b₂).profile, ← add_sup, mul_sub, r a b₁ l m₁, r a b l m]; ring
  have := excAt_of_excMod c (bd a b₁ e.le) (bd a b₂ e.le) (bd .zero b₁ l') (bd .zero b₂ l') F.width_pos G.width_pos
    ((ex a e.le).trans (ex .zero l').symm) (fun J j => by
      rw [excMod_eq j.integrable j.nonneg (bd a b₁ e.le).2 (bd a b₂ e.le).2, excMod_eq j.integrable j.nonneg (bd .zero b₁ l').2 (bd .zero b₂ l').2,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, r a b₂ e.le m₂, r .zero b₂ l' m₂,
        (twist d j a .zero b₁ b₂ m₁ m₂ e.le l').antisymm (twist d.symm j .zero a b₁ b₂ m₁ m₂ l' e.le)]) v x
  simp only [e, F.T_width, inf_top_eq, zero_add, mass_zero] at this
  have k := G.K_sup b₁.profile b₂.profile
  exact this.trans (excAt_of_excTo (fun x => by
    rw [Clean.excTo_cut_eq (k ▸ clean_T G b m l.le v) (k ▸ K_sup_T G b.profile m.le l.le)]) x)

end GaussianFoundations.Crossings
