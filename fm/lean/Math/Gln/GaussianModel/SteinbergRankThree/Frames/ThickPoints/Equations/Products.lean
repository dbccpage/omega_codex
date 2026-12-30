import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Sums
import Gln.GaussianModel.SteinbergRankThree.Generation.Modules.Layers

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology MeasureTheory

variable {G : HaarGroup} {θ : ℝ} {V : Set G}

theorem Equations.exists_margin (p : 0 < θ) (n : V ∈ 𝓝 1) : ∃ α Θ : Profile G, α ≠ 0 ∧ α ≤ Θ ∧ tsupport Θ ⊆ V ∧ Θ.peak ≤ 8 * θ ∧
    Θ.area ≤ 512 * α.area ∧ ∀ᶠ E in plateau G θ, Margin α E Θ := by
  have := plateau_neBot (G := G) p
  obtain ⟨χ, s, k, h⟩ := ((plateau_support n).and (plateau_peak.and (tendsto_share_plateau.eventually_const_lt one_half_lt_one))).exists (f := plateau G θ)
  have b (g) : χ g ≤ θ := k ▸ χ.le_peak g
  have lower {δ : ℝ} (p : 0 ≤ δ) (g) : χ.lower δ g = max (χ g - δ) 0 := by rw [lower_apply, max_eq_left p]
  have z : 0 < volume.real (tsupport χ) := measureReal_nonneg.lt_of_ne' fun e => by norm_num [e] at h
  rw [lt_div_iff₀ z] at h
  have a := le_area (ψ := χ.lower (θ / 2)) (V := {g | χ g = θ}) (half_pos p).le fun g (e : _ = _) => by rw [lower (half_pos p).le]; grind
  have q := mul_lt_mul_of_pos_left h (pow_pos p 2)
  refine ⟨χ.lower (θ / 2), (8 : ℝ) • χ, fun e => ?_, fun g => ?_, (tsupport_smul_subset ..).trans s, by simp [k], ?_, ?_⟩
  · rw [e, area_zero] at a; linarith [mul_pos (pow_pos p 2) z]
  · have := χ.nonneg g; simp; grind
  · have := χ.area_le; rw [k] at this; rw [area_smul]; norm_num; linarith
  · filter_upwards [plateau_bounds, plateau_support (χ.inside_lower (δ := θ / 4) (by positivity)).eventually_about] with E l s u x a e
    have := (s (subset_tsupport _ e.ne')).le (u * x)
    have l := l.2 x
    have b := b u
    simp at this a ⊢; grind

namespace Surface.Var
open Equations
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {E α Θ : Profile G}
  {X Y A B Y' A' : Ω.Sub Unit} {Z : Set Site} {T : Frame Ω G P} {ε c : ℝ}

theorem acts_cross (e : S.IsCell E) (a : v.field A) (b : v.field B) (x : X ≤ Y) (l : A ≤ B) :
    v.acts E Y B + v.acts E X A ≤ v.acts E Y A + v.acts E X B := by
  simpa only [sup_eq_left.2 x, inf_eq_right.2 x, sup_eq_right.2 l, inf_eq_left.2 l] using v.acts_sup_add_inf e a b Y X

theorem acts_inf_left (e : S.IsCell E) (a : v.field A') (o : On Z Y) (y : On Zᶜ Y') (o' : On Zᶜ A') :
    v.acts E (Y ⊓ Y') A' = v.acts E Y' A' * rk Y := by
  simpa only [pow_unit, inf_comm] using v.acts_inf_pow e a (Y := Y') (Q := Y) (by sites) (by sites)

theorem acts_const_mul (e : S.IsCell E) (c : v.const X) (a : v.field A) (a' : v.field A') (x : On Z X) (o : On Z A) (y : On Zᶜ Y') (o' : On Zᶜ A') :
    v.acts E (X ⊓ Y') (A ⊔ A') = v.acts E Y' A' * exc X A := by
  rw [inf_comm, sup_comm]
  simpa only [pow_unit] using v.acts_mul e a' c a y o' (by rwa [compl_compl]) (by rwa [compl_compl])

theorem acts_mul_le (e : S.IsCell E) (a : v.field A) (b : v.field B) (a' : v.field A') (oX : On Z X) (oY : On Z Y) (oA : On Z A) (oB : On Z B)
    (y : On Zᶜ Y') (o : On Zᶜ A') : v.acts E (Y ⊓ Y') (A ⊔ A') ≤ v.acts E (X ⊓ Y') (B ⊔ A') + (exc Y X + exc B A) * v.acts E Y' A' := by
  have f := Class.sup _ a a'
  have g := Class.sup _ (Class.sup _ b a) a'
  have h₀ := v.acts_mono e f f (inf_le_inf_right Y' (le_sup_left (a := Y) (b := X))) le_rfl
  have h₁ := v.acts_cross e a' f (inf_le_inf_right Y' (le_sup_right (a := Y) (b := X))) le_sup_right
  have h₂ := v.acts_cross e f g (inf_le_inf_right Y' (le_top (a := X))) (by order)
  have h₃ := v.acts_mono e g (Class.sup _ b a') (le_refl (X ⊓ Y')) (by order)
  rw [v.acts_inf_left e a' oX y o, v.acts_inf_left e a' (Class.sup _ oY oX) y o] at h₁
  rw [v.acts_const_mul e (Class.top _) a a' (Class.top _) oA y o,
    v.acts_const_mul e (Class.top _) (Class.sup _ b a) a' (Class.top _) (Class.sup _ oB oA) y o] at h₂
  simp only [exc, top_sup_eq] at h₂ ⊢; linarith

theorem excess_jets_split (m : T ∈ v.frames) (f : S.Fits T E) {C} (l : C ≤ E) (a : v.dom T A) (a' : v.dom T A') (t : On T.sitesᶜ Y) (o : On Z Y)
    (y : On Zᶜ Y') (o' : On Zᶜ A') : exc (Y ⊓ Y' ⊓ T.space) (v.jets T E (A ⊔ A')) ≤
      rk Y * exc (Y' ⊓ T.space) (v.jets T C A') + exc (Y ⊓ T.K v.pt C) (v.jets T E (A ⊔ A')) := by
  have u : On (T.sites ∪ Zᶜ)ᶜ Y := On.mono (On.inter t o) (by simp)
  have r := excess_inf_sup_of_on_compl₂ (Class.inf _ (On.inr y) (On.inl T.on_space)) (v.on_jets m (f.mono l) a' o') u (Class.bot _)
  rw [sup_bot_eq, excess_bot₂, mul_comm] at r
  refine (excess_triangle₄ _ (Y ⊓ v.jets T C A') _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [← r, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2 <;> order
  · have := v.jets_mono m f a' (Class.sup _ a a') le_sup_right
    rw [v.jets_of_le m f a' l, pow_unit, inf_comm Y, Indep.sup_inf ⟨_, v.on_jets m f a' o', u⟩ ⟨_, On.inl (T.on_K ..), u⟩]
    exact sub_le_sub_right (rk_mono (by order)) _

theorem acts_vanishes_mul (e : S.IsCell E) (p : 0 ≤ c) (l : c ≤ 1) (h : v.Vanishes ((1 - c) • E) Y A) (a : v.field A') (o : On Z Y) (y : On Zᶜ Y')
    (o' : On Zᶜ A') : v.acts E (Y ⊓ Y') (A ⊔ A') ≤ rk Y * (c ^ 2 * v.acts (c • E) Y' A') := by
  have sum : c • E + (1 - c) • E = E := by ext; simp [p, l]; ring
  have le : c • E ≤ E := fun g => by simpa [p] using mul_le_of_le_one_left (E.nonneg g) l
  obtain ⟨b, h⟩ := h
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e.1, v.fresh_dom b, v.fresh_dom a, v.fresh_off Y, v.fresh_off Y', h] with T m f b a t t' h
  have s := v.excess_jets_split m f le b a t o y o'
  have h := h (c • E) E f sum.ge
  have h₁ := v.excess_jets_eq_acts m f (Class.sup _ b a) (Class.inf _ t t')
  have h₂ := v.excess_jets_eq_acts m (f.mono le) a t'
  simp only [pow_unit] at h h₁ h₂
  rw [h₁, h₂, excess_eq_zero₂.2 (h.trans (v.jets_mono m f b (Class.sup _ b a) le_sup_left)), area_smul, max_eq_left p] at s
  exact le_of_mul_le_mul_left (by linarith) (mul_pos T.unit_pos e.pos)

theorem acts_still_mul {t : ℝ} (b : v.field B) (p : 0 < θ) (c₀ : 0 ≤ c) (c₁ : c < 1) (eq : (1 - c) * t = θ) (n : V ∈ 𝓝 1)
    (h : ∀ E : Profile G, tsupport E ⊆ V → E.peak ≤ 8 * θ → v.acts E B B ≤ ε) (a : v.field A') (cZ : Z.Countable) (o : On Z B) (y : On Zᶜ Y') (o' : On Zᶜ A') :
    ∀ᶠ E in plateau G t, v.acts E (B ⊓ Y') (B ⊔ A') ≤ c ^ 2 * v.acts (c • E) Y' A' + 514 * ε * v.acts E Y' A' := by
  obtain ⟨α, Θ, z, l, s, k, r, i⟩ := exists_margin p (inter_mem n S.nhd_mem)
  obtain ⟨s, s'⟩ := Set.subset_inter_iff.1 s
  have h₁ := h Θ s k
  have h₂ := h α ((tsupport_subset l).trans s) (peak_le.2 fun g => (l g).trans (peak_le.1 k g))
  obtain ⟨U, u, uZ, y', a'⟩ : ∃ U : Set Site, U.Countable ∧ U ⊆ Zᶜ ∧ On U Y' ∧ On U A' :=
    let ⟨U, u, y', a'⟩ := Sys.exists_sites Y' A'; ⟨U ∩ Zᶜ, u.mono Set.inter_subset_left, Set.inter_subset_right, On.inter y' y, On.inter a' o'⟩
  obtain ⟨T, m, f, -, dis⟩ := v.exists_fits_off (cZ.union u) s' 0
  obtain ⟨Q, cQ, oQ, bot, top, rQ⟩ := v.exists_compl_K m (f.mono l) (cZ.union u) dis
  have d : v.dom T B := ⟨b, On.mono o (by grind)⟩
  have off {X : Ω.Sub Unit} (x : On (T.sites ∪ Z) X) : On Uᶜ X := On.mono x (by grind)
  filter_upwards [(eq ▸ tendsto_smul_plateau (sub_pos.2 c₁)).eventually i, plateau_support S.nhd_mem, plateau_ne_zero] with E i e e'
  have e : S.IsCell E := ⟨e, e'⟩
  have k := v.field_K m α
  have j := v.field_jets m (f.mono l) d
  have oY : On Uᶜ (B ⊓ Q) := Class.inf _ (off (On.inr o)) (On.mono oQ (by simp))
  have oX := Class.inf _ oY (off (v.on_jets m f d o))
  have main := v.acts_mul_le e (Class.sup _ b k) j a oX oY (off (Class.sup _ (On.inr o) (On.inl (T.on_K v.pt α)))) (off (v.on_jets m (f.mono l) d o))
    (Y' := Y') (by rwa [compl_compl]) (by rwa [compl_compl])
  have shift := v.acts_vanishes_mul e c₀ c₁.le ((v.vanishes_jets m f (f.mono l) i d).mono le_rfl inf_le_right le_rfl j) a oX
    (Y' := Y') (by rwa [compl_compl]) (by rwa [compl_compl])
  have pad := v.acts_const_mul e cQ k (Class.sup _ b a) oQ (On.mono (T.on_K ..) dis.subset_compl_right) (Y' := B ⊓ Y')
    (by rw [compl_compl]; exact Class.inf _ (On.inl o) (On.inr y')) (by rw [compl_compl]; exact Class.sup _ (On.inl o) (On.inr a'))
  have src : exc (B ⊓ Q) (B ⊓ Q ⊓ v.jets T Θ B) ≤ T.unit * Θ.area * v.acts Θ B B := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, ← v.excess_jets_eq_acts m f d d.2, pow_unit]
    exact excess_mono₃ (inf_le_inf_left _ (top ▸ le_sup_right)) le_rfl
  have tgt : exc (v.jets T α B) (B ⊔ T.K v.pt α) ≤ 2 * (T.unit * α.area * v.acts α B B) :=
    v.dist_jets_mark m (f.mono l) d ▸ (excess_mono₃ le_rfl (by rw [Frame.mark, pow_unit]; order)).trans (excess_le_dist₂ ..)
  rw [inf_left_comm, sup_left_comm, ← inf_assoc, ← sup_assoc, excess_eq_rank_sub_rank_inf₂, inf_comm Q, bot, rk_bot, sub_zero, rQ] at pad
  have le : rk (B ⊓ Q ⊓ v.jets T Θ B) ≤ T.unit * α.area := rQ ▸ rk_mono (inf_le_left.trans inf_le_right)
  have u := T.unit_pos
  have q := ((f.mono l).isCell z).pos
  have := v.acts_nonneg E Y' A'
  have := v.acts_nonneg (c • E) Y' A'
  have := v.acts_nonneg Θ B B
  refine le_of_mul_le_mul_right ?_ (mul_pos u q)
  grw [← pad, main, shift, le, src, tgt, r, h₁, h₂]; linarith

theorem le_jets_K {T' C} (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T'.sites T.sites) (f : S.Fits T α) (f' : S.Fits T' α)
    (s : tsupport α.star ⊆ S.nhd) (t : S.Fits T Θ) (c : S.Fits T' C) (e : S.Fits T' E) (i : Margin α.star Θ C) :
    T.space ⊓ T'.K v.pt (C ⊓ E) ≤ T.K v.pt Θ ⊓ T'.space ⊔ v.jets T' E (T.K v.pt α) := by
  have mul := S.mul_le (f.star s) (f'.star s) d.symm t v.pt (A := 0) (B := C) fun u x p q => by simpa [add_comm] using i x u q p
  rw [T.K_zero, Frame.D_star] at mul
  have r : T'.K v.pt C ⊔ T'.K v.pt E = T'.K v.pt (C ⊓ E) := eq_of_le_of_rk_le (sup_le (T'.K_anti _ inf_le_left) (T'.K_anti _ inf_le_right)) <| by
    have := S.rk_sub_rk_K (c.sup e) v.pt
    rw [T'.K_sup] at this
    linarith [S.rk_sub_rk_K c v.pt, S.rk_sub_rk_K e v.pt, S.rk_sub_rk_K (c.mono (inf_le_left (b := E))) v.pt,
      rk_sup_add_inf (T'.K v.pt C) (T'.K v.pt E), congrArg (T'.unit * ·) (area_sup_add_inf C E)]
  have o (ψ) : Indep T.space (T'.K v.pt ψ) := ⟨_, T.on_space, On.mono (T'.on_K ..) d.subset_compl_right⟩
  rw [← r, (o C).inf_sup (o E), v.jets_K m' e m d f' f]
  clear * - mul; order

theorem leaves_K (m : T ∈ v.frames) (f : S.Fits T α) (s : tsupport α.star ⊆ S.nhd) (t : tsupport Θ ⊆ S.nhd) (i : Margin α.star α Θ) (e : S.IsCell E) :
    E.area * (T.unit * α.area - v.acts E (T.K v.pt α) (T.K v.pt α)) ≤ T.unit * α.area * (Θ ⊓ E).area := by
  obtain ⟨T', m', f', w, d⟩ := v.exists_fits_off T.countable t (max T.width (S.bound * E.peak))
  have g : S.Fits T' E := ⟨f'.1, e.1, le_of_max_le_right w⟩
  have o {X : Ω.Sub Unit} (h : On T'.sites X) : On T.sitesᶜ X := On.mono h d.subset_compl_right
  have k : v.dom T' (T.K v.pt α) := ⟨v.field_K m α, On.mono (T.on_K ..) d.subset_compl_left⟩
  have h₁ := v.excess_jets_eq_acts m' g k k.2
  have h₂ := v.excess_jets_eq_acts m' g k (On.mono T.on_space d.subset_compl_left)
  rw [pow_unit] at h₁ h₂
  rw [v.acts_const_left e k.1 (v.const_space m), S.exc_K f] at h₂
  have z := o (T'.on_K v.pt (Θ ⊓ E))
  have l : T.space ⊓ T'.space ⊓ (T.K v.pt α ⊔ T'.K v.pt (Θ ⊓ E)) ≤ T.K v.pt α ⊓ T'.space ⊔ v.jets T' E (T.K v.pt α) := by
    rw [kernel_inf_sup T.on_space (T.on_K v.pt α) (o T'.on_space) z, inf_eq_right.2 (T'.K_le ..), inf_eq_right.2 (T.K_le ..)]
    exact sup_le le_sup_left (v.le_jets_K m m' d f (f.of_width_le f'.1 (le_of_max_le_left w)) s f f' g i)
  have h := excess_mono₃ (le_refl (T.space ⊓ T'.space)) l
  rw [CoordinateGeneration.Modules.excess_sup_eq_sub_of_le₂ (inf_le_inf_right _ (T.K_le ..)), h₁, h₂, excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_left_idem, ← excess_eq_rank_sub_rank_inf₂,
    excess_inf_sup_of_on_compl₂ T.on_space (T.on_K v.pt α) (o T'.on_space) z, S.exc_K f, S.exc_K (g.mono inf_le_right)] at h
  exact le_of_mul_le_mul_left (by linarith) T'.unit_pos

theorem exists_varies {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Setting Φ) : ∃ c > 0, ∃ t > 0, ∃ B : Ω.Sub Unit, R.field B ∧
    ∀ s, ∀ᶠ E in plateau G (Real.exp s * t), c ≤ v.acts E (R.act (R.Fr s) B) (R.act (R.Fr s) B) := by
  obtain ⟨Θ, p, e⟩ := (CoordinateGeneration.Modules.frequently_thin.and_eventually S.thin_isCell).exists
  obtain ⟨V, n, l⟩ := exists_nhds_one_split (Θ.continuous.continuousAt.eventually_const_le (half_lt_self p))
  have thin : ∀ᶠ α : Profile G in thin G, S.IsCell α ∧ tsupport α ⊆ V ∧ α.peak ≤ Θ 1 / 4 :=
    S.thin_isCell.and ((thin_support n).and (tendsto_peak_thin.eventually_le_const (by positivity)))
  obtain ⟨α, ⟨a, s, k⟩, a', s', k'⟩ := (thin.and ((Level.thin_bot (G := G) ▸ Level.tendsto_star ⊥).eventually thin)).exists
  have i : Margin α.star α Θ := fun u x h h' =>
    le_trans (by linarith [peak_le.1 k x, peak_le.1 k' u]) (l u (s' (subset_tsupport _ h.ne')) x (s (subset_tsupport _ h'.ne')))
  have p := p.trans_le (Θ.le_peak 1)
  obtain ⟨B, b, h⟩ := R.hasFractions a.2 a.1 le_rfl (1 / 8) (by norm_num)
  suffices h : ∀ s, ∀ᶠ E in plateau G (Real.exp s * (2 * Θ.peak)), 0 < exc ⊤ B ∧ exc ⊤ B / 4 ≤ v.acts E (R.act (R.Fr s) B) (R.act (R.Fr s) B) by
    have := plateau_neBot (G := G) (t := Real.exp 0 * (2 * Θ.peak)) (by positivity)
    exact ⟨_, div_pos (h 0).exists.choose_spec.1 four_pos, _, mul_pos two_pos p, B, b.mem, fun s => (h s).mono fun _ h => h.2⟩
  intro s
  have h := h s
  have q := Real.exp_pos s
  generalize Real.exp s = r at h q
  filter_upwards [tendsto_area_plateau.eventually_const_lt (half_lt_self (by positivity)), plateau_support S.nhd_mem, plateau_ne_zero] with E w c c'
  have c : S.IsCell E := ⟨c, c'⟩
  rw [show exc ⊤ B = exc ⊤ (R.act (R.Fr s) B) by simp [exc, PartialRankEmbedding.rk_eq _ b.mem]]
  refine h.varies (p := fun A => v.acts E A A) (R.field_le (R.act.mem _ b.mem)) (v.isVariation_acts c) fun T m f => ?_
  have h := v.leaves_K (Θ := r • Θ) m f ((tsupport_smul_subset r α.star).trans a'.1) ((tsupport_smul_subset ..).trans e.1)
    (fun u x => by simpa [q.le, q, ← mul_add] using i u x) c
  have z : 0 < volume.real (tsupport E) := measureReal_nonneg.lt_of_ne' fun h => w.not_ge (by rw [h, div_zero]; positivity)
  have small : (r • Θ ⊓ E).area ≤ E.area / 2 := by
    have := (r • Θ ⊓ E).peak_nonneg
    grw [area_le, peak_le.2 fun g => (inf_le_left (a := r • Θ) (b := E) g).trans ((r • Θ).le_peak g),
      measureReal_mono (tsupport_subset (inf_le_right (a := r • Θ))) E.hasCompactSupport.measure_ne_top, peak_smul, max_eq_left q.le]
    linarith [(lt_div_iff₀ z).1 w]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left small (mul_nonneg T.unit_pos.le (r • α).area_nonneg)]) c.pos

theorem acts_product_le {C D : Profile G} (m : T ∈ v.frames) (f : S.Fits T α) (s : tsupport α.star ⊆ S.nhd) (t : S.Fits T Θ) (n : tsupport C ⊆ S.nhd)
    (i : Margin α.star Θ C) (e : S.IsCell E) (l : C ⊓ E ≤ D) (l' : D ≤ E) (a : v.dom T A) (a' : v.dom T A') (y : On T.sitesᶜ Y) (y' : On T.sitesᶜ Y')
    (oY : On Z Y) (oA : On Z A) (oY' : On Zᶜ Y') (oA' : On Zᶜ A') :
    v.acts E (Y ⊓ Y') (A ⊔ A') * (T.unit * α.area) ≤ v.acts D Y' A' + v.acts E (T.K v.pt Θ ⊓ Y) (T.K v.pt α ⊔ A) * exc ⊤ A' := by
  have k := v.field_K m α
  have off {X : Ω.Sub Unit} (x : On T.sitesᶜ X) (o : On Zᶜ X) : On (T.sites ∪ Z)ᶜ X := Set.compl_union .. ▸ On.inter x o
  rw [← S.exc_K f v.pt, ← v.acts_const_mul e (v.const_space m) k (Class.sup _ a.1 a'.1) T.on_space (T.on_K ..) (Class.inf _ y y') (Class.sup _ a.2 a'.2),
    ← v.acts_sup_right e (Class.sup _ k a.1) a'.1 (Class.inf _ (On.inl (T.on_K ..)) (On.inr oY)) (Class.sup _ (On.inl (T.on_K ..)) (On.inr oA)) (off a'.2 oA'),
    ← inf_assoc, ← sup_assoc]
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e.1, v.fresh_fits n, v.fresh_fits f.2, v.fresh_dom k, v.fresh_dom a.1, v.fresh_dom a'.1, v.fresh_off Y,
    v.fresh_off Y', show ∀ᶠ T' in v.fresh, Disjoint T'.sites T.sites from ⟨_, T.countable, 0, fun _ _ d _ => d⟩] with T' m' g c f' k b b' x x' d
  have all := Class.sup _ (Class.sup _ k b) b'
  have o {X : Ω.Sub Unit} (h : On T.sites X) : On T'.sitesᶜ (X ⊓ Y) := Class.inf _ (On.mono h d.subset_compl_left) x
  have h := v.excess_jets_split m' g l' (Class.sup _ k b) b' (o T.on_space) (Class.inf _ (On.inl T.on_space) (On.inr oY)) (off y' oY') (off a'.2 oA')
  have u : On (T'.sites ∪ T.sites)ᶜ Y := Set.compl_union .. ▸ On.inter x y
  have le := inf_le_inf_right Y ((inf_le_inf_left _ (T'.K_anti v.pt l)).trans (v.le_jets_K m m' d f f' s t c g i))
  rw [Indep.sup_inf ⟨_, Class.inf _ (On.inr (T.on_K ..)) (On.inl T'.on_space), u⟩ ⟨_, v.on_jets m' g k (T.on_K ..), u⟩] at le
  have le : exc (T.space ⊓ Y ⊓ T'.K v.pt D) (v.jets T' E (T.K v.pt α ⊔ A ⊔ A')) ≤ exc (T.K v.pt Θ ⊓ Y ⊓ T'.space) (v.jets T' E (T.K v.pt α ⊔ A ⊔ A')) := by
    rw [inf_right_comm, inf_right_comm _ Y]
    exact sub_le_sub_right (rk_mono (sup_le (le.trans (sup_le_sup_left (inf_le_left.trans (v.jets_mono m' g k all (by order))) _)) le_sup_right)) _
  have h₁ := v.excess_jets_eq_acts m' g all (Class.inf _ (o T.on_space) x')
  have h₂ := v.excess_jets_eq_acts m' (g.mono l') b' x'
  have h₃ := v.excess_jets_eq_acts m' g all (o (T.on_K v.pt Θ))
  rw [pow_unit] at h₁ h₂ h₃
  have := T'.unit_pos; have := v.acts_nonneg D Y' A'; have := D.area_nonneg
  grw [le, h₁, h₂, h₃, rk_le_one, area_mono l'] at h
  exact le_of_mul_le_mul_left (by linarith) (mul_pos T'.unit_pos e.pos)

theorem acts_product {t t₁ t₂ : ℝ} (p : 0 < t₁) (l₁ : t₁ < t) (l₂ : t₂ ≤ t) (l : t < t₁ + t₂) :
    ∀ᶠ K : ℝ in atTop, ∀ {Z} {Y A Y' A' : Ω.Sub Unit} {ε δ}, v.field A → v.field A' → On Z Y → On Z A → On Zᶜ Y' → On Zᶜ A' →
      (∀ᶠ E in plateau G t₁, v.acts E Y A ≤ ε) → (∀ᶠ E in plateau G t₂, v.acts E Y' A' ≤ δ) →
        ∀ᶠ E in plateau G t, v.acts E (Y ⊓ Y') (A ⊔ A') ≤ K * (ε * exc ⊤ A' + δ) := by
  have pt := p.trans l₁
  have p₂ : 0 < t₂ := by linarith
  obtain ⟨C, n, one, top⟩ : ∃ C : Profile G, tsupport C ⊆ S.nhd ∧ C 1 = t₂ ∧ ∀ g, C g ≤ t₂ := by
    obtain ⟨χ, p, e⟩ := (CoordinateGeneration.Modules.frequently_thin.and_eventually S.thin_isCell).exists
    have q := (div_pos p₂ p).le
    refine ⟨(t₂ / χ 1) • χ - ((t₂ / χ 1) • χ).lower t₂, (tsupport_subset fun g => ?_).trans ((tsupport_smul_subset (t₂ / χ 1) χ).trans e.1),
      by simp [q, p.ne', p₂.le], fun g => by simp [q, p₂.le]; grind⟩
    simpa [q] using mul_nonneg q (χ.nonneg g)
  obtain ⟨η, q, eq⟩ : ∃ η > 0, 3 * η = t₁ + t₂ - t := ⟨(t₁ + t₂ - t) / 3, by linarith, by ring⟩
  obtain ⟨T, m, f⟩ := (v.fresh_mem.and (v.fresh_fits n)).exists
  obtain ⟨α, ⟨fit, z, i⟩, s, i'⟩ := (((S.thin_fits f.1).and (S.thin_isCell.and ((C.lower η).inside_lower q).margin_left)).and
    ((Level.thin_bot (G := G) ▸ Level.tendsto_star ⊥).eventually (S.thin_isCell.and (C.inside_lower q).margin_left))).exists
  have pos := mul_pos T.unit_pos z.pos
  have b₂ := div_pos p₂ pt
  have b₁ := (div_lt_one pt).2 l₁
  have le (E : Profile G) : (t₂ / t) • E ⊔ C ⊓ E ≤ E :=
    sup_le (fun g => by simpa [b₂.le] using mul_le_of_le_one_left (E.nonneg g) ((div_le_one pt).2 l₂)) inf_le_right
  have lim : Tendsto (fun E => (t₂ / t) • E ⊔ C ⊓ E) (plateau G t) (plateau G t₂) := by
    have supp (E : Profile G) : tsupport ((t₂ / t) • E ⊔ C ⊓ E : Profile G) = tsupport E := (tsupport_subset (le E)).antisymm <| closure_mono fun g h =>
      (lt_of_lt_of_le (by simpa [b₂.le, b₂] using (E.nonneg g).lt_of_ne' h) (le_sup_left (a := (t₂ / t) • E) (b := C ⊓ E) g)).ne'
    refine tendsto_plateau (fun V n => by simpa only [supp] using plateau_support n) (plateau_bounds.mono fun E h g => ?_)
      (tendsto_share_plateau.squeeze tendsto_const_nhds (fun E => ?_) fun E => ?_)
    · simpa [b₂.le, top, pt.ne'] using mul_le_mul_of_nonneg_left (h.2 g) b₂.le
    all_goals have sub : {g | ((t₂ / t) • E ⊔ C ⊓ E) g = t₂} ⊆ tsupport E := fun g h => supp E ▸ subset_tsupport _ (h.trans_ne p₂.ne')
    all_goals simp only [supp]
    · exact div_le_div_of_nonneg_right (measureReal_mono (fun g (h : _ = _) => by simp [h, b₂.le, pt.ne', top])
        (measure_ne_top_of_subset sub E.hasCompactSupport.measure_ne_top)) measureReal_nonneg
    · exact div_le_one_of_le₀ (measureReal_mono sub E.hasCompactSupport.measure_ne_top) measureReal_nonneg
  filter_upwards [eventually_ge_atTop (T.unit * α.area)⁻¹] with K k Z Y A Y' A' ε δ a a' oY oA oY' oA' h h'
  obtain ⟨U, u, y, b, y', b'⟩ := Site.exists_large ((eventually_on Y).and ((eventually_on A).and ((eventually_on Y').and (eventually_on A'))))
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable u
  have off {X : Ω.Sub Unit} (x : On U X) : On (T.move g).sitesᶜ X := On.mono x d.subset_compl_right
  have near : t - t₁ < (C.lower η).lower η 1 := by simp [one, q.le]; grind
  filter_upwards [(div_mul_cancel₀ t₁ pt.ne' ▸ tendsto_smul_plateau (div_pos p pt)).eventually h, lim.eventually h', plateau_support S.nhd_mem,
    plateau_bounds, plateau_support (((C.lower η).lower η).continuous.continuousAt.eventually_const_le near)] with E h h' e z near
  have e : S.IsCell E := ⟨e, z.1⟩
  have small : (1 - t₁ / t) • E ≤ (C.lower η).lower η := fun x => by
    by_cases n : E x = 0
    · simp [n]
    refine le_trans ?_ (near (subset_tsupport _ n))
    simpa [b₁.le, sub_mul _ _ t, pt.ne'] using mul_le_mul_of_nonneg_left (z.2 x) (sub_pos.2 b₁).le
  have m := v.move_mem m g
  have main := v.acts_product_le m (fit.move g) s.1 ((f.lower η).move g) n i' e le_sup_right (le E) ⟨a, off b⟩ ⟨a', off b'⟩ (off y) (off y') oY oA oY' oA'
  have shift := v.acts_vanishes_mul e (div_pos p pt).le b₁.le ((v.vanishes_K m ((f.lower η).move g) (fit.move g) i).mono small le_rfl le_rfl
    (v.field_K m α)) a ((T.move g).on_K ..) (off y) (off b)
  have n₁ := v.acts_nonneg ((t₁ / t) • E) Y A
  have := n₁.trans h; have := (v.acts_nonneg ..).trans h'; have := exc_nonneg ⊤ A'
  grw [shift, rk_le_one, pow_le_one₀ (div_pos p pt).le b₁.le, h, h', one_mul, one_mul, add_comm] at main
  grw [← k]; exact (le_inv_mul_iff₀' pos).2 main

end Surface.Var
end SteinbergRankThree
