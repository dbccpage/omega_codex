import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.CongruenceSolutions
import Gln.GaussianModel.RankTwo.Lift.Basic.Layers

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

theorem Kit.exists_vanishing {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit K P) {N : Amb K P} {θ} (i) (n : 𝒦.Late N) (t : 1 ≤ θ)
    (s : N.size + 2 * θ + 9 ≤ 𝒦.H) : ∃ I ≤ N.source, Lies N.sites I ∧ N.source ≲ I ∧ N.share (𝒦.page i) θ I ≤ 7 * 𝒦.η ∧
      ∀ X ≤ N.source, 𝒦.length N X I ≤ 2 * 𝒦.H ^ 2 * N.share (𝒦.page i) θ X := by
  have v := n.valid; have r := v.rank_pos; have u := 𝒦.unit_pos N.gen; have H := 𝒦.H_pos; have η := 𝒦.η_pos
  obtain ⟨I, min, o⟩ : ∃ I, (𝒦.page i).IsLenMinimiser (2 * 𝒦.H ^ 2 * 𝒦.unit N.gen) N.source (vanish N.source N.kernel fun _ => θ) I ∧ Lies N.sites I :=
    ⟨_, (𝒦.page i).isLenMinimiser _ N.source (vanish N.source N.kernel fun _ => θ),
      (𝒦.page i).lies_lenMinimiser (B := vanish N.source N.kernel fun _ => θ) _ v.countable v.lies fun z => by rw [vanish_apply]; sites⟩
  have l := min.le; have w := min.within
  refine ⟨I, l, o, w, ?_, fun X x => ?_⟩
  · obtain ⟨D, E, sep, d⟩ := 𝒦.exists_separator' θ N.sites ⟨(inv_le_one_of_one_le₀ 𝒦.one_le).trans t, by degs⟩
    have := sep.plain; have := sep.gen; have := sep.size; have := sep.le; have := sep.lies i
    have m : D.Valid := by amb
    have r' := m.rank_pos; have := (sep.le i).trans m.integral
    have f : 𝒦.Frame (N * D) := by amb
    have x : I * E i ≤ (N * D).source := by amb
    have full : D.deficit (𝒦.page i) θ (E i) ≤ 2 * 𝒦.η := by
      have a := (𝒦.deficit_part_le i D θ _).trans (sep.deficit_le θ); have b := sep.share !i
      rw [Bool.not_not] at b; rw [Amb.deficit] at a ⊢
      linarith [D.share_le_of_le_sup (𝒦.page i) θ (show E true ⊔ E false ≤ E i ⊔ E (!i) by cases i <;> simp)]
    have k := (𝒦.page i).mul_lenHull_le_of_lenShare (Z := E i) (M := I) (B := vanish N.source N.kernel fun _ => θ)
      (C := vanish (N * D).source (N * D).kernel fun _ => θ) (y := D.rank) (ε := 2 * 𝒦.η * (N.rank * D.rank)) v.countable (2 * 𝒦.H ^ 2 * 𝒦.unit N.gen)
      (b := fun z => by rw [vanish_apply]; sites) (fun z => ?_) fun Z i' z => ?_
    · rw [← mul_eq_smul, mul_comm (E i)] at k
      obtain ⟨J, min', -⟩ := (𝒦.page i).exists_isLenMinimiser (2 * 𝒦.H ^ 2 * 𝒦.unit N.gen) I (vanish N.source N.kernel fun _ => θ)
      obtain ⟨J', min'', -⟩ := (𝒦.page i).exists_isLenMinimiser (2 * 𝒦.H ^ 2 * 𝒦.unit N.gen) (I * E i) (vanish (N * D).source (N * D).kernel fun _ => θ)
      have a := min.cost_minimiser_length_le (min'.le.trans l) (w.trans min'.within)
      rw [← len_add min'.le l (w.trans min'.within), add_assoc, add_le_add_iff_left, min'.eq] at a
      grw [← a, ← min''.eq, min''.cost_minimiser_length_le inf_le_left (.inf .rfl (Kit.Data.within_zero (𝒟 := 𝒦.toData) (θ := θ) x)), len_inf] at k
      replace k : 2 * 𝒦.H ^ 2 * N.share (𝒦.page i) θ I ≤
          𝒦.dim (N * D) θ (I * E i) + 2 * 𝒦.H ^ 2 * ((N * D).share (𝒦.page i) θ (I * E i ⊓ 𝒦.zero (N * D) θ) + 2 * 𝒦.η) := by
        simp only [Kit.Data.dim, Kit.Data.length, Amb.share, Amb.mul_rank, Amb.mul_gen, sep.gen, Nat.max_zero]
        field_simp; linarith
      have s0 := N.share_nonneg (𝒦.page i) θ I; have := f.valid.vol_nonneg
      grw [𝒦.dim_le_share (N * D) θ _ f (by degs) x, ← 𝒦.share_page_add_share_page_not i, (N * D).share_le_share _ θ (inf_le_right (a := I * E i) (b := 𝒦.zero (N * D) θ)), f.proportion_part_zero i θ,
        N.share_mul_le_left (𝒦.page i) D θ I (E i), N.share_mul_le_right _ D θ I (E i), sep.share i] at k
      refine le_of_mul_le_mul_left ?_ (pow_pos H 2)
      nlinarith only [k, f.vol_le, s0, η]
    · simp only [vanish_apply]
      rw [smul_sup_eq, smul_twist, ← mul_eq_smul, mul_comm]
      exact sup_le_sup ((twist θ).mono (by amb)) ((smul_le_span ..).trans (by simp))
    · have a := (N.deficit_mul_le (𝒦.page i) D θ Z (E i)).trans (add_le_add_right full _)
      simp only [Amb.deficit, Amb.share, Amb.mul_rank] at a
      rw [← mul_eq_smul, mul_comm (E i)]
      field_simp at a; linarith
  · have a := min.cost_minimiser_length_le (sup_le x l)
    rw [← len_add le_sup_right (sup_le x l) w, len_sup] at a
    have b := N.share_sup_le (𝒦.page i) θ X I
    simp only [Amb.share, ← add_div, div_le_div_iff_of_pos_right r] at b
    grw [b] at a
    simp only [Kit.Data.length, Amb.share]; field_simp; linarith

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F G : Form 𝓛} {P P' V : Set Site} {R : E.Sub Unit} {s κ θ : ℝ} {X Y : MainLog → 𝓛.K.Mod Unit} {b : Budget 𝓛} {n : ℕ}

theorem Budget.Relations.exists_solution (r : b.Relations F κ R) (f : F.Valid) (g : G.Valid) (x : IsNeutralQuotientLattice G P s X) (y : IsNeutralQuotientLattice F P' s Y) (l : G.N ≤ F.N)
    (m : b.M ≤ s) (v : V.Countable) (t : θ ∈ Set.Icc 1 b.H) (_ : F.sites ⊆ G.sites) (_ : G.sites ⊆ V) (_ : Disjoint V (P ∪ P')) (_ : Disjoint P P') :
    ∃ Q B, Disjoint V Q ∧ P ∪ P' ⊆ Q ∧ IsNeutralQuotientLattice G Q (s ^ 36) B ∧ 𝓛.Likely (3 / b.M) fun u => B u ≤ X u ∧
      (∃ W ≤ F.L, (F.amb u).share 𝓛.Q.w θ W ≤ b.η / 2 ∧ B u ≤ Y u ⊔ W) ∧ ∀ 𝒦, b.Good u 𝒦 → ∀ W ≤ F.L,
        len (X u ⊓ (Y u ⊔ W)) (B u ⊔ twist b.H G.L) ≤ b.μ * (κ * F.rank) * ((F.amb u).share 𝓛.Q.w θ W + 2 * b.ζ) := by
  have ρ := f.rank_pos; have κ0 := r.pos; have ζ := b.ζ_pos; have M := b.M_large; have H := b.H_pos; have t0 := one_pos.trans_le t.1
  obtain ⟨C, lC, sec⟩ := b.sections
  obtain ⟨T, Z, d, z, near⟩ := exists_power (H := b.H + θ) (ε := b.ζ * (min 1 κ * F.rank)) sec f (v.union (x.countable.union y.countable)) t0 (by positivity)
    (by positivity) (inv_pos.2 b.M_pos)
  have big : s ≤ s ^ 3 := le_self_pow₀ (by linarith) (by simp)
  obtain ⟨Q, B, a, i, c, sound, full⟩ := r.exists_exact f (x.mono big) ((y.sup z (by sites)).mono (by
    have := b.M_pos; grw [lC, t.2, b.le_M', m]; nlinarith only [M, m, sq_nonneg s])) l (m.trans big) v ‹_› ‹_› (by sites) (by sites)
  refine ⟨Q, B, a, by sites, by rwa [← pow_mul] at c, ((near.and full).of_le (le_of_eq (by ring))).mono fun u ⟨⟨lo, hi⟩, full⟩ => ?_⟩
  obtain ⟨iB, W, iW, small, e⟩ := sound u
  have vF := f.amb u; have iZ : Z u ≤ (F.amb u).source := z.le f u; have iX := x.le g u; have := iX.trans g.integral; have := f.integral
  refine ⟨iB, ⟨Z u ⊔ W, sup_le iZ iW, ?_, by rwa [← sup_assoc]⟩, fun 𝒦 good W iW => ?_⟩
  · have k : (F.amb u).share 𝓛.Q.w θ (Z u) ≤ b.ζ := by
      rw [Amb.share_eq, div_le_iff₀ vF.rank_pos]
      grw [𝓛.Q.w.mono (f := fun z => (F.amb u).val θ (Z u) z) (fun _ => (len_mono_right _ le_sup_left (iZ.trans_within ⟨θ, le_rfl⟩)).trans lo) (Amb.bdd_val θ iZ), Weight.const, min_le_left] <;> simp
    grw [(F.amb u).share_sup_le _ θ _ _ vF iZ iW, k, Amb.share_mono _ t.2 le_rfl vF iW, small, ← b.pow_le 1, ← b.le_μ]
    nlinarith only [b.large, ζ]
  have a := r.len_le good t iW
  have e : len (X u ⊓ (Y u ⊔ W)) (B u ⊔ twist b.H G.L) = len (X u ⊓ (Y u ⊔ W)) (B u ⊔ ball b.H) := by
    rw [g.lat] at iX ⊢
    rw [← len_inf_of_le (Z := _ ⊔ ball _) (inf_le_left.trans (iX.trans (lat_le_sub _))), sup_inf_assoc_of_le _ (iB.trans (iX.trans (lat_le_sub _))), twist_lat, inf_comm (ball _)]
  grw [min_le_right] at hi
  let D := Y u ⊔ Z u ⊔ sub (𝓛.emb u R)
  have w : W ≲ twist θ F.L := iW.trans_within ⟨θ, le_rfl⟩
  have w' : Y u ⊔ W ≲ Y u ⊔ Z u ⊔ (twist θ F.L ⊔ sub (𝓛.emb u R)) := le_sup_left.within.sup_sup (w.trans_le le_sup_left)
  have first : len (X u ⊓ (Y u ⊔ W)) (twist θ F.L ⊔ D) ≤ len W (twist θ F.L ⊔ sub (𝓛.emb u R)) := by
    rw [sup_left_comm]
    grw [len_mono_left inf_le_right _ w', len_sup_sup _ _ _ _ le_sup_left.within (w.trans_le le_sup_left), len_of_le le_sup_left, zero_add]
  rw [sup_left_comm] at w'
  have second : len (X u ⊓ (twist θ F.L ⊔ D)) (X u ⊓ D ⊔ (B u ⊔ ball b.H)) ≤ b.ζ * (κ * F.rank) := by
    have k := len_sup_twist_mono (inf_le_right (a := X u) (b := twist θ F.L ⊔ D)) (le_refl D) H.le
    rw [len_sup_sup_twist _ _ H.le, twist_twist, ← len_inf_sup_twist _ _ H.le] at k
    refine (len_mono_right _ (sup_le_sup (by order) (le_sup_of_le_right ?_)) ⟨_, le_sup_right⟩).trans
      (k.trans ((len_mono_right _ (sup_le_sup_right (le_sup_right.trans le_sup_left) _)).trans hi))
    simpa using (twist b.H).mono (inf_le_left (b := twist θ F.L ⊔ D) |>.trans (iX.trans g.integral))
  have v : X u ≲ B u ⊔ ball b.H := by within
  have v' := (inf_le_right (a := X u) |>.trans_within w').inf (inf_le_left.trans_within v)
  grw [e, len_mono_right _ inf_le_right v', len_inf_eq _ _ _ v', first, len_mono_left (inf_le_inf_right _ inf_le_left) _ (inf_le_left.trans_within v),
    len_eq_of_le_left (inf_le_inf_left (X u) le_sup_right) _ (inf_le_left.trans_within v), second, full, a]
  nlinarith only [b.large, b.le_μ, mul_pos ζ (mul_pos κ0 ρ)]

namespace BoundedHeightData
variable (𝒮 : BoundedHeightData 𝓛)

theorem error_le {u 𝒦 g x ρ} (good : 𝒮.Good u 𝒦) (m : g ∈ Set.Icc 1 9) (p : 0 < 𝒮.κ g) (r : 0 ≤ ρ) (l : x ≤ 9 * 𝒮.ζ) :
    𝒮.μ * (𝒮.κ g * ρ) * (x + 2 * 𝒮.ζ) ≤ 𝒮.η * (𝒦.unit g * ρ) := by
  have := 𝒮.μ_pos; have := 𝒮.ζ_pos; have := 𝒦.unit_pos g
  grw [l, 𝒮.unit good m, 𝒮.le_μ, ← 𝒮.pow_le 2]
  linarith [show 0 ≤ 𝒮.μ ^ 2 * 𝒮.ζ * (𝒦.unit g * ρ) by positivity]

theorem exists_solves (f : F.Valid) (g : G.Valid) (made : Made 𝒮.H 𝒮.base 𝒮.rod G.gen n F.sys) (k : G.gen ∈ Set.Icc 1 9 ∧ n ≤ 26) (x : IsNeutralQuotientLattice G P s X)
    (y : IsNeutralQuotientLattice F P' s Y) (l : G.N ≤ F.N) (r : F.rank ≤ G.rank) (m : 𝒮.M ≤ s) (v : V.Countable) (t : θ ∈ Set.Icc 1 𝒮.H) (a : F.sites ⊆ G.sites := by sites)
    (b : G.sites ⊆ V := by sites) (c : Disjoint V (P ∪ P') := by sites) (d : Disjoint P P' := by sites) :
    ∃ T B, Disjoint V T ∧ P ∪ P' ⊆ T ∧ IsNeutralQuotientLattice G T (s ^ 36) B ∧ 𝓛.Likely (3 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 → 𝒦.Frame (F.amb u) →
      ∀ {N V Q X₀}, N * V = F.amb u → N * Q = G.amb u → X₀ * Q.source = X u → (𝒦.withError 𝒮.η).Solves N V Q θ X₀ (Y u) (B u) := by
  obtain ⟨R, rel⟩ := 𝒮.relations made k.1.1 k.2 f (.inl rfl)
  obtain ⟨T, B, a, b, c, h⟩ := rel.exists_solution f g x y l m v t a b c d
  refine ⟨T, B, a, b, c, h.mono fun u ⟨i, ⟨W, iW, small, j⟩, full⟩ 𝒦 good fr N V Q X₀ e e' eX => ?_⟩
  obtain ⟨ew, -, eH, eη⟩ := 𝒮.parametersEq good
  have ζ := 𝒮.ζ_pos; have η : 0 < 𝒮.η := by linarith [𝒮.pow_le 0]
  have := 𝒦.unit_pos G.gen
  refine ⟨eX ▸ i, ⟨W, e ▸ iW, by dsimp only; rw [e, ew]; linarith, j⟩, ?_⟩
  rw [e, e', eX]
  refine (div_le_iff₀ (𝒦.scale_pos (g.amb u))).2 ((len_mono_right _ (sup_le_sup_left (le_sup_of_le_left (eH ▸ le_rfl)) _)
    (inf_le_left.trans (x.le g u) |>.trans_within ⟨𝒮.H, le_sup_right⟩)).trans
    ((full 𝒦 good (𝒦.zero (F.amb u) θ) (Kit.Data.zero_le (zero_le_one.trans t.1))).trans ((𝒮.error_le good k.1 rel.pos f.rank_pos.le ?_).trans (by simp only [Form.amb_gen, Form.amb_rank]; gcongr))))
  linarith [ew ▸ fr.share_zero θ (eH ▸ t.2)]

theorem exists_separator (i) (v : V.Countable) : ∃ (D : Form 𝓛) (g : _), D.Valid ∧ Disjoint V D.sites ∧ D.sys = (𝒮.σ i).sys ∧ 𝓛.neutral g ∧ g ≤ D.N ∧ On Vᶜ g ∧
    rk g = D.rank ∧ ∀ u 𝒦, 𝒮.Good u 𝒦 → ∀ θ ≤ 𝒮.H,
      (D.amb u).deficit (𝒦.page i) θ (neutralLat 𝓛 g) ≤ 𝒮.η / 2 ∧ (D.amb u).share (𝒦.page !i) θ (neutralLat 𝓛 g) ≤ 𝒮.ζ := by
  have field := 𝒮.field i; have sep := fun u 𝒦 => 𝒮.separates (u := u) (𝒦 := 𝒦) i
  generalize 𝒮.σ i = σ at *
  obtain ⟨p, o⟩ : ∃ p, On Vᶜ (perm p σ.N) ∧ On Vᶜ (perm p σ.g) ∧ On Vᶜ (perm p σ.A) := by
    obtain ⟨⟨T, t, a⟩, ⟨U, u, b⟩, W, w, c⟩ := And.intro (exists_on σ.N) (And.intro (exists_on σ.g) (exists_on σ.A))
    obtain ⟨R, -, r, d⟩ := exists_infinite v
    obtain ⟨p, -, l⟩ := exists_perm_image Set.countable_empty (t.union (u.union w)) r (by simp)
    exact ⟨p, by sites, by sites, by sites⟩
  have r : exc (Fun.const E (perm p σ.N)) (perm p σ.A) = rk σ.g := by rw [SitedFieldEmbedding.map_perm, Emb.excess_hom_eq, σ.rank]
  obtain ⟨D, f, d, eN, eA, e, -⟩ := Form.exists_values (𝓛 := 𝓛) 0 0 (𝓛.neutral.perm_mem p σ.source) (SubField.perm_mem _ p field) (r ▸ σ.pos) v o.1 o.2.2 le_rfl
  rw [← eN, ← eA, f.rank_eq] at r
  have l : perm p σ.g ≤ D.N := eN ▸ (perm p).mono σ.le
  refine ⟨D, _, f, d, by rw [e, SitedFieldEmbedding.map_perm, sys_perm]; rfl, 𝓛.neutral.perm_mem p σ.neutral, l, o.2.1, by simp [r], fun u 𝒦 good θ t => ?_⟩
  obtain ⟨U, H, t', side, h⟩ := sep u 𝒦 good
  obtain ⟨a, b⟩ := h _ (by simpa [eA] using (f.values u).perm p⁻¹)
  have val (z) : len (lat (𝓛.emb u σ.g)) (twist H (lat (𝓛.emb u σ.N)) ⊔ sub (perm p⁻¹ (D.B u z))) = (D.amb u).val H (neutralLat 𝓛 (perm p σ.g)) z := by
    rw [← len_move p]; simp [Amb.val, f.lat, eN, neutralLat, 𝓛.emb_neutral u σ.source, 𝓛.emb_neutral u σ.neutral, move_sub]
  have x : neutralLat 𝓛 (perm p σ.g) ≤ (D.amb u).source := (lat_mono ((𝓛.emb 0).mono l)).trans f.lat.ge
  have e₁ : 𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' U) = 𝒦.page i := by simp only [Kit.Data.page, (𝒮.parametersEq good).1, side]; rfl
  have e₂ : 𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' Uᶜ) = 𝒦.page !i := by simp only [Kit.Data.page, (𝒮.parametersEq good).1, Bool.eq_not, ne_eq, side]; rfl
  simp only [val, e₁, e₂, Weight.map_sub, Weight.div_const, Weight.const, ← r, mul_comm _ H] at a b
  exact ⟨(Amb.deficit_mono _ (t.trans t') le_rfl (f.amb u) x).trans a, (Amb.share_mono _ (t.trans t') le_rfl (f.amb u) x).trans b⟩

theorem exists_vanishing (i) (f : F.Valid) (made : Made 𝒮.H 𝒮.base 𝒮.rod F.gen n F.sys) (k : F.gen ∈ Set.Icc 1 9 ∧ n ≤ 26) (v : V.Countable)
    (t : θ ∈ Set.Icc 1 𝒮.H) (_ : F.sites ⊆ V := by sites) : ∃ P I, Disjoint V P ∧ IsNeutralQuotientLattice F P (𝒮.M ^ 36) I ∧ 𝓛.Likely (3 / 𝒮.M) fun u => ∀ 𝒦, 𝒮.Good u 𝒦 →
      𝒦.Late (F.amb u) → (F.amb u).size + 2 * θ + 9 ≤ 𝒦.H → (𝒦.withError 𝒮.η).Vanishing (F.amb u) θ i (I u) := by
  obtain ⟨D, g, vD, d, e, ng, lg, og, r, sep⟩ := 𝒮.exists_separator i v
  obtain ⟨C, nC, oC, compl⟩ := 𝓛.neutral_isRich.exists_isCompl_off (𝓛.const_compatibility g) v og
  obtain ⟨T, cT, dT, sT, og, oC⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint V T ∧ D.sites ⊆ T ∧ On T g ∧ On T C := by
    obtain ⟨⟨T, t, o⟩, U, u, o'⟩ := And.intro (exists_on g) (exists_on C)
    exact ⟨D.sites ∪ (T ∪ U) \ V, vD.countable.union ((t.union u).mono Set.sdiff_subset), by sites, by sites, by sites, by sites⟩
  have rD := vD.rank_pos; have rF := f.rank_pos; have M := 𝒮.M_pos.le
  have rC : 1 - rk C = D.rank := by have := rk_sup_add_inf g C; simp [compl.sup_eq_top, compl.inf_eq_bot, rk_bot] at this; linarith
  have vQ := Form.Valid.const cT ng og (r ▸ rD)
  have f₁ := f.mul vD (by sites); have f₂ := f.mul vQ (by sites)
  obtain ⟨R, rel⟩ := 𝒮.relations made k.1.1 k.2 f₁ (.inr ⟨i, by simp [e]⟩)
  obtain ⟨P, _, dP, -, ⟨c, h, rfl⟩, likely⟩ := rel.exists_solution f₁ f₂ (f₂.isNeutralQuotientLattice_const M) (bot_lattice_family_small M) (inf_le_inf_left _ lg) le_rfl (v.union cT) t (by sites) (by sites)
    (by simp) (by simp)
  obtain ⟨c', P', h', dP', rfl, rfl⟩ := Cheap.exists_of_scalar (F := F) (s := 0) ⟨cT, oC, by linarith, by simpa using .neutral nC⟩ (v.union h.countable)
    (by sites [h.disjoint]) (by sites)
  have := h.facts; have := h'.facts
  have fits := h.join h' (G := F) h.neutral (h.le.trans inf_le_left)
  refine ⟨_, _, by sites, IsNeutralQuotientLattice.mono ⟨_, fits, rfl⟩ (add_zero _).le, likely.mono fun u ⟨iB, ⟨W, iW, small, sound⟩, full⟩ 𝒦 good late size => ?_⟩
  obtain ⟨ew, -, eH, eη⟩ := 𝒮.parametersEq good
  obtain ⟨here, off⟩ := sep u 𝒦 good θ t.2
  have down := h'.down u; have oB := h.lies u; have := f.lies; have vF := f.amb u; have vD := vD.amb u; have t0 := zero_le_one.trans t.1
  have iQ : neutralLat 𝓛 g ≤ (D.amb u).source := (lat_mono ((𝓛.emb 0).mono lg)).trans ‹D.Valid›.lat.ge
  have rQ : (Form.const 𝓛 c'.T g).rank = D.rank := by simpa
  have iL : F.L * neutralLat 𝓛 g ≤ F.L := (mul_le_inf f.integral inf_le_right).trans inf_le_left
  refine ⟨fits.at_le f u, ?_, fun {X} x => ?_⟩
  · have a := (F.amb u).share_const_le (𝒦.page i) (D.amb u) ((Form.const 𝓛 c'.T g).amb u) θ (c.at u) rQ vF vD ⟨vQ.amb u, rfl⟩ (by sites) iQ iB
    have b := (𝒦.proportion_part_le i _ θ (c.at u) (f₁.amb u) (sound.trans (by simpa))).trans (Amb.share_le_share _ _ θ (sound.trans (bot_sup_eq W).le) (f₁.amb u) iW)
    refine le_trans ?_ (a.trans ((add_le_add (b.trans (ew ▸ small)) here).trans (add_halves _).le))
    change (F.amb u).share (𝒦.page i) θ _ ≤ _
    simp only [Amb.share_eq, Amb.mul_rank, Form.amb_rank, rQ]
    rw [mul_comm F.rank, ← div_div, ← Weight.div_const (c := D.rank)]
    refine div_le_div_of_nonneg_right (Weight.mono _ (fun z => ?_) (Amb.bdd_val θ (fits.at_le f u)) ((Amb.bdd_val θ iB).div_const _)) rF.le
    have := f.values_on u z; have := iB.trans iL
    change len (c'.d u (c.at u)) (twist θ F.L ⊔ sub (F.B u z)) ≤ len _ (twist θ (F.L * neutralLat 𝓛 g) ⊔ sub (F.B u z ⊔ ⊥)) / _
    rw [down.len_off _ _, Emb.rk_eq, rC, sup_bot_eq]
    exact div_le_div_of_nonneg_right (len_mono_right _ (le_sup_of_le_left (by gcongr)) (iB.trans_within ⟨θ, le_sup_left⟩)) rD.le
  obtain ⟨I, iI, oI, w, tiny, price⟩ := 𝒦.exists_vanishing i late t.1 size
  change 𝒦.length _ X (c'.d u (c.at u) ⊔ 𝒦.zero _ θ) ≤ 9 * 𝒦.H ^ 2 * (F.amb u).share (𝒦.page i) θ X + 𝒮.η
  grw [𝒦.length_triangle _ X I _ vF (x.trans_within w), price X x]
  refine add_le_add (mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Amb.share_nonneg _ _ θ X)) ((div_le_iff₀ (𝒦.scale_pos vF)).2 ?_)
  have y : I * neutralLat 𝓛 g ≤ F.L * neutralLat 𝓛 g := mul_le_mul_of_apart iI le_rfl
  have a := (full 𝒦 good (I * neutralLat 𝓛 g) (mul_le_mul_of_apart iI iQ)).trans (𝒮.error_le good k.1 rel.pos f₁.rank_pos.le (by
    grw [Form.form_ambient_mul, ← ew, ← 𝒦.share_page_add_share_page_not i, (F.amb u).share_mul_le_left (𝒦.page i) (D.amb u) θ I (neutralLat 𝓛 g),
      (F.amb u).share_mul_le_right _ (D.amb u) θ I (neutralLat 𝓛 g), off, tiny]
    linarith [𝒮.ζ_pos]))
  simp only [Form.mul_L, Form.const_L, bot_sup_eq, inf_of_le_right y, Form.mul_rank] at a
  have e : c'.d u (I * neutralLat 𝓛 g) = I := by
    rw [down.mul _ _, ← down.sup_kernel _, ← lat_emb ng u, ← sup_of_le_right (lat_le_sub (𝓛.emb u c'.Z)), ← sup_assoc, ← 𝓛.lat_sup_neutral ng nC, ← Hom.map_sup,
      compl.sup_eq_top, Lax.map_top, lat_top, down.sup_kernel _, down.one, mul_ball_eq, twist_zero]
  have v : I * neutralLat 𝓛 g ≲ c.at u ⊔ twist 𝒮.H (F.L * neutralLat 𝓛 g) := y.trans_within ⟨_, le_sup_right⟩
  have j : c.at u ⊔ twist 𝒮.H (F.L * neutralLat 𝓛 g) ≤ c.at u ⊔ twist θ F.L ⊔ sub (𝓛.emb u c'.Z) := le_sup_of_le_left (sup_le_sup_left (twist_le_twist t.2 iL) _)
  refine (len_mono_right (Z := c'.d u (c.at u) ⊔ twist θ F.L) _ (sup_le_sup_left le_sup_left _) (iI.trans_within ⟨θ, le_sup_right⟩)).trans ?_
  rw [← e, ← down.off (twist θ F.L), ← down.sup _ _, down.len_eq _ _ (v.trans_le j), Emb.rk_eq, rC, div_le_iff₀ rD]
  exact ((len_mono_right _ j v).trans a).trans_eq (by simp only [Form.amb_gen, Form.amb_rank]; ring)

end BoundedHeightData
end RankTwoForms.Lift
