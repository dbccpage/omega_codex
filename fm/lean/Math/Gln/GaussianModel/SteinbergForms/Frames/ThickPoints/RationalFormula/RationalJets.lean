import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.RationalFormula.FreeModule
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Minimisers.Main
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Absorption.Main
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.IsolatingEquations.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.RationalApproximation.Main

namespace SteinbergForms.Thick

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Variety.Var intervalIntegral
open SteinbergRankThree.FreeModuleBetweenJets (excess_top_sup_of_compl integral_triangle)

section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {ψ : Cell G} {A B C D M : Ω.Sub Unit} {U V V' : Set Site} {σ Z : ℝ → Ω.Sub Unit} {c δ ε η K : ℝ}

variable (v) in
structure Reads (η c : ℝ) (ψ : Cell G) (U V : Set Site) (Z : ℝ → Ω.Sub Unit) (A M D : Ω.Sub Unit) : Prop where
  near {Y} : On U Y → |exc Y D - cut v ψ Z M Y| ≤ η * exc ⊤ M
  large : c * exc ⊤ M ≤ cut v ψ Z M ⊤
  tight {C : Ω.Sub Unit} : v.const C → On Vᶜ C → C ⊔ A = ⊤ → ∫ τ in 0..1, exc ⊤ (C ⊔ v.shade ψ τ M) ≤ η * exc ⊤ M

theorem reads_of_matches {F c'} (h : v.Matches ε K ψ (B ⊔ C) σ Z) (s : v.IsShade F ψ c' (B ⊔ C) σ) (k : v.KeepsShares δ V' B C σ)
    (e : S.IsCell ψ) (m : v.field (B ⊔ C)) (z : Monotone Z) (one : 1 ≤ K) (p : 0 ≤ δ) (small : ε + K * δ ≤ η) (le : A ≤ B) (sub : V' ⊆ V)
    (r : exc ⊤ (B ⊔ C) = exc ⊤ B * exc ⊤ C) (large : c * exc ⊤ (B ⊔ C) ≤ cut v ψ Z (B ⊔ C) ⊤)
    (d : ∀ Y, On U Y → exc Y D = ∫ τ in 0..1, exc Y (σ (τ / K) ⊔ Z τ)) : Reads v η c ψ U V Z A (B ⊔ C) D := by
  have pos := one_pos.trans_le one
  have x := v.monotone_shade e m
  have y : Monotone fun τ => σ (τ / K) := fun _ _ l => s.mono (by gcongr)
  have up {Z : ℝ → Ω.Sub Unit} (z : Monotone Z) (Y : Ω.Sub Unit) := (integral_triangle y x z Y).trans (add_le_add le_rfl
    ((integral_mono zero_le_one (SteinbergRankThree.Flags.integrable y (x.sup z) 0 1) (SteinbergRankThree.Flags.integrable y x 0 1) fun _ => excess_mono₃ le_rfl le_sup_left).trans h.le))
  have rest : 0 ≤ K * δ * exc ⊤ (B ⊔ C) := mul_nonneg (by positivity) (exc_nonneg ..)
  replace small := mul_le_mul_of_nonneg_right small (exc_nonneg ⊤ (B ⊔ C))
  refine ⟨fun {Y} o => ?_, large, fun {Y} c o g => ?_⟩
  · rw [d Y o, cut, abs_le]
    constructor <;> linarith [up z Y, integral_triangle x y z Y, h.ge]
  · have i {Y Y' : Ω.Sub Unit} := SteinbergRankThree.Flags.integrable (monotone_const (c := Y)) (s.mono.sup (monotone_const (c := Y')))
    have j {Y : Ω.Sub Unit} := SteinbergRankThree.Flags.integrable (monotone_const (c := Y)) s.mono 0 1
    have eq (X) : exc ⊤ (X ⊔ Y) = exc ⊤ X - exc Y X := by simp [exc, sup_comm]
    have a : ∫ τ in 0..1, exc ⊤ (σ τ ⊔ Y) ≤ δ * exc ⊤ (B ⊔ C) := by
      have := (abs_le.1 (k Y c (On.mono o (Set.compl_subset_compl.2 sub)))).1
      rw [show exc Y B = exc ⊤ B by rw [exc, exc, top_sup_eq, top_unique (g.ge.trans (sup_le_sup_left le _))]] at this
      simp only [eq, integral_sub j j, s.integral]
      rw [r]; linarith
    have b : ∫ τ in 0..1, exc ⊤ (σ (τ / K) ⊔ Y) ≤ K * (δ * exc ⊤ (B ⊔ C)) := by
      rw [integral_comp_div (fun τ => exc ⊤ (σ τ ⊔ Y)) pos.ne', smul_eq_mul, zero_div]
      exact mul_le_mul_of_nonneg_left ((integral_mono_interval le_rfl (by positivity) ((div_le_one pos).2 one)
        (.of_forall fun _ => exc_nonneg ..) (i 0 1)).trans a) pos.le
    simp only [sup_comm Y]
    linarith [up (monotone_const (c := Y)) ⊤]

omit [IsRich Ω]

structure Apart (U V V' : Set Site) (A B C : Ω.Sub Unit) : Prop where
  countable : U.Countable ∧ V.Countable ∧ V'.Countable
  disjoint : Disjoint U V ∧ Disjoint (U ∪ V) V'
  on : On U A ∧ On V B ∧ On V' C
  pos : 0 < exc ⊤ A ∧ 0 < exc ⊤ B ∧ 0 < exc ⊤ C

namespace Apart

variable (h : Apart U V V' A B C)
include h

theorem emb {L : Lin} [Tensor L] [Complete L] (j : SitedFieldEmbedding Ω L) : Apart U V V' (j A) (j B) (j C) := ⟨h.1, h.2, by simpa using h.3, by simpa only [excess_top_embedding] using h.4⟩

theorem left : Disjoint U (V ∪ V') := h.disjoint.1.union_right (h.disjoint.2.mono_left Set.subset_union_left)

theorem right : On (V ∪ V') (B ⊔ C) ∧ 0 < exc ⊤ (B ⊔ C) := ⟨Class.sup _ (On.inl h.on.2.1) (On.inr h.on.2.2), (mul_pos h.pos.2.1 h.pos.2.2).trans_eq
  (excess_top_sup_of_compl h.on.2.1 (On.mono h.on.2.2 (h.disjoint.2.mono_left Set.subset_union_right).subset_compl_left)).symm⟩

theorem all : On (U ∪ (V ∪ V')) (A ⊔ B ⊔ C) ∧ 0 < exc ⊤ (A ⊔ B ⊔ C) := by
  obtain ⟨o, p⟩ := h.right
  rw [sup_assoc]
  exact ⟨Class.sup _ (On.inl h.on.1) (On.inr o), (mul_pos h.pos.1 p).trans_eq (excess_top_sup_of_compl h.on.1 (On.mono o h.left.subset_compl_left)).symm⟩

end Apart

end

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} (R : 𝓕.Family) {t : Width} {ε : ℝ}

theorem plateau_star {V : Set G} (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Cell G in G.plateau t, V ∈ 𝓝ˢ ψ.star.supp :=
  (plateau_support (inv_mem_nhds_one G (interior_mem_nhds.2 n))).mono fun ψ h => subset_interior_iff_mem_nhdsSet.1 (ψ.supp_star_eq ▸ Set.inv_subset.2 h)

theorem exists_reads_emb {x a b K δ : ℝ} (x1 : 1 ≤ x) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hK : K = 24576 * Fintype.card R.I * x ^ 2 * (1 + b) ^ (2 * G.m)) (δ0 : 0 < δ)
    (small : δ * (120 * x * K) ^ 2 ≤ 1) (i) : ∀ᶠ θ in 𝓝[>] 0, ∀ {ψ χ : Cell G}, R.Cells ψ → (R.τ i).app ψ = χ → (R.ρ i).S.nhd ∈ 𝓝ˢ χ.supp →
      (R.ρ i).S.nhd ∈ 𝓝ˢ χ.star.supp → ∀ᶠ β in G.thin, ∀ᶠ w : Width in atTop, ∀ {U V V' Y A B C A' D}, Apart U V V' A B C → On U Y →
        R.weight ψ Y A ≤ δ * exc ⊤ A → A' ≤ R.emb i A → (R.v i).Isolates δ w χ β (R.emb i Y) (R.emb i A) → (R.v i).Has δ w β (sys ⊤ (R.emb i B)) →
          (R.v i).Spread (1 / 48) (a - 1) w (sys ⊤ (R.emb i B)) → (R.v i).Spread (1 / (192 * x)) (b - 1) w (sys ⊤ (R.emb i B)) →
            (R.v i).Spread θ θ w (sys ⊤ (R.emb i C)) → R.Keeps ψ θ V' (A ⊔ B) C →
              (∀ Y, On U Y → exc Y D = ∫ τ in 0..1, exc Y (R.emb i (R.shade ψ (τ / K) (A ⊔ B ⊔ C)) ⊔ (R.v i).floor (τ * (χ.area / G.vol w)) (R.emb i (B ⊔ C)))) →
                Reads (R.v i) (1 / x) (1 / (384 * (1 + a) ^ (2 * G.m))) χ U V' (fun τ => (R.v i).floor (τ * (χ.area / G.vol w)) (R.emb i (B ⊔ C))) A'
                  (R.emb i (A ⊔ B ⊔ C)) D := by
  have pow {a : ℝ} (p : 0 ≤ a) : 1 ≤ (1 + a) ^ (2 * G.m) := one_le_pow₀ (by linarith)
  have n : (1 : ℝ) ≤ Fintype.card R.I := mod_cast Fintype.card_pos
  have one : 1 ≤ K := by grw [hK, ← pow b0, ← x1, ← n]; norm_num
  rw [← le_div_iff₀ (by positivity)] at small
  obtain ⟨θ₀, p₀, core⟩ := (R.v i).exists_matches (R.ρ i).range_le (R.ρ i).range_floor (c := 1 / Fintype.card R.I) (ε := 1 / (2 * x)) (ρ := b)
    (L := 96 * x * (1 + b) ^ (2 * G.m)) (η := 1 / (60 * x * K)) (by positivity) (by positivity) (by nlinarith only [pow b0, x1]) (le_of_eq (by field))
    (by positivity) le_rfl one (by rw [hK]; field_simp; linarith only [x1]) (by positivity) (by grw [← one, ← x1]; norm_num) (by field_simp; linarith only [one])
    δ0 (small.trans_eq (by field))
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < θ₀ ⊓ δ ⊓ 1 ⊓ (1 / 48) ⊓ (1 / (192 * x)))] with θ ⟨z, l⟩ ψ χ cells eq u u'
  simp only [le_inf_iff] at l
  obtain ⟨⟨⟨⟨l₀, lδ⟩, l₁⟩, l₂⟩, l₃⟩ := l
  have e : (R.ρ i).S.IsCell χ := eq ▸ cells i
  filter_upwards [core u u' e.2] with β core
  filter_upwards [core, (R.v i).eventually_le_integral_floor (ρ := a) (by linarith only [pow a0]) le_rfl e, Width.eventually_pos]
    with w core large w₀ U V V' Y A B C A' D h oY wt le iso has dB dB' dC keeps val
  have k := h.emb (R.emb i)
  have m (X : Fn.Sub Unit) := (R.emb i).range_self X
  have f (X : Fn.Sub Unit) := (R.ρ i).mem X
  have shade := cells.isShade (A ⊔ B ⊔ C) i
  specialize keeps i
  simp only [Hom.map_sup, eq] at val keeps shade ⊢
  have deg {ε a ε'} (d : (R.v i).Spread ε (a - 1) w (sys ⊤ (R.emb i B))) (l : ε + θ ≤ ε') : (R.v i).Spread ε' a w (sys ⊤ (R.emb i B ⊔ R.emb i C)) := by
    rw [← top_inf_eq ⊤, ← sys_mul_of_disjoint (h.disjoint.2.mono_left Set.subset_union_right) (Class.top _) k.on.2.1 (Class.top _) k.on.2.2]
    exact (d.mul dC).mono w₀ l (by linarith only [l₁])
  replace large := large (f A) (Class.sup _ (f B) (f C)) (On.indep_compl k.on.1 (On.mono k.right.1 h.left.subset_compl_left)) (deg dB (by linarith only [l₂]))
  rw [← sup_assoc] at large
  replace core := core h.countable.1 h.countable.2.1 h.countable.2.2 h.disjoint.1 h.disjoint.2 (m A) (m B) (m C) ((R.emb i).on oY)
    k.on.1 k.on.2.1 k.on.2.2 k.all.2 iso has (deg dB' (by grw [l₃]; exact le_of_eq (by field))) (dC.mono w₀ l₀ l₀) shade
    (fun Y c o => (keeps Y c o).trans (mul_le_mul_of_nonneg_right lδ (mul_nonneg (exc_nonneg ..) (exc_nonneg ..)))) fun Y' o => by
      rw [sup_assoc, ← Hom.map_sup, excess_top_embedding, excess_top_embedding]
      exact (cells.integral_excess_emb_le_mul_excess_top (On.mono oY h.left.subset_compl_right) o (On.mono h.on.1 h.left.subset_compl_right)
        (by rw [compl_compl]; exact h.right.1)).trans (mul_le_mul_of_nonneg_right (add_le_add wt le_rfl) (exc_nonneg ..))
  exact reads_of_matches core shade keeps e (Class.sup _ (Class.sup _ (f A) (f B)) (f C))
    (((R.v i).monotone_floor _).monotone_comp_mul_const_price (div_nonneg χ.area_nonneg (G.vol_pos w₀).le)) one z.le (by grw [lδ, small]; field_simp; nlinarith only [one, x1])
    (le.trans le_sup_left) le_rfl (excess_top_sup_of_compl (Class.sup _ (On.inl k.on.1) (On.inr k.on.2.1)) (On.mono k.on.2.2 h.disjoint.2.subset_compl_left))
    (large.trans_eq' (by field)) val

theorem exists_reads [IsRich E] (pads : R.HasPads) (pt : t.Pos) (iso : R.HasIsolation t) (p : 0 < ε) :
    ∃ c > 0, ∃ η > 0, η ≤ c * ε ∧ ∀ᶠ ψ in G.plateau t, ∀ {ι : Type} [Finite ι] (A : ι → Fn.Sub Unit) {U : Set Site}, U.Countable →
      (∀ j, On U (A j) ∧ 0 < exc ⊤ (A j)) → ∃ (M : Fn.Sub Unit) (Z : ℝ → Fn.Sub Unit) (V : Set Site), V.Countable ∧ Disjoint U V ∧
        (On V M ∧ 0 < exc ⊤ M) ∧ Monotone Z ∧ (∀ τ, 𝓕.const.range (Z τ) ∧ On V (Z τ)) ∧ ∀ j, ∃ D, ∀ i,
          Reads (R.v i) η c ((R.τ i).app ψ) U V (fun τ => R.emb i (Z τ)) (R.emb i (A j)) (R.emb i (A j ⊔ M)) (R.emb i D) := by
  obtain ⟨n, pads⟩ := pads
  obtain ⟨e, le⟩ := exists_nat_one_div_lt p
  let X : Polynomial ℕ := (e + 1) * (384 * (1 + (.X ^ n + 1)) ^ (2 * G.m))
  let L : Polynomial ℕ := 24576 * Fintype.card R.I * X ^ 2 * (1 + ((384 * X + .X) ^ n + 1)) ^ (2 * G.m)
  obtain ⟨r, pads, big, small⟩ := (pads.and ((eventually_ge_atTop 96).and
    ((SteinbergRankThree.Pads.summable_bulk (9 * (120 * X * L) ^ 2)).tendsto_atTop_zero.eventually_le_const one_pos))).exists
  obtain ⟨x, K, hx, hK, small⟩ : ∃ (x : ℕ) (K : ℝ), (x : ℝ) = (e + 1) * (384 * (1 + (r ^ n + 1)) ^ (2 * G.m)) ∧
      K = 24576 * Fintype.card R.I * x ^ 2 * (1 + ((384 * x + r : ℕ) ^ n + 1)) ^ (2 * G.m) ∧ 9 * 2⁻¹ ^ r * (120 * x * K) ^ 2 ≤ 1 :=
    ⟨X.eval r, (L.eval r : ℕ), by simp [X], by simp [L], small.trans_eq' (by simp; ring)⟩
  have x1 : (1 : ℝ) ≤ x := Nat.one_le_cast.2 ((Nat.cast_pos (α := ℝ)).1 (by rw [hx]; positivity))
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨θ, core, z⟩ := ((eventually_all.2 (exists_reads_emb R (a := r ^ n + 1) x1 (by positivity) (by positivity) hK (by positivity) small)).and
    self_mem_nhdsWithin).exists
  refine ⟨1 / (384 * (1 + (r ^ n + 1)) ^ (2 * G.m)), by positivity, 1 / x, by positivity, by grw [← le, hx]; exact le_of_eq (by field), ?_⟩
  filter_upwards [pads t pt θ z, iso (9 * 2⁻¹ ^ r) (by positivity), R.plateau_cells pt, eventually_all.2 fun i => (R.τ i).tendsto_app_plateau.eventually
    ((plateau_nhdsSet (R.ρ i).S.nhd_mem).and (plateau_star (R.ρ i).S.nhd_mem))] with ψ pads ⟨Y₀, E₀, pE, holds, iso⟩ cells cell ι _ A U cU hA
  choose w₀ iso using iso
  obtain ⟨β, pads, core⟩ := (pads.and (eventually_all.2 fun i => (R.τ i).tendsto_app_thin.eventually
    ((iso i).and (core i cells rfl (cell i).1 (cell i).2)))).exists
  obtain ⟨Y, E, U', cU', d, oY, oE, eq⟩ := (sys Y₀ E₀).exists_off cU
  obtain ⟨pE, holds, iso⟩ : 0 < exc ⊤ E ∧ R.weight ψ Y E ≤ 9 * 2⁻¹ ^ r * exc ⊤ E ∧
      ∀ i, (R.v i).Isolates (9 * 2⁻¹ ^ r) (w₀ i) ((R.τ i).app ψ) ((R.τ i).app β) (R.emb i Y) (R.emb i E) := by
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq.symm
    rw [cells.weight_perm, Isolation.excess_top_perm]
    exact ⟨pE, holds, fun i => by simpa only [SitedFieldEmbedding.map_perm] using (core i).1.perm g⟩
  have oA j : On U'ᶜ (A j) := On.mono (hA j).1 d.subset_compl_right
  have hN j : On (U ∪ U') (E ⊔ A j) ∧ 0 < exc ⊤ (E ⊔ A j) :=
    ⟨Class.sup _ (On.inr oE) (On.inl (hA j).1), (mul_pos pE (hA j).2).trans_eq (excess_top_sup_of_compl oE (oA j)).symm⟩
  have grow i : Tendsto (fun s : ℝ => s • (R.τ i).scale) atTop atTop := tendsto_atTop.2 fun w =>
    eventually_all.2 fun j => (tendsto_id.atTop_mul_const ((R.τ i).scale_pos j)).eventually_ge_atTop (w j)
  obtain ⟨s, ⟨B, C, V, V', cV, cV', d₁, d₂, oB, oC, pB, pC, keeps, pads⟩, wide⟩ := ((pads (384 * x + r) _ _ (cU.union cU') hN).and_eventually
    (eventually_all.2 fun i => (grow i).eventually ((core i).2.and (eventually_ge_atTop (w₀ i))))).exists
  have h : Apart U' V V' E B C := ⟨⟨cU', cV, cV'⟩,
    ⟨d₁.mono_left Set.subset_union_right, d₂.mono_left (Set.union_subset_union_left _ Set.subset_union_right)⟩, ⟨oE, oB, oC⟩, pE, pB, pC⟩
  let W := SteinbergRankThree.Flags.excess 𝓕.const.range
  have mono := (W.monotone (A := B ⊔ C) trivial).monotone_comp_mul_const_price (div_nonneg ψ.area_nonneg ((even_two_mul G.m).pow_nonneg s))
  refine ⟨_, _, _, cU'.union (cV.union cV'), d.union_right ((d₁.union_right (d₂.mono_left Set.subset_union_left)).mono_left Set.subset_union_left),
    h.all, mono, fun τ => ⟨W.mem trivial _, On.inr (W.on trivial h.right.1 _)⟩, fun j => ?_⟩
  have k : Apart (U ∪ U') V V' (E ⊔ A j) B C := ⟨⟨cU.union cU', cV, cV'⟩, ⟨d₁, d₂⟩, ⟨(hN j).1, oB, oC⟩, (hN j).2, pB, pC⟩
  obtain ⟨T, f, -, dT, val⟩ := R.exists_stacks ((cU.union cU').union (cV.union cV'))
  have ⟨val, _⟩ := val (((cells.monotone_shade (E ⊔ A j ⊔ B ⊔ C)).comp (monotone_div_right_of_nonneg K0)).sup mono)
    fun _ => On.mono (Class.sup _ (cells.on_shade k.all.1 _) (On.inr (W.on trivial h.right.1 _))) dT.subset_compl_right
  generalize f _ = D at val
  refine ⟨D, fun i => ?_⟩
  obtain ⟨has, dC, dB⟩ := pads i
  obtain ⟨core, wide⟩ := wide i
  rw [Scaling.area_app, G.vol_smul, mul_comm (s ^ _), mul_div_mul_left _ _ (G.vol_pos (R.τ i).scale_pos).ne'] at core
  simp only [(R.ρ i).floor_emb, add_sub_cancel_right] at core
  have wt := cells.weight_mul (Class.top _) oY oE (Class.top _) (oA j)
  rw [inf_top_eq] at wt
  replace iso := ((iso i).mono le_rfl wide).sup ((R.ρ i).mem (A j))
    (On.indep_compl ((R.emb i).on oY) ((R.emb i).on (oA j))) (On.indep_compl ((R.emb i).on oE) ((R.emb i).on (oA j)))
  rw [← Hom.map_sup] at iso
  have less (k : ℕ) {ε : ℝ} (m) (l : 2 / k ≤ ε) : (R.v i).Spread ε _ _ _ := (dB k m).imp fun _ h => ⟨h.1.mono l le_rfl, h.2⟩
  have r := core k (On.inr oY) (by rw [wt, excess_top_sup_of_compl oE (oA j), ← mul_assoc]; exact mul_le_mul_of_nonneg_right holds (exc_nonneg ..))
    ((R.emb i).mono le_sup_right) iso has (less r (by simp) (by grw [← big]; norm_num))
    (less (384 * x + r) (by simp) (by push_cast; field_simp; linarith only [r.cast_nonneg (α := ℝ)])) dC (keeps j)
    fun Y o => (val (R.emb i) Y (On.mono (On.inl o) dT.subset_compl_right)).trans (by simp [W])
  rw [← sup_assoc, ← sup_assoc, sup_comm (A j)]
  exact ⟨fun o => r.near (On.inl o), r.large, fun c o => r.tight c (On.mono o (Set.compl_subset_compl.2 fun _ h => .inr (.inr h)))⟩

end SteinbergForms.Thick
