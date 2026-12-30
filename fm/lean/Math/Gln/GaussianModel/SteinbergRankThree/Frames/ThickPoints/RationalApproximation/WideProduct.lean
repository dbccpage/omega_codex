import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.RationalApproximation.FreeModule
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Isolation.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.Basic

namespace SteinbergRankThree.FreeModuleBetweenJets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface.Var intervalIntegral

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {ψ : Profile G} {A B C D M : Ω.Sub Unit} {U V V' : Set Site} {σ Z : ℝ → Ω.Sub Unit} {c δ ε η K : ℝ}

variable (v) in
structure Reads (η c : ℝ) (ψ : Profile G) (U V : Set Site) (Z : ℝ → Ω.Sub Unit) (A M D : Ω.Sub Unit) : Prop where
  near {Y} : On U Y → |exc Y D - cut v ψ Z M Y| ≤ η * exc ⊤ M
  large : c * exc ⊤ M ≤ cut v ψ Z M ⊤
  tight {C : Ω.Sub Unit} : v.const C → On Vᶜ C → C ⊔ A = ⊤ → ∫ τ in 0..1, exc ⊤ (C ⊔ v.shade ψ τ M) ≤ η * exc ⊤ M

theorem integral_triangle {X X' : ℝ → Ω.Sub Unit} (x : Monotone X) (x' : Monotone X') (z : Monotone Z) (Y : Ω.Sub Unit) :
    ∫ τ in 0..1, exc Y (X' τ ⊔ Z τ) ≤ (∫ τ in 0..1, exc Y (X τ ⊔ Z τ)) + ∫ τ in 0..1, exc (X τ) (X' τ ⊔ Z τ) := by
  have a := Flags.integrable (monotone_const (c := Y)) (x.sup z) 0 1
  have b := Flags.integrable x (x'.sup z) 0 1
  refine (integral_mono zero_le_one (Flags.integrable monotone_const (x'.sup z) 0 1) (a.add b) fun τ => ?_).trans (integral_add a b).le
  exact (excess_triangle₄ _ (X τ ⊔ Z τ) _).trans (add_le_add le_rfl (excess_sup_of_le₅ le_sup_right _).le)

theorem reads_of_matches {R : v.Symmetries Φ} {c'} (h : v.Matches ε K ψ (B ⊔ C) σ Z) (s : R.IsShade ψ c' (B ⊔ C) σ) (k : v.KeepsShares δ V' B C σ)
    (e : S.IsCell ψ) (m : v.field (B ⊔ C)) (z : Monotone Z) (one : 1 ≤ K) (p : 0 ≤ δ) (small : ε + K * δ ≤ η) (le : A ≤ B) (sub : V' ⊆ V)
    (r : exc ⊤ (B ⊔ C) = exc ⊤ B * exc ⊤ C) (large : c * exc ⊤ (B ⊔ C) ≤ cut v ψ Z (B ⊔ C) ⊤)
    (d : ∀ Y, On U Y → exc Y D = ∫ τ in 0..1, exc Y (σ (τ / K) ⊔ Z τ)) : Reads v η c ψ U V Z A (B ⊔ C) D := by
  have pos := one_pos.trans_le one
  have x := v.monotone_shade e m
  have y : Monotone fun τ => σ (τ / K) := fun _ _ l => s.mono (by gcongr)
  have up {Z : ℝ → Ω.Sub Unit} (z : Monotone Z) (Y : Ω.Sub Unit) := (integral_triangle y x z Y).trans (add_le_add le_rfl
    ((integral_mono zero_le_one (Flags.integrable y (x.sup z) 0 1) (Flags.integrable y x 0 1) fun _ => excess_mono₃ le_rfl le_sup_left).trans h.le))
  have rest : 0 ≤ K * δ * exc ⊤ (B ⊔ C) := mul_nonneg (by positivity) (exc_nonneg ..)
  replace small := mul_le_mul_of_nonneg_right small (exc_nonneg ⊤ (B ⊔ C))
  refine ⟨fun {Y} o => ?_, large, fun {Y} c o g => ?_⟩
  · rw [d Y o, cut, abs_le]
    constructor <;> linarith [up z Y, integral_triangle x y z Y, h.ge]
  · have i {Y Y' : Ω.Sub Unit} := Flags.integrable (monotone_const (c := Y)) (s.mono.sup (monotone_const (c := Y')))
    have j {Y : Ω.Sub Unit} := Flags.integrable (monotone_const (c := Y)) s.mono 0 1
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

theorem excess_top_act (R : v.Symmetries Φ) (φ) (a : R.field A) : exc ⊤ (R.act φ A) = exc ⊤ A := by
  rw [excess_of_ge₂ le_top, excess_of_ge₂ le_top, (R.act φ).rk_eq a]

theorem monotone_act (R : v.Symmetries Φ) (φ) (z : Monotone Z) (m : ∀ τ, R.field (Z τ)) : Monotone fun τ => R.act φ (Z τ) :=
  fun _ _ l => (R.act φ).mono (m _) (m _) (z l)

theorem exists_stack (R : v.Symmetries Φ) (z : Monotone Z) (m : ∀ τ, R.field (Z τ)) (c : U.Countable) (o : ∀ τ, On U (Z τ)) :
    ∃ D, R.field D ∧ ∀ φ Y, On U Y → exc Y (R.act φ D) = ∫ τ in 0..1, exc Y (R.act φ (Z τ)) := by
  obtain ⟨u, V, w, k, -, d, on⟩ := IsEnergyMinimisingPair.exists_label R.rich c
  have h := u.hasIntegral_of_monotone z fun τ => on.off_of_disjoint d (o τ)
  replace k : u.In R.field.toClass := fun _ => R.le (k _)
  refine ⟨_, h.mem R.field.closed k m, fun φ Y y => ?_⟩
  have x : (R.act φ).toPPoint.Extends (R.act φ) := ⟨le_rfl, fun _ => rfl⟩
  exact (w.value x.toFound k).exc_eq_intervalIntegral (Label.hasIntegral_on (S := V) (fun E => (R.act φ).on (k E) (on E)) (On.mono y d.subset_compl_right))
    (h.value x.toFound R.field.closed k m)

theorem plateau_star {V : Set G} {t : ℝ} (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Profile G in plateau G t, V ∈ 𝓝ˢ (tsupport ψ.star) :=
  (plateau_support (inv_mem_nhds_one G (interior_mem_nhds.2 n))).mono fun ψ h =>
    subset_interior_iff_mem_nhdsSet.1 ((closure_minimal (t := (tsupport ψ)⁻¹) (fun _ m => subset_tsupport ψ m) (isClosed_tsupport ψ).inv).trans
      (Set.inv_subset.2 h))

theorem act_sup (R : v.Symmetries Φ) (φ) (a : R.field A) (b : R.field B) : R.act φ (A ⊔ B) = R.act φ A ⊔ R.act φ B := (R.act φ).map_sup a b

structure Apart (R : v.Symmetries Φ) (U V V' : Set Site) (A B C : Ω.Sub Unit) : Prop where
  countable : U.Countable ∧ V.Countable ∧ V'.Countable
  disjoint : Disjoint U V ∧ Disjoint (U ∪ V) V'
  mem : R.field A ∧ R.field B ∧ R.field C
  on : On U A ∧ On V B ∧ On V' C
  pos : 0 < exc ⊤ A ∧ 0 < exc ⊤ B ∧ 0 < exc ⊤ C

namespace Apart
variable {R : v.Symmetries Φ} (h : Apart R U V V' A B C)
include h

theorem act (φ) : Apart R U V V' (R.act φ A) (R.act φ B) (R.act φ C) := by
  obtain ⟨k, d, ⟨a, b, c⟩, ⟨x, y, z⟩, p⟩ := h
  exact ⟨k, d, ⟨R.act.mem φ a, R.act.mem φ b, R.act.mem φ c⟩, ⟨(R.act φ).on a x, (R.act φ).on b y, (R.act φ).on c z⟩,
    by rwa [excess_top_act R φ a, excess_top_act R φ b, excess_top_act R φ c]⟩

theorem left : Disjoint U (V ∪ V') := h.disjoint.1.union_right (h.disjoint.2.mono_left Set.subset_union_left)

theorem right : R.field (B ⊔ C) ∧ On (V ∪ V') (B ⊔ C) ∧ 0 < exc ⊤ (B ⊔ C) :=
  ⟨Class.sup _ h.mem.2.1 h.mem.2.2, Class.sup _ (On.inl h.on.2.1) (On.inr h.on.2.2), (mul_pos h.pos.2.1 h.pos.2.2).trans_eq
    (excess_top_sup_of_compl h.on.2.1 (On.mono h.on.2.2 (h.disjoint.2.mono_left Set.subset_union_right).subset_compl_left)).symm⟩

theorem all : R.field (A ⊔ B ⊔ C) ∧ On (U ∪ (V ∪ V')) (A ⊔ B ⊔ C) ∧ 0 < exc ⊤ (A ⊔ B ⊔ C) := by
  obtain ⟨m, o, p⟩ := h.right
  rw [sup_assoc]
  exact ⟨Class.sup _ h.mem.1 m, Class.sup _ (On.inl h.on.1) (On.inr o), (mul_pos h.pos.1 p).trans_eq (excess_top_sup_of_compl h.on.1 (On.mono o h.left.subset_compl_left)).symm⟩

end Apart

variable [v.Pointed] (R : v.Setting Φ) {s : Finset Φ}

theorem exists_reads_act (ne : s.Nonempty) (ρ : ℝ) : ∃ c > 0, ∀ η > 0, ∃ K ≥ (1 : ℝ), ∃ δ > 0, ∀ {ψ χ : Profile G}, ∀ φ ∈ s, R.Cells s ψ →
    (R.scaling φ).app ψ = χ → S.nhd ∈ 𝓝ˢ (tsupport χ) → S.nhd ∈ 𝓝ˢ (tsupport χ.star) → ∀ᶠ β in thin G, ∀ᶠ w : ℝ in atTop,
      ∀ {U V V' Y A B C A' D}, Apart R.toSymmetries U V V' A B C → R.field Y → On U Y → R.weight s ψ Y A ≤ δ * exc ⊤ A → A' ≤ R.act φ A →
        v.Isolates δ w χ β (R.act φ Y) (R.act φ A) → v.Has δ w β (sys ⊤ (R.act φ B)) → v.DegLe (sys ⊤ (R.act φ B)) (ρ * w) →
          v.DegLe (sys ⊤ (R.act φ C)) (min δ 1 * w) → ∀ δ' ∈ Set.Icc 0 (min δ (η / 2 / K)),
            v.KeepsShares δ' V' (R.act φ (A ⊔ B)) (R.act φ C) (fun τ => R.act φ (R.shade s ψ τ (A ⊔ B ⊔ C))) →
              (∀ Y, On U Y → exc Y D = ∫ τ in 0..1, exc Y (R.act φ (R.shade s ψ (τ / K) (A ⊔ B ⊔ C) ⊔ v.floor (τ * (χ.area / w ^ 2)) (B ⊔ C)))) →
                Reads v η c χ U V' (fun τ => R.act φ (v.floor (τ * (χ.area / w ^ 2)) (B ⊔ C))) A' (R.act φ (A ⊔ B ⊔ C)) D := by
  obtain ⟨c, pc, large⟩ := v.exists_le_integral_floor (ρ + 1)
  refine ⟨c, pc, fun η p => ?_⟩
  obtain ⟨K, one, δ, pδ, core⟩ := R.exists_matches (c := 1 / s.card) ρ (by simpa using ne) (half_pos p)
  refine ⟨K, one, δ, pδ, fun {ψ χ} φ m cells eq u u' => ?_⟩
  have e : S.IsCell χ := eq ▸ cells.cell φ m
  filter_upwards [core u u' e.2] with β core
  filter_upwards [core, large u e.2, eventually_ge_atTop 0] with w core large w₀ U V V' Y A B C A' D h y oY wt le iso has dB dC δ' ⟨z, l⟩ keeps val
  rw [le_min_iff, le_div_iff₀' (one_pos.trans_le one)] at l
  have k := h.act φ
  have ⟨a, b, c⟩ := h.mem
  have sup {X X' : Ω.Sub Unit} (x : R.field X) (x' : R.field X') := act_sup R.toSymmetries φ x x'
  have shade := cells.isShade h.all.1 m
  have ab : R.field (A ⊔ B) := Class.sup _ a b
  simp only [sup (cells.field_shade h.all.1 _) (R.le (R.const_floor h.right.1 _)), R.act_floor h.right.1, sup b c] at val ⊢
  rw [sup a b] at keeps
  rw [eq, sup ab c, sup a b] at shade
  rw [sup ab c, sup a b]
  have eqn Y' (o : On (V ∪ V')ᶜ Y') := cells.integral_excess_act_shade_le a y h.right.1 (On.mono oY h.left.subset_compl_right) o
    (On.mono h.on.1 h.left.subset_compl_right) (by rw [compl_compl]; exact h.right.2.1) φ
  have deg := dB.mul (dC.mono (mul_le_mul_of_nonneg_right (min_le_right ..) w₀))
  rw [sys_mul_of_disjoint (h.disjoint.2.mono_left Set.subset_union_right) (Class.top _) k.on.2.1 (Class.top _) k.on.2.2, top_inf_eq, ← add_mul] at deg
  replace large := large (R.field_le k.mem.1) (R.field_le k.right.1) (On.indep_compl k.on.1 (On.mono k.right.2.1 h.left.subset_compl_left)) deg
  rw [← sup_assoc] at large
  replace core := core h.countable.1 h.countable.2.1 h.countable.2.2 h.disjoint.1 h.disjoint.2 k.mem.1 k.mem.2.1 k.mem.2.2 ((R.act φ).on y oY)
    k.on.1 k.on.2.1 k.on.2.2 k.all.2.2 iso has dB (dC.mono (mul_le_mul_of_nonneg_right (min_le_left ..) w₀)) shade
    (fun Y c o => (keeps Y c o).trans (mul_le_mul_of_nonneg_right l.1 (mul_nonneg (exc_nonneg ..) (exc_nonneg ..)))) fun Y' o => by
      rw [sup_assoc, ← sup b c, excess_top_act _ _ h.right.1, excess_top_act _ _ a]
      exact (eqn Y' o).trans (mul_le_mul_of_nonneg_right (add_le_add wt le_rfl) (exc_nonneg ..))
  exact reads_of_matches core shade keeps e (R.field_le k.all.1)
    (fun _ _ l => v.monotone_floor _ (mul_le_mul_of_nonneg_right l (div_nonneg χ.area_nonneg (sq_nonneg w)))) one z (by linarith only [l.2])
    (le.trans le_sup_left) le_rfl (excess_top_sup_of_compl (Class.sup _ (On.inl k.on.1) (On.inr k.on.2.1)) (On.mono k.on.2.2 h.disjoint.2.subset_compl_left)) large val

theorem exists_reads (pads : R.HasPads) (iso : R.HasIsolation) (ne : s.Nonempty) :
    ∃ c > 0, ∀ t > 0, ∀ η > 0, ∀ᶠ ψ in plateau G t, ∀ {ι : Type} [Finite ι] (A : ι → Ω.Sub Unit) {U : Set Site}, U.Countable →
      (∀ i, R.field (A i) ∧ On U (A i) ∧ 0 < exc ⊤ (A i)) → ∃ (M : Ω.Sub Unit) (Z : ℝ → Ω.Sub Unit) (V : Set Site), V.Countable ∧ Disjoint U V ∧
        (R.field M ∧ On V M ∧ 0 < exc ⊤ M) ∧ Monotone Z ∧ (∀ τ, R.const (Z τ) ∧ On V (Z τ)) ∧ ∀ i, ∃ D, R.field D ∧ ∀ φ ∈ s,
          Reads v η c ((R.scaling φ).app ψ) U V (fun τ => R.act φ (Z τ)) (R.act φ (A i)) (R.act φ (A i ⊔ M)) (R.act φ D) := by
  obtain ⟨ρ, pads⟩ := pads s ne
  obtain ⟨c, pc, core⟩ := exists_reads_act R ne ρ
  refine ⟨c, pc, fun t pt η p => ?_⟩
  obtain ⟨K, one, δ₀, p₀, core⟩ := core η p
  obtain ⟨δ, pδ, l₀, l₁, l₂⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ 1 ∧ δ ≤ η / 2 / K := ⟨min δ₀ (min 1 (η / 2 / K)), by positivity, by simp⟩
  filter_upwards [pads t pt δ pδ, iso s t pt δ₀ p₀, s.eventually_all.2 fun φ _ => (R.scaling φ).tendsto_app_plateau.eventually
    ((plateau_nhdsSet S.nhd_mem).and ((plateau_star S.nhd_mem).and plateau_ne_zero))] with ψ pads ⟨Y₀, E₀, w₀, y₀, e₀, pE, holds, iso⟩ cell ι _ A U cU hA
  have cells : R.Cells s ψ := ⟨ne, fun φ m => ⟨subset_of_mem_nhdsSet (cell φ m).1, (cell φ m).2.2⟩⟩
  obtain ⟨β, pads, iso, core⟩ := (pads.and (iso.and (s.eventually_all.2 fun φ m =>
    (R.scaling φ).tendsto_app_thin.eventually (core φ m cells rfl (cell φ m).1 (cell φ m).2.1)))).exists
  obtain ⟨Y, E, U', cU', d, oY, oE, eq⟩ := (sys Y₀ E₀).exists_off cU
  obtain ⟨y, e, pE, holds, iso⟩ : R.field Y ∧ R.field E ∧ 0 < exc ⊤ E ∧ R.weight s ψ Y E ≤ δ₀ * exc ⊤ E ∧
      ∀ φ ∈ s, v.Isolates δ₀ w₀ ((R.scaling φ).app ψ) ((R.scaling φ).app β) (R.act φ Y) (R.act φ E) := by
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq.symm
    rw [cells.weight_perm e₀ y₀, show exc ⊤ (perm g E₀) = exc ⊤ E₀ by simpa using (perm g).excess_hom_eq ⊤ E₀]
    exact ⟨R.field.perm_mem g y₀, R.field.perm_mem g e₀, pE, cells.weight_le holds, fun φ m => by
      rw [(R.act φ).map_perm g y₀, (R.act φ).map_perm g e₀]; exact (iso φ m).perm g⟩
  have oA i : On U'ᶜ (A i) := On.mono (hA i).2.1 d.subset_compl_right
  have hN i : R.field (E ⊔ A i) ∧ On (U ∪ U') (E ⊔ A i) ∧ 0 < exc ⊤ (E ⊔ A i) :=
    ⟨Class.sup _ e (hA i).1, Class.sup _ (On.inr oE) (On.inl (hA i).2.1), (mul_pos pE (hA i).2.2).trans_eq (excess_top_sup_of_compl oE (oA i)).symm⟩
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨w, ⟨B, C, V, V', cV, cV', d₁, d₂, b, c', oB, oC, pB, pC, pads⟩, wide⟩ := ((pads n _ _ (cU.union cU') fun i => hN (num.symm i)).and_eventually
    (s.eventually_all.2 fun φ m => (tendsto_id.const_mul_atTop (R.scaling φ).scale_pos).eventually ((core φ m).and (eventually_ge_atTop w₀)))).exists
  have h : Apart R.toSymmetries U' V V' E B C := ⟨⟨cU', cV, cV'⟩,
    ⟨d₁.mono_left Set.subset_union_right, d₂.mono_left (Set.union_subset_union_left _ Set.subset_union_right)⟩, ⟨e, b, c'⟩, ⟨oE, oB, oC⟩, pE, pB, pC⟩
  have mono : Monotone fun τ => v.floor (τ * (ψ.area / w ^ 2)) (B ⊔ C) := fun _ _ l =>
    v.monotone_floor _ (mul_le_mul_of_nonneg_right l (div_nonneg ψ.area_nonneg (sq_nonneg w)))
  refine ⟨_, _, _, cU'.union (cV.union cV'), d.union_right ((d₁.union_right (d₂.mono_left Set.subset_union_left)).mono_left Set.subset_union_left),
    h.all, mono, fun τ => ⟨R.const_floor h.right.1 _, On.inr (v.on_floor h.right.2.1 _)⟩, fun i => ?_⟩
  have k : Apart R.toSymmetries (U ∪ U') V V' (E ⊔ A i) B C := ⟨⟨cU.union cU', cV, cV'⟩, ⟨d₁, d₂⟩, ⟨(hN i).1, b, c'⟩, ⟨(hN i).2.1, oB, oC⟩, (hN i).2.2, pB, pC⟩
  obtain ⟨D, hD, val⟩ := exists_stack R.toSymmetries (Z := fun τ => R.shade s ψ (τ / K) (E ⊔ A i ⊔ B ⊔ C) ⊔ v.floor (τ * (ψ.area / w ^ 2)) (B ⊔ C))
    (fun _ _ l => sup_le_sup (cells.monotone_shade k.all.1 (div_le_div_of_nonneg_right l (zero_le_one.trans one))) (mono l))
    (fun _ => Class.sup _ (cells.field_shade k.all.1 _) (R.le (R.const_floor h.right.1 _))) ((cU.union cU').union (cV.union cV'))
    fun _ => Class.sup _ (cells.on_shade k.all.1 k.all.2.1 _) (On.inr (v.on_floor h.right.2.1 _))
  refine ⟨D, hD, fun φ m => ?_⟩
  obtain ⟨has, dB, dC, keeps⟩ := pads φ m
  obtain ⟨core, wide⟩ := wide φ m
  replace keeps := keeps (num i)
  rw [Equiv.symm_apply_apply] at keeps
  rw [id, Scaling.area_app, mul_pow, mul_div_mul_left _ _ (pow_pos (R.scaling φ).scale_pos 2).ne'] at core
  have wt := cells.weight_mul e y (Class.top _) (hA i).1 oY oE (Class.top _) (oA i)
  rw [inf_top_eq] at wt
  replace iso := ((iso φ m).mono le_rfl wide).sup (R.field_le (R.act.mem φ (hA i).1))
    (On.indep_compl ((R.act φ).on y oY) ((R.act φ).on (hA i).1 (oA i))) (On.indep_compl ((R.act φ).on e oE) ((R.act φ).on (hA i).1 (oA i)))
  rw [← act_sup _ φ e (hA i).1] at iso
  have r := core k y (On.inr oY) (by rw [wt, excess_top_sup_of_compl oE (oA i), ← mul_assoc]; exact mul_le_mul_of_nonneg_right holds (exc_nonneg ..))
    ((R.act φ).mono (hA i).1 k.mem.1 le_sup_right) iso (has.mono l₀) dB
    (dC.mono (mul_le_mul_of_nonneg_right (le_min l₀ l₁) (nonneg_of_mul_nonneg_right dC.nonneg pδ))) δ ⟨pδ.le, le_min l₀ l₂⟩ keeps fun Y o => val φ Y (On.inl o)
  rw [← sup_assoc, ← sup_assoc, sup_comm (A i)]
  exact ⟨fun o => r.near (On.inl o), r.large, fun c o => r.tight c (On.mono o (Set.compl_subset_compl.2 fun _ h => .inr (.inr h)))⟩

end SteinbergRankThree.FreeModuleBetweenJets
