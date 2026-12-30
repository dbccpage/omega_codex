import Gln.Reciprocity.FontaineMazur.Cover.Product.DivisionCofactor
import Gln.Reciprocity.FontaineMazur.Cover.Product.DiagonalExistence
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {a c : ℝ → ℝ} {L D : Pt K → ℝ}

open Product

namespace IsWeakCurve

variable (hS : IsWeakCurve V d S) (hS' : IsWeakCurve V d' S') (X : Scales ℕ) [X.IsFar] [law.Along X]
  (t : Tensor E E' T)
include hS hS'

theorem eventually_of_diagonals {p : (Pt K → ℝ) → Prop} (h : ∀ᶠ m in X.diagonals d S d' S' t, p m.1) :
    ∀ᶠ Δ in thin K, p Δ := by
  obtain ⟨ε, pos, h⟩ := Scales.exists_of_eventually_diagonals h
  filter_upwards [h, hS.eventually_exists_isDiagonal hS' X t pos] with Δ h ⟨U, hU⟩ using h U hU

theorem eventually_exists_product_of (hc : Weil.IsNullDivisor c) (lt : d' + Weil.deg c < d) (hL : IsDivisor L)
    (below : L ≤ base c) {R : E'.Sub} {s : ℝ} (slopes : ∀ a, Weil.IsNullDivisor a → Weil.deg a = d' →
      SlopesGE Sub.deg ⊥ (t.left (S (base a + L)) ⊓ t.right R) (-(Weil.wt a + s))) (le : Weil.wt c ≤ s) (pos : 0 < ε) :
    ∀ᶠ Δ in thin K, ∃ (Z : E'.Sub) (N : T.Sub), val Z = deg Δ / d' ∧ Z.DegGE (-(ε * val Z)) ∧ N ≤ t.right Z ∧
      SlopesGE Sub.deg ⊥ N (-s - ε) ∧ relVal (t.left (S (base c)) ⊓ t.right Z) N ≤ ε * val Z ∧
      (∃ Y, X.HasLattice V d S t c (N ⊔ t.left (S (base c))) Y (ε * val Z)) ∧
      ∀ D, IsDivisor D → L + D ≤ base c → |d * relVal N (t.left (S (L + D))) -
        lengthMod (X.farDepth V D) (X.old R) (X.farSections S' Δ)| ≤ ε * val Z := by
  have := hS.isSpace
  have := hS'.isSpace
  have := t.isNeutral
  have d0 := hS.pos
  have s0 := (Weil.wt_nonneg hc.nonneg).trans le
  obtain ⟨θ, θ0, hθ, θε⟩ := exists_mul_le (4 * d) pos (half_pos pos)
  obtain ⟨η, η0, hη, ηθ⟩ := exists_mul_le (2 + (θ + s)) (mul_pos θ0 θ0) θ0
  obtain ⟨b, null, one, low⟩ := exists_low hS'.pos η0
  have hb := isDivisor_of_null null
  have hc₀ := isDivisor_of_null hc
  obtain ⟨hc', lt'⟩ := room hb one hS'.pos hc₀ lt
  have ha := null.smul hS'.pos.le
  specialize slopes _ ha (by simp [one])
  refine hS.eventually_of_diagonals hS' X t ?_
  filter_upwards [eventually_isDiagonal hS'.pos η0, hS.diagonal_relVal hS' X t hc' lt' η0,
    hS.diagonal_hasLattice hS' X t hc' lt' θ0, hS.diagonal_inf_cofactor hS' X t hb one η0,
    hS.diagonal_dist_cofactor hS' X t hb one hc₀ lt η0, (eventually_val_cofactor hS' hb one).diagonals,
    (eventually_degGE_cofactor hS' null one).diagonals] with ⟨Δ, U⟩ ⟨ζ0, _, _, hU⟩ rel lattice inf near hval hZ
  dsimp only at *
  rw [low] at hZ
  rw [← Weil.wt_smul] at low
  rw [low] at slopes
  generalize cofactor d' S' b Δ = Z at *
  generalize deg Δ / d' = ζ at *
  generalize d' • b = a at *
  have ha₀ : IsDivisor (base a : Pt K → ℝ) := (isDivisor_of_null ha).base
  have up : ∀ {D : Pt K → ℝ}, D ≤ base c → base a + D ≤ base (a + c) := add_le_add (le_refl (base a))
  have rest : ∀ {D}, IsDivisor D → D ≤ base c → t.left (S (base (a + c))) ⊔ U ≤ t.left (S (base a + D)) ⊔ U :=
    fun hD le => sup_le_sup_right (t.left_mono (hS.anti (ha₀.add hD) hc'.base (up le))) _
  obtain ⟨N, hN⟩ : ∃ N, N = t.left (S (base a + L)) ⊓ t.right R ⊔ (t.left (S (base (a + c))) ⊔ U) := ⟨_, rfl⟩
  have ge : t.left (S (base (a + c))) ⊔ U ≤ N := hN ▸ le_sup_right
  have inside : relVal N (t.right Z ⊔ U) ≤ η * ζ :=
    (relVal_mono (hN.trans_le (sup_le (le_sup_of_le_left inf_le_left) (rest hL below)))
      (sup_le_sup_right inf_le_right _)).trans (relVal_le_of_dist (near L hL below)).2
  have least : SlopesGE Sub.deg U N (-(η + s)) := by
    have h := t.slopesGE_left (hS.slopesGE_null (ha.add hc))
    rw [BotHomClass.map_bot, Weil.wt_add ha.regular hc.regular] at h
    rw [hN, ← sup_assoc]
    exact (slopes.sup (h.mono (by linarith))).sup_of_le hU.finDeg bot_le
  obtain ⟨A, hA, slopesA, close⟩ := exists_slopesGE_inf (R := t.right Z)
    ⟨t.finDeg_right hZ.finDeg, by rw [t.deg_right hZ.finDeg, hS.dim_eq, one_mul]; exact hZ.le⟩ hU least
    (by positivity) inside θ
  replace close : dist A (N ⊓ t.right Z) ≤ θ * ζ := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_right ηθ ζ0.le, mul_le_mul_of_nonneg_right hη (mul_pos η0 ζ0).le]) θ0
  have e₁ := mul_le_mul_of_nonneg_right hη ζ0.le
  have e₂ := mul_le_mul_of_nonneg_right hθ ζ0.le
  have e₃ := mul_le_mul_of_nonneg_right θε ζ0.le
  have e₄ := mul_pos pos ζ0
  refine ⟨Z, A, hval, ?_⟩
  rw [hval]
  refine ⟨hZ.mono (by linarith), hA.trans inf_le_right, slopesA.mono (by linarith), ?_, ?_, fun D hD leD => ?_⟩
  · have h := relVal_triangle (t.left (S (base c)) ⊓ t.right Z) (N ⊓ t.right Z) A
    rw [relVal_inf_eq_of_le inf_le_right] at h
    linarith [(relVal_le_of_dist close).2,
      (relVal_mono le_sup_left ge).trans (relVal_le_of_dist (near _ hc₀.base le_rfl)).1]
  · have jets : HasJets V d S (a + c) := ⟨hS, hc'.nonneg, hc'.integrable, lt'⟩
    have h := (((jets.hasDefect_product X t (ha₀.add hL) (up below) R).hasLattice.sup lattice).inf
      (jets.hasDefect_condition X t hc'.base le_rfl Z).hasLattice).restrict
      ⟨hS, hc.nonneg, hc.integrable, by linarith [hS'.pos]⟩ (le_add_of_nonneg_left ha.nonneg)
    refine ⟨_, (h.of_dist _).mono ?_⟩
    rw [sup_assoc (_ ⊓ t.right R), sup_left_idem, ← hN, sup_comm _ (t.right Z),
      ← inf_sup_assoc_of_le _ (le_sup_left.trans ge), sup_assoc,
      sup_of_le_right (t.left_mono (hS.anti hc₀.base hc'.base (base_mono (le_add_of_nonneg_left ha.nonneg))))]
    have := dist_sup_sup_le_add (N ⊓ t.right Z) A (t.left (S (base c))) (t.left (S (base c)))
    rw [dist_self, add_zero, dist_comm _ A] at this
    linarith [mul_le_mul_of_nonneg_left (this.trans close) d0.le]
  · specialize rel R _ D (ha₀.add hL) hD
    rw [add_assoc, ← relVal_sup_eq_of_le (rest (hL.add hD) leD), ← hN, abs_le] at rel
    obtain ⟨r₁, r₂⟩ := rel (up leD)
    obtain ⟨n₁, n₂⟩ := relVal_le_of_dist (near _ (hL.add hD) leD)
    rw [← relVal_inf_eq_of_le (hA.trans inf_le_right)]
    have h₁ := relVal_inf_le_sup (inf_le_right : t.left (S (L + D)) ⊓ t.right Z ≤ _) N U
    generalize t.left (S (L + D)) ⊓ t.right Z = B at *
    generalize t.left (S (base a + (L + D))) ⊔ U = B' at *
    generalize lengthMod (X.farDepth V D) (X.old R) (X.farSections S' Δ) = len at *
    have key : |relVal A B - len / d| ≤ 4 * θ * ζ := by
      rw [abs_le]
      constructor
      · linarith [relVal_sup_le_inf least.le (t.right Z) B, relVal_triangle N (B ⊔ U) B',
          relVal_triangle (N ⊓ t.right Z) A B, (relVal_le_of_dist close).2]
      · linarith [relVal_triangle N B' (B ⊔ U), relVal_mono hA (le_refl B), mul_pos θ0 ζ0]
    rw [sub_div' d0.ne', abs_div, abs_of_pos d0, div_le_iff₀ d0, mul_comm _ d] at key
    linarith

theorem eventually_exists_product (hc : Weil.IsNullDivisor c) (lt : d' + Weil.deg c < d) {R : E'.Sub} {s : ℝ}
    (slopes : SlopesGE Sub.deg ⊥ R (-s)) (le : Weil.wt c ≤ s) (pos : 0 < ε) :
    ∀ᶠ Δ in thin K, ∃ (Z : E'.Sub) (N : T.Sub), val Z = deg Δ / d' ∧ Z.DegGE (-(ε * val Z)) ∧ N ≤ t.right Z ∧
      SlopesGE Sub.deg ⊥ N (-s - ε) ∧ relVal (t.left (S (base c)) ⊓ t.right Z) N ≤ ε * val Z ∧
      (∃ Y, X.HasLattice V d S t c (N ⊔ t.left (S (base c))) Y (ε * val Z)) ∧
      ∀ D, IsDivisor D → D ≤ base c →
        |d * relVal N (t.left (S D)) - lengthMod (X.farDepth V D) (X.old R) (X.farSections S' Δ)| ≤ ε * val Z := by
  simpa only [zero_add] using hS.eventually_exists_product_of hS' X t hc lt .zero (base_nonneg hc.nonneg) (R := R)
    (fun a ha _ => by simpa only [add_zero, neg_add] using t.slopesGE_bot (hS.slopesGE_null ha) slopes) le pos

end IsWeakCurve

end FontaineMazurTheory.Cover
