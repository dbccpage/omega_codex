import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.MovingFiltrations
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Rank

open Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {K : Type} [Group K] [SheetGroup K] {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {E W T : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

section Lattice
variable {L : Type*} [Lattice L] [ValuedLattice L] (a b c : L)

private theorem rel_inf_le : relVal a (b ⊓ c) ≤ relVal a b + relVal a c := by
  have h := val_sup_add_val_inf (a ⊓ b) (a ⊓ c)
  rw [← inf_inf_distrib_left] at h
  simp only [relVal]
  linarith [val_mono (sup_le inf_le_left inf_le_left : a ⊓ b ⊔ a ⊓ c ≤ a)]

private theorem rel_sup_eq : relVal (a ⊔ c) (b ⊔ c) = relVal a (b ⊔ c) := by
  simp only [relVal_eq_val_sup_sub, ← sup_sup_distrib_right, ← sup_assoc a b c]

private theorem rel_sup_le : relVal (a ⊔ c) (b ⊔ c) ≤ relVal a b := (rel_sup_eq ..).trans_le (relVal_mono le_rfl le_sup_left)

end Lattice

section OneGround
variable (t : Tensor E W T) {δ η : Λ} {u : T.Sub} {a b ρ : ℝ}

theorem exists_least_lattice (hδ : 0 < δ) (u : T.Sub) {α : Type*} (l : Filter α) (Z : α → E.Sub) :
    ∃ M : W.Red hδ, ∀ B : W.Red hδ, M ≤ B ↔ ∀ ε > 0, ∀ᶠ i in l,
      relVal (u.red δ) ((t.left (Z i)).red δ ⊔ t.lat E.o B.lat) ≤ ε * relVal ⊤ (Z i) := by
  have pos := size_pos hδ
  let m (i) (B : W.Red hδ) := relVal (u.red δ) ((t.left (Z i)).red δ ⊔ t.lat E.o B.lat)
  have eq (i B) : m i B = size δ * relVal (T.reduce hδ u) (T.reduce hδ (t.left (Z i)) ⊔ t.redRight hδ B) := by
    rw [← Bundle.Red.relVal_lat, Bundle.Red.lat_sup]; rfl
  have lip (i B B') : m i B ≤ m i B' + size δ * relVal B' B * relVal ⊤ (Z i) := by
    have h1 := t.relVal_reduce_inf_redRight hδ B' B (le_top (a := Z i))
    have h2 := relVal_triangle (T.reduce hδ u) (t.redRight hδ B' ⊔ T.reduce hδ (t.left (Z i)))
      (t.redRight hδ B ⊔ T.reduce hδ (t.left (Z i)))
    rw [TopHomClass.map_top t.left, Bundle.reduce_top, top_inf_eq, ← relVal_of_ge le_top] at h1
    rw [rel_sup_eq, sup_comm (t.redRight hδ B), sup_comm (t.redRight hδ B'), h1] at h2
    rw [eq, eq]
    linear_combination size δ * h2
  let s : Set (W.Red hδ) := {B | ∀ ε > 0, ∀ᶠ i in l, m i B ≤ ε * relVal ⊤ (Z i)}
  have mem : ⨅ B : s, B.1 ∈ s := by
    refine InfClosed.iInf_mem_of_isClosed (fun B hB B' hB' ε hε => ?_) (isClosed_of_closure_subset fun B hB ε hε => ?_)
      (fun ε hε => .of_forall fun i => ?_) fun B => B.2
    · filter_upwards [hB _ (half_pos hε), hB' _ (half_pos hε)] with i h1 h2
      rw [eq] at h1 h2 ⊢
      rw [InfHomClass.map_inf (t.redRight hδ), (t.distributes_reduce hδ B B' (Z i)).sup_inf]
      exact (mul_le_mul_of_nonneg_left (rel_inf_le ..) pos.le).trans (by linarith)
    · obtain ⟨B', hB', near⟩ := Metric.mem_closure_iff.1 hB (ε / 2 / size δ) (by positivity)
      rw [dist_eq_relVal_add_relVal] at near
      have := (le_div_iff₀' pos).1 ((le_add_of_nonneg_left (relVal_nonneg B B')).trans near.le)
      filter_upwards [hB' _ (half_pos hε)] with i h1
      linarith [lip i B B', mul_le_mul_of_nonneg_right this (relVal_nonneg ⊤ (Z i))]
    · rw [eq, TopHomClass.map_top (t.redRight hδ), sup_top_eq, relVal_eq_zero_iff.2 le_top, mul_zero]
      exact mul_nonneg hε.le (relVal_nonneg ..)
  refine ⟨⨅ B : s, B.1, fun B => ⟨fun le ε hε => (mem ε hε).mono fun i hi => (lip i B (⨅ B : s, B.1)).trans ?_,
    fun h => iInf_le (fun B : s => B.1) ⟨B, h⟩⟩⟩
  rwa [relVal_eq_zero_iff.2 le, mul_zero, zero_mul, add_zero]

theorem relVal_red_le_lengthMod (deep : η ≤ δ) {A : T.Sub} {Y : W.Sub} (le : u.red η ≤ A.red η ⊔ (t.right Y).red η) (Z : T.Sub) :
    relVal (u.red δ) (Z.red δ ⊔ t.lat E.o (Y.red η)) ≤ lengthMod η A Z := by
  rw [← show (t.right Y).red η = t.lat E.o (Y.red η) by simpa [Bundle.Sub.red] using t.cut_right Y E.o W.o (-η +ᵥ W.o)]
  refine (relVal_mono ((u.red_anti deep).trans le) (sup_le ?_ le_sup_right)).trans (rel_sup_le _ (Z.red η) _)
  rw [← Z.red_sup_vadd deep]
  exact sup_le_sup_left (Bundle.Sub.le_red ..) _

theorem mul_relVal_le_of_slopes [T.IsNeutral] {B : T.Sub} (hδ : 0 < δ) (M : T.Red hδ) (hu : u.DegGE 0)
    (slopes : SlopesLE M.lat.deg B ⊤ a) : -a * relVal u B ≤ relVal (u.red δ) (B.red δ ⊔ M.lat) := by
  have h1 := slopes.bound (hu.finDeg.sup slopes.finDeg_left) le_sup_right le_top
  have h2 := liouville hu.finDeg slopes.finDeg_left hδ.le
  have h3 := relVal_triangle ((u ⊔ B).red δ) (u.red δ ⊔ B.red δ) M.lat
  have h4 := B.relVal_red_lat M.ge M.le
  rw [relVal_red_sup hδ.le, Bundle.Sub.relVal_red_lat M.ge M.le] at h3
  simp only [relVal_eq_val_sup_sub, sup_assoc, Bundle.Lat.deg] at h1 h3 h4 ⊢
  linarith [hu.le, Bundle.IsNeutral.deg_nonpos (hu.finDeg.inf slopes.finDeg_left)]

theorem mul_relVal_le_of_fibre [T.IsNeutral] (one : W.dim = 1) (hδ : 0 < δ) (M : W.Red hδ) (hu : u.DegGE 0) {Y : E.Sub}
    {H : W.Sub} (hY : SlopesLE Bundle.Sub.deg Y ⊤ a) (hH : SlopesLE M.lat.deg H ⊤ b) (hρ : 0 ≤ ρ) (le : ρ ≤ -(a + b)) (Z : E.Sub) :
    ρ * relVal u (t.left Z ⊔ t.right H) ≤
      relVal (u.red δ) ((t.left Z).red δ ⊔ t.lat E.o M.lat) + (ρ + size δ) * dist Y Z := by
  have pos := size_pos hδ
  rw [← show E.o.deg = Bundle.Sub.deg from funext fun S => by simp [Bundle.Lat.deg, Bundle.Lat.vol]] at hY
  have slopes := t.lat_slopesLE hY hH
  simp only [TopHomClass.map_top, inf_top_eq, top_inf_eq] at slopes
  have h1 := (mul_le_mul_of_nonneg_right le (relVal_nonneg ..)).trans (mul_relVal_le_of_slopes hδ (t.redRight hδ M) hu slopes)
  have h2 := relVal_triangle (u.red δ) ((t.left Z).red δ ⊔ t.lat E.o M.lat) ((t.left Y ⊔ t.right H).red δ ⊔ t.lat E.o M.lat)
  have h3 := (rel_sup_le _ _ (t.lat E.o M.lat)).trans (lengthMod_le hδ.le (t.left Z) (t.left Y ⊔ t.right H))
  have h4 := (relVal_mono (le_refl (t.left Z)) (le_sup_left (a := t.left Y) (b := t.right H))).trans (relVal_le_dist_sub ..)
  have h5 := relVal_triangle u (t.left Y ⊔ t.right H) (t.left Z ⊔ t.right H)
  have h6 := (rel_sup_le (t.left Y) (t.left Z) (t.right H)).trans (relVal_le_dist_sub ..)
  rw [dist_comm] at h4
  rw [t.dist_left, one, mul_one] at h4 h6
  rw [Tensor.lat_redRight] at h1
  linear_combination h1 + h2 + h3 + size δ * h4 + ρ * (h5 + h6)

theorem vadd_o_le (le : η ≤ δ) : η +ᵥ W.o ≤ δ +ᵥ W.o := inf_eq_left.1 (by rw [← Bundle.Lat.inf_vadd, inf_eq_left.2 le])

end OneGround

theorem farRank_nonpos (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] [law.Along X] (t : Tensor E W T) [IsSpace W] {U : T.Sub}
    {δ : X.farDepths Λ} (hδ : 0 < δ) (M : (X.farBundle W).Red hδ)
    (least : ∀ B : (X.farBundle W).Red hδ, (∀ D Y, IsDivisor D → X.farDepth V D ≤ δ → U ≤ t.left (S D) ⊔ t.right Y →
      B.lat ≤ (X.old Y).red (X.farDepth V D)) → B.lat ≤ M.lat)
    {H : (X.farBundle W).Sub} {c : ℝ} (lt : d < c) (slopes : SlopesLE M.lat.deg H ⊤ (-c)) : X.farRank d S t U H ≤ 0 := by
  have one : (X.farBundle W).dim = 1 := IsSpace.dim_eq
  have unit : ∀ᶠ ψ in thin K, relVal ⊤ (X.farSections S ψ) = deg ψ / d :=
    (h.eventually_val_farSections X).mono fun ψ e => by simp [relVal, e, h.dim_eq]
  obtain ⟨B, hB⟩ := exists_least_lattice (X.farTensor t) hδ (X.old U) (thin K) (X.farSections S)
  have lands := (hB M).1 <| Bundle.Red.le_def.2 <| least B fun D Y hD deep le => by
    have nonneg := X.farDepth_nonneg V hD
    refine Bundle.Red.le_def.1 ((hB ⟨(X.old Y).red (X.farDepth V D), (vadd_o_le (neg_le_neg deep)).trans (Bundle.Sub.le_red ..),
      Bundle.Sub.red_le_o nonneg _⟩).2 fun ε pos => ?_)
    filter_upwards [unit, h.eventually_lengthMod_le X hD pos] with ψ e small
    refine (relVal_red_le_lengthMod (A := X.old (t.left (S D))) _ deep ?_ _).trans ?_
    · rw [← X.farSubspace_right, ← Scales.BundleLimit.red_eq_red_const_sup _ _ _ nonneg, ← SupHomClass.map_sup]
      exact Bundle.Sub.red_mono (OrderHomClass.mono X.old le) _
    · rw [e, X.farSubspace_left]
      simpa only [Tensor.lengthMod_left, one, mul_one, one_mul] using small
  refine (h.farRank_le_iff t).2 fun ε pos => ?_
  have hρ : 0 < (c - d) / 2 := by linarith
  have := size_pos hδ
  obtain ⟨e, he, e1, e2⟩ : ∃ e > 0, e ≤ (c - d) / 2 ∧ e * (1 + ((c - d) / 2 + size δ)) ≤ (c - d) / 2 * ε :=
    ⟨min ((c - d) / 2) ((c - d) / 2 * ε / (1 + ((c - d) / 2 + size δ))), by positivity, min_le_left ..,
      (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  filter_upwards [unit, lands e he, h.eventually_exists_isFibre X he] with ψ eq lands ⟨Y, hY⟩
  have key := mul_relVal_le_of_fibre (X.farTensor t) one hδ M ((X.farLimit T).degGE_zero_copy U) hY.slopesLE slopes hρ.le (by linarith)
    (X.farSections S ψ)
  rw [eq] at lands
  refine le_of_mul_le_mul_left (key.trans ?_) hρ
  linarith [mul_le_mul_of_nonneg_right e2 ((relVal_nonneg ..).trans_eq eq),
    mul_le_mul_of_nonneg_left hY.dist_le (add_pos hρ this).le]

end FontaineMazurTheory.Transfer
