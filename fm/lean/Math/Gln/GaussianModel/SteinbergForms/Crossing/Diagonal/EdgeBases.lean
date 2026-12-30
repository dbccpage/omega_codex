import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EdgeRows

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling ValuedField
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge)
open Sections (Mapping)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U U₁ U' T T' : Set Site} {J : Type} [Fintype J]
  {H H' D D' Δ Δ' F : Filling.Divisor n} {η ζ ε δ t s σ κ β : ℝ} {k : ℕ} {N : Deg} {g : G}
set_option linter.unusedSectionVars false

variable (n) in
theorem eventually_volume (B : Fin 2 → ℝ) (p : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ D D' : Filling.Divisor n, deg D ∈ Set.Icc 0 B → (∀ k, deg D' k ≤ deg D k + δ) → volume D' ≤ volume D + ε := by
  let v (w : Fin 2 → ℝ) := (∏ k, max (w k) 0) ^ (n - 1)
  filter_upwards [(isCompact_Icc (a := 0) (b := B)).eventually_forall_of_forall_eventually (x₀ := 0) (P := fun δ w => v (w · + δ) < v w + ε) fun w _ =>
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)] with δ h D D' m l
  exact (Divisor.volume_le (E := std n (deg D · + δ)) (by simpa)).trans ((h _ m).le.trans_eq' (by rw [Divisor.volume, Divisor.deg_std]))

theorem deg_spot (p i) : deg (spot D Δ k p) i = deg D i + k * p.1 i - p.2 * deg Δ i := by simp [spot, hodge]

namespace Turns
variable {Z u} {turn : Turns μ Z g u}

theorem div_nonneg (turn : Turns μ Z g u) (p : 0 ≤ Δ) : 0 ≤ turn.div Δ := Finsupp.mapDomain_nonneg p

abbrev Row.mono {ξ} (ρ : turn.Row J U ξ Δ F η ζ) (l : U' ⊆ U) : turn.Row J U' ξ Δ F η ζ := { ρ with mem j i := ⟨(ρ.mem j i).1, Off.mono (ρ.mem j i).2 l⟩ }

theorem exists_rows {ι : Type} [Countable ι] {ξ : ι → Deg} (h : ∀ i, Nonempty (turn.Row J U (ξ i) Δ F η ζ)) :
    ∃ T : Set Site, T.Countable ∧ Disjoint U T ∧ Nonempty (∀ i, turn.Row J Tᶜ (ξ i) Δ F η ζ) :=
  let ⟨T, c, o⟩ := Y.exists_sites fun p : ι × J × Fin 5 => ((h p.1).some.mem p.2.1 p.2.2).1
  ⟨T \ U, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, ⟨fun i => { (h i).some with mem j l := ⟨((h i).some.mem j l).1, 
    fun y => On.compl (On.inter (o (i, j, l) y) (((h i).some.mem j l).2 y)) disjoint_compl_left⟩ }⟩⟩

end Turns

namespace End
variable {E : End Y H} {E' : End Y H'}

abbrev Base.scaledWing {P C m Z} (h : E.Base P U D Δ k N C m Z t s) (eq : rk m * E.unit = κ) (l : U ⊆ U₁ ∧ U₁ ⊆ U') (p : 0 < σ) : P.LeftSideLatticeData (4 * t, κ * (4 * t)) (σ, κ * s) N :=
  { h.endLatticeData l p with start := eq ▸ (h.endLatticeData l p).start, full c := eq ▸ (h.endLatticeData l p).full c, free c := eq ▸ (h.endLatticeData l p).free c, count a b := eq ▸ (h.endLatticeData l p).count a b }

variable (E E') in
abbrev room : Set Site := E.home ∪ E.spare ∪ (E'.home ∪ E'.spare)

theorem sites_le (E : End Y H) : E.sites ⊆ E.home ∪ E.spare := Set.union_subset_union_left _ E.auxiliary_le

theorem mem_of {a} (m : a ∈ Y.ringOff Tᶜ) (d : Disjoint U T) : a ∈ Y.ringOff U := ⟨m.1, Off.mono m.2 d.subset_compl_right⟩

namespace Faces
variable (h : E.Faces E')
include h

theorem commute (d : Disjoint (E.room E') T) (d' : Disjoint (E.room E') T') (apart : Disjoint T T') :
    ∀ u ∈ E.op '' Y.ringOff Tᶜ ∪ E'.op '' Y.ringOff Tᶜ, ∀ v ∈ E.op '' Y.ringOff T'ᶜ ∪ E'.op '' Y.ringOff T'ᶜ, Commute u v := by
  have same {H} {A : End Y H} {a b} (l : A.home ∪ A.spare ⊆ E.room E') (p : a ∈ Y.ringOff Tᶜ) (q : b ∈ Y.ringOff T'ᶜ) : Commute (A.op a) (A.op b) := by
    have x := mem_of p (d.mono_left l); have y := mem_of q (d'.mono_left l)
    rw [Commute, SemiconjBy, ← op_mul x y, ← op_mul y x]; exact congrArg _ (Off.commute p.2 (mem_of q apart).2)
  have other {T T' a b} (d : Disjoint (E.room E') T) (d' : Disjoint (E.room E') T') (apart : Disjoint T T') (p : a ∈ Y.ringOff Tᶜ) (q : b ∈ Y.ringOff T'ᶜ) : Commute (E.op a) (E'.op b) :=
    SteinbergRankThree.commute_of_indep (On.indep (on_op (mem_of p (d.mono_left le_sup_left)) p.2) (on_op (mem_of q (d'.mono_left le_sup_right)) q.2) (by
      rw [compl_compl, compl_compl]
      exact ((h.2.mono le_sup_left le_sup_left).union_right (d'.mono_left fun _ m => .inl (.inl (E.auxiliary_le m)))).union_left
        ((d.mono_left fun _ m => .inr (.inl (E'.auxiliary_le m))).symm.union_right apart)))
  rintro _ (⟨a, p, rfl⟩ | ⟨a, p, rfl⟩) _ (⟨b, q, rfl⟩ | ⟨b, q, rfl⟩)
  exacts [same le_sup_left p q, other d d' apart p q, (other d' d apart.symm q p).symm, same le_sup_right p q]

set_option maxHeartbeats 800000 in
theorem thin_bases (all : μ.V.frames ⊆ μ.var.frames) (count : T.Countable) (off : Disjoint (E.room E') T) (pos : 0 < t) (small : t ≤ β) (δ : 0 ≤ Δ) (δ' : 0 ≤ Δ') (amp : D.Ample) (amp' : D'.Ample)
    (flat : Y.gauss.height D = 0 ∧ Y.gauss.height Δ = 0) (flat' : Y.gauss.height D' = 0 ∧ Y.gauss.height Δ' = 0)
    (thick : deg (D + hodge n (k • (N + (N + N + (1 + 1))))) ≤ deg H) (thick' : deg (D' + hodge n (k • (N + (N + N + (1 + 1))))) ≤ deg H')
    {v} (cuts : Thick μ D H v) (broad : ∀ a, μ.framed.width (deg D') a ∈ Set.Icc 1 v)
    (vol : ∀ c ≤ N + N + N, volume (D + D' + hodge n (k • c)) ≤ volume (hodge n (k • c)) + β) (g) : ∀ᶠ α in G.thin,
    letI P := E.board μ E' (spot D Δ k) (spot D' Δ' k) α g; letI κ := E'.mass μ α * E.unit; ∃ C m Z C' m' Z', rk m * E.unit = κ ∧ rk m' * E'.unit = κ ∧
    (∀ s ≥ 8 * β, E.Base P (T ∪ E.sites)ᶜ D Δ k N C m Z t s) ∧
    ((∀ c ≤ N + N, κ * (volume (spot D Δ k (c, 0)) - 10 * β) ≤ exc (P.w 0 (c, 0)) (P.z 0 (c, 0))) → E'.Base P.swap (T ∪ E'.sites)ᶜ D' Δ' k N C' m' Z' t (48 * β)) := by
  rw [← spot_zero (Δ := Δ)] at thick; rw [← spot_zero (Δ := Δ')] at thick'
  have ample {D Δ : Filling.Divisor n} (h : D.Ample) (a) : (spot D Δ k (a, 0)).Ample := fun i => by have := h i; simp only [deg_spot, Nat.cast_zero, zero_mul, sub_zero]; positivity
  have le {a} (l : a ≤ N + N) := (Divisor.deg_le (spot_le δ (le_add_left (le_add_right l)) 0)).trans thick
  have le' {a} (l : a ≤ N + N) := (Divisor.deg_le (spot_le δ' (le_add_left (le_add_right l)) 0)).trans thick'
  choose R frame using fun a : Set.Iic (N + N) => E.exists_frame μ.framed (ample amp a) (le a.2)
  obtain ⟨R', frame'⟩ := E'.exists_frame μ.framed (ample amp' 0) (le' zero_le)
  let o : Set.Iic (N + N) := ⟨0, Set.mem_Iic.2 zero_le⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b : Set.Iic (N + N) => h.thin_count all (frame a) (ample amp _) (ample amp' b) (le a.2) (le' b.2) pos g,
    (Minors.Modules.tendsto_conj g⁻¹).eventually (μ.framed.thin_fits (ample (Δ := Δ') amp' 0)), Cell.tendsto_star_thin.eventually (μ.framed.thin_fits (ample (Δ := Δ) amp 0)),
    Cell.thin_ne_zero, h.thin_count all (frame o) (ample amp _) (ample amp' 0) (le o.2) (le' zero_le) (half_pos pos) g] with α ranks f' f zero start
  have κ₀ : 0 < E'.mass μ α * E.unit := mul_pos (mul_pos E'.rk_Q_pos (mul_pos μ.framed.degree_pos (Cell.area_pos.2 zero))) E.unit_pos
  have alg : Cover.Algebraic Y μ.φ.pt ((R o).translate g) := fun _ => (frame o).algebraic _; have alg' : Cover.Algebraic Y μ.φ.pt (R'.translate g⁻¹) := fun _ => frame'.algebraic _
  have d := (off.mono_left (le_sup_of_le_right E'.sites_le)).symm.union_left h.2; have d' := (off.mono_left (le_sup_of_le_left E.sites_le)).symm.union_left h.2.symm
  obtain ⟨m, below, on, rank, basis⟩ := E.exists_basis alg' ((frame'.fits f').translate _) (count.union E.countable_sites) le_sup_right (d.mono_right frame'.sites.le) (lt_min pos (mul_pos κ₀ pos))
  obtain ⟨m', below', on', rank', basis'⟩ := E'.exists_basis alg (((frame o).fits f).translate _) (count.union E'.countable_sites) le_sup_right (d'.mono_right (frame o).sites.le)
    (lt_min pos (mul_pos κ₀ pos))
  have eq : rk m * E.unit = E'.mass μ α * E.unit := by rw [rank, mass]; simp only [Frame.translate_unit, frame'.unit, Cell.area_about, Cell.area_translate]; ring
  have eq' : rk m' * E'.unit = E'.mass μ α * E.unit := by rw [rank', mass]; simp only [Frame.translate_unit, (frame o).unit, Cell.area_star, unit]; ring
  have upper {a b} (p : a ≤ N + N) (q : b ≤ N + N) (l : a + b ≤ N + N + N) := (ranks ⟨a, p⟩ ⟨b, q⟩).1.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((vol _ l).trans_eq' (congrArg _ (by simp only [spot_zero, smul_add, Divisor.hodge_plus]; abel))) small) κ₀.le)
  have more {D Δ : Filling.Divisor n} (h : D.Ample) (a) := mul_le_mul_of_nonneg_left
    (Divisor.volume_le (D := hodge n (k • a)) (E := spot D Δ k (a, 0)) (by simpa using h.nonneg)) κ₀.le
  have β₀ := mul_pos κ₀ (pos.trans_le small)
  refine ⟨R'.space, m, E.val μ.φ.pt (R'.translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹), (R o).space, m', E'.val μ.φ.pt ((R o).translate g) α.star, eq, eq', fun s big => ?_, fun lower => ?_⟩
  · have null (D) : exc (E.R D ⊓ E'.R (spot D' Δ' k 0) ⊓ E'.fib μ (spot D' Δ' k 0) α g) (E.val μ.φ.pt (R'.translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹)) = 0 :=
      excess_eq_zero₂.2 (inf_le_right.trans (h.val_eq frame').ge)
    have := mul_le_mul_of_nonneg_left big κ₀.le
    refine ⟨⟨on, disjoint_compl_right.mono_left le_sup_right⟩, ⟨pos, δ⟩, flat, thick, fun _ => congrArg (E.R _ ⊓ ·) frame'.space.symm, below, fun m f _ => h.moves_left m.1 (m.2.mono d.subset_compl_left) f,
      fun m => h.val_eq frame' ▸ h.left_fib μ m.1 (m.2.mono d.subset_compl_left), basis.weaken ⟨inf_le_left, eq ▸ inf_le_right⟩,
      rank ▸ E.excess_val₃ alg' ((frame'.fits f').translate _) (h.2.mono_right frame'.sites.le), (null _).trans_le (eq ▸ (mul_pos κ₀ pos).le),
      fun _ => (null _).trans_le (by rw [eq]; linarith only [this, β₀]), fun {a b} p q => ?_, by linarith only [big, small]⟩
    have x := (le_add_of_nonneg_right (exc_nonneg ..)).trans (upper p (le_add_left q) (add_le_add p q))
    dsimp only at x ⊢; rw [h.null_eq, eq]; linarith only [x, this, more (Δ := Δ) amp (a + b)]
  refine ⟨⟨on', disjoint_compl_right.mono_left le_sup_right⟩, ⟨pos, δ'⟩, flat', thick', fun _ => (inf_comm ..).trans (congrArg _ (frame o).space.symm), below',
    fun m => h.moves_right m.1 (m.2.mono d'.subset_compl_left), fun m => E'.op_val alg (h.2.symm.mono_right (frame o).sites.le) m.1 (m.2.mono ((frame o).sites.le.trans d'.subset_compl_left)),
    basis'.weaken ⟨inf_le_left, eq' ▸ inf_le_right⟩, rank' ▸ E'.excess_val₃ alg (((frame o).fits f).translate _) (h.2.symm.mono_right (frame o).sites.le), ?_, fun {c} l => ?_, fun {a b} p q => ?_,
    by linarith only [pos, small]⟩
  · have x := start.2 cuts (by simp [o]) (by simpa using broad)
    change exc (E.R (spot D Δ k (o.1, 0)) ⊓ E'.R (spot D' Δ' k (0, 0)) ⊓ E'.fib μ (spot D' Δ' k (0, 0)) α g) _ ≤ _
    rw [h.null_eq, eq']; linarith only [x, start.1]
  · have x := upper zero_le l (by simpa using le_add_right l); have y := lower c l
    simp only [h.null_eq, zero_add, Prod.mk_zero_zero] at x y ⊢; rw [eq']; linarith only [x, y, more (Δ := Δ) amp c]
  have x := (le_add_of_nonneg_right (exc_nonneg ..)).trans (upper (le_add_left q) p (add_comm a b ▸ add_le_add p q))
  dsimp only at x ⊢; rw [h.null_eq, eq']; rw [add_comm b] at x; linarith only [x, β₀, more (Δ := Δ') amp' (a + b)]

theorem thin_close (all : μ.V.frames ⊆ μ.var.frames) (pos : 0 < t) {v} (cuts : Thick μ D H v) (δ : 0 ≤ Δ) (δ' : 0 ≤ Δ') (thick : deg D ≤ deg H) (thick' : deg D' ≤ deg H') {i j}
    (amp : (spot D Δ k (0, i)).Ample) (amp' : (spot D' Δ' k (0, j)).Ample) (broad : ∀ a, μ.framed.width (deg (spot D' Δ' k (0, j))) a ∈ Set.Icc 1 v)
    (vol : volume (D + D') ≤ volume (spot D Δ k (0, i) + spot D' Δ' k (0, j)) + t) (g) : ∀ᶠ α in G.thin,
    letI P := E.board μ E' (spot D Δ k) (spot D' Δ' k) α g; letI κ := E'.mass μ α * E.unit
    exc (P.w (0, i) (0, j)) (E.pair μ H α g E' (spot D' Δ' k (0, j))).2 ∈ Set.Icc (κ * (volume (D + D') - 2 * t)) (κ * (volume (D + D') + t)) := by
  have le {D Δ : Filling.Divisor n} (p : 0 ≤ Δ) (i) : spot D Δ k (0, i) ≤ D := by simpa using spot_le p (le_refl 0) i
  obtain ⟨R, frame⟩ := E.exists_frame μ.framed amp ((Divisor.deg_le (le δ i)).trans thick)
  filter_upwards [h.thin_count all frame amp amp' ((Divisor.deg_le (le δ i)).trans thick) ((Divisor.deg_le (le δ' j)).trans thick') pos g] with α ⟨a, b⟩
  have κ₀ : 0 ≤ E'.mass μ α * E.unit := mul_nonneg (mul_nonneg (rk_nonneg _) (mul_nonneg μ.framed.degree_pos.le α.area_nonneg)) E.unit_pos.le
  rw [inf_comm (E.R H), Twigs.excess_inf_eq_of_le₂ (inf_le_of_left_le (E.R_le _)), ← Twigs.excess_inf_eq_of_le₂ inf_le_left, inf_comm (fib ..)]
  exact ⟨(b cuts (le δ i) broad).trans' (mul_le_mul_of_nonneg_left (by linarith) κ₀), ((le_add_of_nonneg_right (exc_nonneg ..)).trans a).trans
    (mul_le_mul_of_nonneg_left (add_le_add (Divisor.volume_le (Divisor.deg_le (add_le_add (le δ i) (le δ' j)))) le_rfl) κ₀)⟩

end Faces
end End
end SteinbergForms.Crossing.Diagonal
