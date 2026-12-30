import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.TubeLimits

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal
open Fibre

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {M : Multiplicity V} {B : Fibre V.const} {H : Type} [Group H] [TopologicalSpace H]
  {ρ : Translations V.const H} {l : Filter B.Rat} {A : F.Sub Unit} {δ δ₀ δ₁ m : ℝ} {U : Set H} {ζ : B.Pt} {C C' : Set (B.Test → ℝ)}

variable (A δ C) in
def Dominant : Prop := ∀ y : B.Rat, ∃ z : B.Pt, z.gap y A ≤ δ ∧ ∃ τ ∈ C, z.type ≤ τ

theorem Multiplicity.Sharp.dominant (sharp : M.Sharp l A δ) (cells : M.HasCells) (t : Tends l A δ C) (c : IsCompact C) (s : C ⊆ .range Pt.type) :
    Dominant A δ C := fun y' => by
  by_contra bad
  obtain ⟨b, u, fb, o, zero, top⟩ := exists_order cells.dense (B.isCompact_types.inter_right (isClosed_le (continuous_apply (A, y'.x A))
    (continuous_const (y := δ)))) Set.inter_subset_left c s (by rintro _ ⟨⟨z, rfl⟩, g⟩ τ m l; exact bad ⟨z, g, τ, m, l⟩)
  obtain ⟨Γ, Δ, m, m', r, a, a', thick, thin, fa, room, vol, sharp⟩ := sharp
  obtain ⟨y, mem, tri⟩ := sharp _ (t _ top)
  obtain ⟨A', f'⟩ := cells.dense.nonempty
  let d (t : ℝ≥0) := a + t • (b + letter A')
  have : Continuous fun t => (d t).cls V ⬝ (d t).cls V := by simp only [d, map_add, map_smul, NNReal.smul_def]; fun_prop
  obtain ⟨t, p, vol⟩ := ((this.tendsto 0).eventually_lt_const (u := r * m' + m) (by simpa [d] using vol)).exists_gt
  have fin : (d t).Finite V := fa.add ((fb.add (.single f' _)).smul t)
  have le : a ≤ d t := le_self_add
  have big : t • (⊤ : ℝ≥0∞) = ⊤ := by simp [ENNReal.smul_def, p.ne']
  have ot : B.Order (d t) (t • ⊤) := (((order_top f').mono le_add_self).smul t).mono le_add_self
  have sum := M.sum_le_of_units fin (r := r + 1) (g := fun i => if i < r then Δ.order (y i) else Γ.order y') (fun i h => ?_)
    ot fun _ _ _ => le_top.trans big.ge
  · rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl r)] at sum
    grw [← Finset.card_nsmul_le_sum _ _ m' fun i m => by rw [ite_eq_left (Finset.mem_range.1 m)]; exact thin.fills _ _ _ fin (thin.le.trans le),
      ← thick.fills _ _ _ fin (thick.le.trans le), M.le_volume fin ot] at sum
    exact vol.not_ge (by simpa using sum)
  by_cases c : i < r
  · obtain ⟨e, o, z, l⟩ := tri i c
    exact ⟨_, _, e, room.trans le, by simpa [c] using thin.valid.isOrder (y i), o, by simpa [c], fun j d => by simpa [d.trans c] using l j d⟩
  · refine ⟨_, _, t • u, (add_comm ..).le, by simpa [c] using (thick.valid.isOrder y').mono thick.le, (o.mono le_self_add).smul t,
      inf_eq_zero_iff.2 fun w n => ?_, fun j d w => ?_⟩
    · simp [zero.self_of_nhdsSet _ ⟨⟨_, rfl⟩, thick.tube y' w (by simpa [c] using n)⟩ w rfl]
    have c : j < r := by omega
    by_cases n : Δ.order (y j) w = 0
    · simp [c, n]
    · simp [mem j c _ w.toPt (thin.tube _ w n) w.centre_le w rfl, big]

theorem Dominant.not_disjoint (d : Dominant A δ C) (c : IsClosed C) (s : C ⊆ .range Pt.type) [l.NeBot] (t : Tends l A δ C') : ¬Disjoint C C' := fun n => by
  obtain ⟨y, h⟩ := (t Cᶜ (c.isOpen_compl.mem_nhdsSet.2 n.subset_compl_left)).exists
  obtain ⟨z, g, τ, m, l⟩ := d y
  obtain ⟨z', rfl⟩ := s m
  exact h z z' g l m

theorem Dominant.of_orbit (d : Dominant A δ (ρ.orbit U ζ)) (fix : ∀ u ∈ U, ρ.toAction u A = A) : Dominant A δ {ζ.type} := fun y => by
  obtain ⟨z, g, _, ⟨u, m, rfl⟩, l⟩ := d y
  have e : ρ.toAction u⁻¹ A = A := by nth_rw 1 [← fix u m]; simp
  exact ⟨z.move ρ u⁻¹, by rwa [Pt.gap, Pt.type_move, e], _, rfl, fun t => (l (ρ.toAction u⁻¹ t.1, t.2)).trans (by simp [Translations.onType])⟩

theorem Dominant.maximal (d : Dominant A δ {ζ.type}) [l.NeBot] (s : Steady l A δ) {z' : B.Pt} (le : ζ.type ≤ z'.type) : z'.type = ζ.type :=
  le_antisymm (fun t => le_of_forall_pos_le_add fun ε p => by
    obtain ⟨y, h⟩ := (s t ε p).exists
    obtain ⟨z, g, _, rfl, l⟩ := d y
    linarith [h z z' g (l.trans le), l t]) le

theorem Dominant.isGauss (d : Dominant A δ₀ {ζ.type}) (cells : M.HasCells) (pk : B.HasPackings) [l.NeBot] (s : Steady l A δ₀)
    (t : Tends l A δ (ρ.orbit U ζ)) (c : IsCompact U) (lt : δ₀ + δ₁ < δ) (rank : δ₁ < exc ⊤ A) : IsGauss ρ A δ₁ U ζ := fun z e w w' gap le => by
  classical
  suffices ∃ u ∈ U, ρ.onType u ζ.type ≤ (z.down w).type by
    obtain ⟨u, m, l⟩ := this
    have := d.maximal s (z' := w'.move ρ u⁻¹) fun t => le_trans (by simp [Translations.onType]) (l.trans le (ρ.toAction u⁻¹ t.1, t.2))
    exact ⟨u, m, by rw [Pt.type_move_eq, ← this, Pt.type_move_eq, ← onType_mul]; simp⟩
  by_contra bad
  obtain ⟨b, u, fb, o, zero, -, 𝒜, η₀, p₀, dom⟩ := exists_order_at cells.dense (isCompact_orbit (ρ := ρ) (ζ := ζ) c) orbit_subset (z.down w)
    (Set.forall_mem_image.2 fun u m l => bad ⟨u, m, l⟩)
  obtain ⟨η, p, l₀, l₁, l₂⟩ : ∃ η > 0, η ≤ η₀ ∧ η ≤ (δ - δ₀ - δ₁) / 3 ∧ η ≤ (exc ⊤ A - δ₁) / 3 := by
    simp only [← le_min_iff]; exact ⟨_, lt_min p₀ (lt_min (by linarith) (by linarith)), le_rfl⟩
  obtain ⟨A', f', near⟩ := cells.dense.exists_dist_lt A p
  have gaps {B : Fibre V.const} (z : B.Pt) (y : B.Rat) (A A' : F.Sub Unit) : z.gap y A ≤ z.gap y A' + dist A A' :=
    (z.type_le A A' _ (y.x A')).trans (by grw [y.x.excess_spec_le]; rfl)
  let Γ : Cell F := .piece ⊤ A' A' (δ₁ + 2 * η)
  have vΓ : Γ.Valid V.toPolarised := ⟨V.const.top, le_top, le_top, by linarith [excess_triangle₄ ⊤ A' A, excess_le_dist₂ A' A, dist_comm A A'], f'⟩
  obtain ⟨Δ, m, pm, v, fills, small⟩ := cells.cell (insert A' 𝒜) p
  have fin := (fb.add vΓ.finite_letters).add v.finite_letters
  have ou (z : B.Pt) := ((o.down z).inf_add (vΓ.isOrder z.rat)).mono (le_self_add (b := Δ.letters))
  have h₁ := M.mult_mono fin ((v.isOrder w.rat).mono le_add_self) ((ou z).down w) fun x => le_inf
    (dom x _ fun A m => (small _ w.rat x A (by simp [m])).trans (Arc.ord_mono (by simpa)))
    ((small _ w.rat x A' (by simp)).trans (x.ord_le_down (Y := z.x A') (by linarith [gaps w z.rat A' A, dist_comm A A'])))
  rw [M.extend w fin (ou z)] at h₁
  obtain ⟨y, h⟩ := (t _ zero).exists
  obtain ⟨z₀, g, _, rfl, le⟩ := d y
  have h₂ := M.specialise fin (o.mono (le_self_add.trans le_self_add)) .zero vΓ (by rw [zero_add]; exact le_add_self.trans le_self_add)
    (pk.leOn (le.trans e.ge) _)
  simp only [Pi.zero_apply, zero_add] at h₂
  have : (fun x : z₀.fibre.Arc => u x.down ⊓ Γ.order z₀.rat x) = 0 := inf_eq_zero_iff.2 fun x n => by
    have n : x.centre.gap z₀.rat A' < _ := Arc.ord_ne_zero.1 n
    exact h (z₀.down x.centre) _ (by linarith [(abs_le.1 (z₀.abs_type_down_sub A (y.x A) x.centre)).2, gaps x.centre z₀.rat A A']) le_rfl x.down rfl
  rw [this, M.zero fin] at h₂
  exact pm.not_ge ((fills _ w.rat _ fin le_add_self).trans (h₁.trans h₂))

theorem Dominant.mem_orbit (d : Dominant A δ {ζ.type}) (g : IsGauss ρ A δ U ζ) (c : IsCompact U) [l.NeBot] (s : Steady l A δ) {τ}
    (t : Tendsto Rat.type l (𝓝 τ)) : τ ∈ ρ.orbit U ζ := by
  choose z gap σ e le using d
  replace le (y) : (z y).type ≤ ζ.type := (le y).trans (e y).le
  have lim : Tendsto (fun y => (z y).type) l (𝓝 ζ.type) := tendsto_pi_nhds.2 fun t => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    (s t ε p).mono fun y h => show |(z y).type t - ζ.type t| ≤ ε from abs_le.2 ⟨by linarith [h _ ζ (gap y) (le y)], by linarith [le y t]⟩
  have : Tendsto Rat.type l (𝓝ˢ (ρ.orbit U ζ)) := fun N m => (lim.eventually (g.eventually m)).mono fun y h =>
    h _ rfl { κ := (z y).κ, j := .id _, x := (z y).j.toPoint.comp y.x, const {_ _ X} m := by change (z y).j (y.x X) = (z y).x X; rw [y.const m, (z y).const m] }
      y.toPt (((z y).gap_swap y A).trans_le (gap y)) fun t => (z y).j.toPoint.excess_spec_le ..
  by_contra n
  exact this.not_tendsto (disjoint_nhdsSet_nhds.2 (by rwa [(isCompact_orbit c).isClosed.closure_eq])) t

end SteinbergRankThree.Gauss
