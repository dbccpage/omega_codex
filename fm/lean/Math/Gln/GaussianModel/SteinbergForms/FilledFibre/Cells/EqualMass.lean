import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ChartCell
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Main

noncomputable section
namespace SteinbergForms.Filling.Cells
open Filter Set Topology SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le margin)
open scoped Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {n a M M' : ℕ} [NeZero n] {B V V' : Set (Pt n)} {z : Pt n}

theorem exists_chart (h : Bounded B) {j} {c : ℝ} (p : 0 < c) (l : ∀ z ∈ B, c ≤ margin j z) : ∃ V ∈ around B, Affinoid V ∧ ∀ᶠ a in atTop, Nonempty (Cuts V a) := by
  obtain ⟨Ω, o, A⟩ := around_bounded h
  obtain ⟨d, d₀, d₁⟩ := NormedField.exists_norm_lt Cl p
  obtain ⟨g, i, e⟩ := ((moving_integral A).abs_margin j).exists_mem (half_pos d₀)
  replace i : g ∈ analytic Ω := regular_integral Ω ▸ ring_le_regular (moving_integral A).saturated.le i
  have s := A.sep (g := fun (_ : Unit) _ => d) i (fun _ => (analytic Ω).algebraMap_mem d) (c := ‖d‖₊) d₀ fun _ _ k => k ()
  simp only [forall_const, ← NNReal.coe_le_coe, coe_nnnorm] at s
  have G (z) (m : z ∈ Ω) {x} (l : ‖d‖ ≤ x) : x ≤ ‖g z‖ ↔ x ≤ margin j z := by simpa [((half_lt_self d₀).trans_le l).not_ge] using congr(x ≤ $(e z m))
  refine ⟨_, ?_, s, eventually_cuts s.bounded.tame d₀ fun z m => (G z m.1 le_rfl).1 m.2⟩
  have : Slow B (‖g ·‖) := .of_abs o fun _ p => ⟨g, i, by simp [p.le]⟩
  filter_upwards [o, this.gt (fun z m => (G z (subset_of_around o m) d₁.le).2 (l z m)) d₁] with _ a b using ⟨a, b.le⟩

theorem exists_atlas (h : Bounded B) : ∃ 𝒜 : Set (Set (Pt n) × Set (Pt n)), 𝒜.Finite ∧ close B ≤ ⨆ p ∈ 𝒜, close p.1 ∧ (∀ z ∈ B, ∃ p ∈ 𝒜, z ∈ p.1) ∧
    ∀ p ∈ 𝒜, p.2 ∈ around p.1 ∧ Affinoid p.2 ∧ ∀ᶠ a in atTop, Nonempty (Cuts p.2 a) := by
  suffices Bᶜ ∈ ⨅ (p : Set (Pt n) × _) (_ : p.2 ∈ around p.1 ∧ Affinoid p.2 ∧ ∀ᶠ a in atTop, Nonempty (Cuts p.2 a)), 𝓟 p.1ᶜ by
    obtain ⟨𝒜, f, k, l⟩ := mem_biInf_principal.1 this
    have c (z) (m : z ∈ B) : ∃ p ∈ 𝒜, z ∈ p.1 := by_contra fun o => l (by simpa using o) m
    refine ⟨𝒜, f, le_iff_ultrafilter.2 fun 𝒲 w => ?_, c, k⟩
    obtain ⟨p, m, e⟩ := (Ultrafilter.eventually_exists_mem_iff f).1 ((close_mem.filter_mono w).mono fun _ => c _)
    exact le_iSup₂_of_le p m (le_close e fun _ _ m _ _ l => w (close_poly m l))
  refine mem_iff_ultrafilter.2 fun 𝒰 l => 𝒰.compl_mem_iff_notMem.2 fun m => ?_
  obtain ⟨j, k⟩ := (h.tame.finite_margin m).exists
  obtain ⟨c, k, p⟩ := (k.and self_mem_nhdsWithin).exists
  obtain ⟨V, v⟩ := exists_chart (h.subset (inter_subset_left (t := {z | c ≤ margin j z}))) (j := j) p fun _ m => m.2
  exact 𝒰.compl_notMem_iff.2 (inter_mem m k) (le_principal_iff.1 (l.trans (iInf₂_le (_, V) v)))

namespace Cuts
variable (c : Cuts V a) (c' : Cuts V' a)

private def part (M : ℕ) (z : Pt n) (s t : ℝ) := inner (piece a M z.base (c.ρ z) z) (sizes M z.base (c.ρ z)) fun i => (ℓ : ℝ) ^ (-i.elim t fun _ => s)

private theorem smul_part (h : Bounded V) (m : z ∈ V) {γ : SL(n, ℚ_[ℓ])} (m' : γ • z ∈ V') (M M') :
    ∀ᶠ C in atTop, ∀ K, ∀ᶠ t in atTop, ∀ s ∈ Icc 0 K, γ • c.part M z (s + C) (t + C) ⊆ c'.part M' (γ • z) s t := by
  obtain ⟨D, A, B, D₀⟩ := ((shell_smul h.tame γ).and (c'.eventually_piece.and (eventually_ge_atTop 0))).exists
  filter_upwards [eventually_ge_atTop (D + D), eventually_ge_atTop (M' : ℝ)] with C x y K
  obtain ⟨r, S, p⟩ := ((c.mem_shell (K + C)).and self_mem_nhdsWithin).exists
  filter_upwards [Local.tendsto_rpow_neg.eventually_le_const p, eventually_ge_atTop 0] with t l t₀ s i
  refine smul_set_subset_iff.2 fun w ⟨u, v⟩ => ?_
  have b {e} (l : e ≤ t + M') : ‖w.base - z.base‖ ≤ (ℓ : ℝ) ^ (-e) := (mul_pow_le.1 (v none)).trans (p_rpow_le.2 (by dsimp; linarith [M.cast_nonneg (α := ℝ)]))
  obtain ⟨j, k⟩ := B _ m' s i.1 _ (A a z m _ (by linarith [i.1]) w (antitone_shell _ _ (by linarith)
    (S z m w u.1 ((b (by simp)).trans l) (s + C) (by linarith [i.2]) fun k => v (some k))))
  exact ⟨k _ _ (by simpa only [Shtuka.base_sl_smul] using b (by linarith)), Option.forall.2 ⟨mul_pow_le.2 (by simpa using b le_rfl), j⟩⟩

theorem mass_eq (h : Affinoid V) (h' : Affinoid V') (l : c.M ≤ M) (l' : c'.M ≤ M') (m : z ∈ V) {γ : SL(n, ℚ_[ℓ])} (m' : γ • z ∈ V') :
    c.mass M z = c'.mass M' (γ • z) := by
  obtain ⟨C, A, B, p⟩ := ((c.smul_part c' h.bounded m m' M M').and ((c'.smul_part c h'.bounded m' (γ := γ⁻¹) (by simpa) M' M).and (eventually_ge_atTop 0))).exists
  refine ((c.family h l).hasMass m).eq ((c'.family h' l').hasMass m') γ p fun K => ?_
  obtain ⟨t, H, q⟩ := ((eventually_forall_ge_atTop.2 ((A (C + K)).and (B K))).and (eventually_ge_atTop 0)).exists
  have o (i : Option (Eqn n)) : C ≤ i.elim (t + C) fun _ => C := by cases i <;> simp [q]
  refine ⟨_, _, fun i => ⟨o i, o i⟩, fun s i => ⟨?_, ?_⟩⟩
  · convert (H (t + C + s) (by linarith [i.1])).1 (C + s) ⟨by linarith [i.1], by linarith [i.2]⟩ using 2 <;> exact congrArg _ (funext fun i => by cases i <;> rfl)
  rw [subset_smul_set_iff]
  convert (H (t + s) (by linarith [i.1])).2 s i using 2 <;> simp only [part, inv_smul_smul] <;> exact congrArg _ (funext fun i => by cases i <;> dsimp <;> ring_nf)

end Cuts

theorem eventually_mass (h : Bounded B) : ∀ᶠ a in atTop, ∃ μ > 0, ∀ z ∈ B, ∀ V (c : Cuts V a) M, Affinoid V → c.M ≤ M → z ∈ V → c.mass M z = μ := by
  obtain rfl | ⟨x, i⟩ := B.eq_empty_or_nonempty; · exact .of_forall fun _ => ⟨1, by simp⟩
  obtain ⟨Y, s, b, H⟩ := exists_connected h
  obtain ⟨𝒜, f, l, cov, k⟩ := exists_atlas b
  filter_upwards [f.eventually_all.2 fun p m => (k p m).2.2] with a C
  let R (z : Pt n) (q) := ∃ w ∈ MulAction.orbit SL(n, ℚ_[ℓ]) z, ∃ (V : _) (c : Cuts V a) (M : _), Affinoid V ∧ c.M ≤ M ∧ w ∈ V ∧ c.mass M w = q
  have E {V} (c : Cuts V a) {M z} (v : Affinoid V) (l : c.M ≤ M) (m : z ∈ V) : c.mass M z = Classical.epsilon (R z) := by
    obtain ⟨_, ⟨γ, rfl⟩, _, c', _, v', l', m', e⟩ := Classical.epsilon_spec (p := R z) ⟨_, z, MulAction.mem_orbit_self z, V, c, M, v, l, m, rfl⟩
    exact (c.mass_eq c' v v' l l' m m').trans e
  obtain ⟨p, m, j⟩ := cov x (s i)
  replace j := subset_of_around (k p m).1 j
  refine ⟨_, E _ (k p m).2.1 le_rfl j ▸ (C p m).some.mass_pos (k p m).2.1 le_rfl j, fun z o V c M v u w =>
    (E c v u w).trans (H _ (Classical.epsilon <| R ·) (by simp [R]) (l ?_) z o x i)⟩
  simp only [mem_iSup]; intro p m
  obtain ⟨⟨c⟩, o, v, -⟩ := And.intro (C p m) (k p m)
  have F := c.family v le_rfl
  filter_upwards [close_mem, mem_map.1 o, F.finite_mass.eventually_all.2 fun q _ =>
    (Slow.analytic o ((regular_integral _).le (F.regular_mass fun r => if r = q then 0 else 1))).stays one_pos] with w x y S
  replace x := subset_of_around o x
  change Classical.epsilon _ = _; rw [← E c v le_rfl x, ← E c v le_rfl y, eq_comm, Cuts.mass, Cuts.mass]
  by_contra e; simpa [e] using (S _ ⟨_, x, rfl⟩).1

theorem eventually_charts {G : Type} [Group G] [TopologicalSpace G] [MeasureTheory.MeasureSpace G] (P : CellParameters G) (o : P.radius < 1) (h : Bounded B) :
    ∀ᶠ a in atTop, ∃ μ > (0 : ℚ), ∀ᶠ η in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, ∀ D : Discs ⟨a, η, (ℓ : ℝ) ^ (-M : ℝ)⟩, ∀ᶠ k in atTop, ∀ z ∈ B, ∃ U Z m,
      Suits P D z U Z ∧ (m : ℕ) = μ * ℓ ^ (k * (n * n)) ∧ ∀ᶠ 𝕜 in atTop, Nonempty (Split (𝕜, k) U Z m) := by
  obtain ⟨𝒜, f, -, cov, k⟩ := exists_atlas h
  have := f.to_subtype
  filter_upwards [eventually_mass h, eventually_all.2 fun p : 𝒜 => (k p p.2).2.2.and (shell_small (k p p.2).2.1.bounded.tame P.radius_pos)] with a ⟨μ, q, E⟩ C
  refine ⟨μ, q, (eventually_all.2 fun p => (C p).1.some.eventually_suits (k p p.2).2.1 P o ((C p).2 · · 0)).mono fun η H => ?_⟩
  filter_upwards [eventually_all.2 H, eventually_all.2 fun p => eventually_ge_atTop (C p).1.some.M] with M H l D
  filter_upwards [eventually_all.2 (H · D)] with j H z m
  obtain ⟨p, i, u⟩ := cov z m
  replace u := subset_of_around (k p i).1 u
  exact E z m _ _ M (k p i).2.1 (l ⟨p, i⟩) u ▸ H ⟨p, i⟩ z u

end SteinbergForms.Filling.Cells
