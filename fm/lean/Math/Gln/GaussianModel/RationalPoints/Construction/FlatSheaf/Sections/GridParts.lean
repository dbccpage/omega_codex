import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.SecondGrid
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Flatness
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Neutral
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology Finset
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {𝒰 : Ultrafilter I} {A A' a ε : ℝ} (M : Master W) {s t : M.Part}

def second (A : ℝ) : M.Part := fun i j =>
  (range ⌈A / (M.grid i.2.2).ε⌉₊).image fun k => 2 * (⌈(M.w i.2.1 - (M.spot i j).width A) / (M.grid i.2.2).ε⌉₊ + k) + 1

private theorem ceil_mul (p : 0 < ε) (h : 0 ≤ A) : A ≤ ⌈A / ε⌉₊ * ε ∧ ⌈A / ε⌉₊ * ε ≤ A + ε :=
  ⟨(div_le_iff₀ p).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (div_nonneg h p.le), add_mul, div_mul_cancel₀ _ p.ne', one_mul]⟩

private theorem hasDegree (h : 0 ≤ A) (e : ∀ i j, (s i j).card = ⌈A / (M.grid i.2.2).ε⌉₊) : M.HasDegree s A :=
  ⟨1, fun i j => by have := ceil_mul (M.good i.2.2).pos h; rw [e, abs_le]; constructor <;> linarith⟩

theorem degree_first (h : 0 ≤ A) : M.HasDegree (M.first A) A := M.hasDegree h fun _ _ => (card_image_of_injective _ fun _ _ => by simp).trans (card_range _)
theorem degree_second (h : 0 ≤ A) : M.HasDegree (M.second A) A := M.hasDegree h fun _ _ => (card_image_of_injective _ fun _ _ => by simp).trans (card_range _)

theorem degree_both (h : 0 ≤ A) : M.HasDegree (M.first A ⊔ M.second A) (A + A) := by
  obtain ⟨C, k⟩ := M.degree_first h
  obtain ⟨D, l⟩ := M.degree_second h
  refine ⟨C + D, fun i j => ?_⟩
  rw [show (M.first A ⊔ M.second A) i j = M.first A i j ∪ M.second A i j from rfl, card_union_of_disjoint (disjoint_left.2 (by simp only [first, second, Grid.even]; grind))]
  have := abs_le.1 (k i j); have := abs_le.1 (l i j)
  rw [abs_le, Nat.cast_add]; constructor <;> linarith

theorem first_mono : Monotone M.first := fun _ _ l _ _ => image_subset_image (range_mono (Nat.ceil_mono (div_le_div_of_nonneg_right l (M.good _).pos.le)))
theorem free_first (A a) : M.Free (M.first A) a := fun _ _ k m => by obtain ⟨_, -, _⟩ := mem_image.1 m; omega

theorem free_both (A) : M.Free (M.first A ⊔ M.second A) A := fun i j k m => (mem_union.1 m).elim (M.free_first A A i j k) fun m =>
  let ⟨_, _, e⟩ := mem_image.1 m; (div_le_iff₀ (M.good _).pos).1 (Nat.ceil_le.1 (by dsimp only at e ⊢; omega))

def last (A : ℝ) (i : M.Index I) (j : (W i.1).J) (k : ℕ) : ℝ := A + (M.w i.2.1 - (M.spot i j).width A) - ((k / 2 : ℕ) + 1) * (M.grid i.2.2).ε

private theorem abs_share_le {m : ℝ} (p : 0 < ε) (pos : 0 < A) (h : 0 ≤ m) (l : 0 ≤ a) (l' : a ≤ A) :
    |(∑ k ∈ range ⌈A / ε⌉₊, if A + m - ((⌈m / ε⌉₊ + k : ℕ) + 1) * ε < a then 1 else 0 : ℝ) / ⌈A / ε⌉₊ - a / A| ≤ 3 * ε / A := by
  obtain ⟨a₁, a₂⟩ := ceil_mul p pos.le
  obtain ⟨m₁, m₂⟩ := ceil_mul p h
  generalize ⌈A / ε⌉₊ = n at *; generalize ⌈m / ε⌉₊ = r at *
  obtain ⟨q, e⟩ : ∃ q, q * ε = A + m - a - r * ε := ⟨_, div_mul_cancel₀ _ p.ne'⟩
  have q₁ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) p
  have q₂ : ⌊q⌋₊ * ε ≤ A - a := (le_total q 0).elim (fun z => by simpa [Nat.floor_of_nonpos z]) fun z => by nlinarith [Nat.floor_le z]
  have : (range n).filter (fun k => A + m - ((r + k : ℕ) + 1) * ε < a) = Ico ⌊q⌋₊ n := by
    ext k
    rw [Finset.mem_filter, mem_Ico, mem_range, and_comm, ← Nat.lt_succ_iff, Nat.floor_lt' k.succ_ne_zero, ← mul_lt_mul_iff_left₀ p (b := q), e]
    push_cast; exact and_congr_left' ⟨fun _ => by linarith, fun _ => by linarith⟩
  rw [sum_boole, this, Nat.card_Ico, Nat.cast_sub (Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith) p)), ← mul_div_mul_right _ (n : ℝ) p.ne', abs_sub_le_iff,
    sub_le_iff_le_add, sub_le_comm, ← add_div, ← sub_div, div_le_div_iff₀ (pos.trans_le a₁) pos, div_le_div_iff₀ pos (pos.trans_le a₁)]
  constructor <;> nlinarith

variable [c.spectrum.Growth]

theorem spread (pos : 0 < A) : Spread 𝒰 A (M.second A) (M.last A) := fun a l l' θ p => M.eventually <| .of_forall fun n => by
  filter_upwards [eventually_all.2 fun j => M.eventually_width n j A] with m w
  filter_upwards [(((Grid.tendsto_ε.comp M.thin).const_mul 3).div_const A).eventually_le_const (u := θ) (by simpa)] with γ e j
  rw [share, second, sum_image (by simp [Set.InjOn]), card_image_of_injective _ fun _ _ => by simp, card_range]
  simp only [last, show ∀ k : ℕ, (2 * k + 1) / 2 = k by omega]
  exact (abs_share_le (M.good γ).pos pos (sub_nonneg.2 (w j γ)) l l').trans e

theorem few_secondGridPart (e : ∀ n j, M.round n j = (W n j).form) (A) : M.DependsOnlyOnPieceData (M.second A) := fun i j j' v p r => by
  rw [e, e] at r; simp only [second, Spot.width, Spot.D, v, p, r]

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] [c.C.toClass.HasScalars k]
  [Unbounded (𝒰 : Filter I)] {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {B : ℝ≥0∞} {M}
  (flat : W.IsFlat 𝒰 B) (r : W.Rounds 𝒰 M.round)
include flat r

variable (N) in
theorem DependsOnlyOnPieceData.level (few : M.DependsOnlyOnPieceData s) (sw : c.C.HasSwaps) (g : Λ.Gives F) (d : M.HasDegree s A) (pos : 0 < A) : Nonempty (M.Level N Λ F s A) :=
  let ⟨_, _, _, _, _, _, _, h⟩ := (M.isWeaklyFlat_sections_stages N flat r few d pos).exists_sheaf k sw; nonempty_level g d pos h

theorem Level.ht_T (G : M.Level N Λ F s A) (free : M.Free s a) (l : 0 ≤ a) (p) : G.sheaf.Fin p (G.T a) ∧ G.sheaf.ht p (G.T a) ≤ ‖p.2.1‖ ^ 2 / A := by
  obtain ⟨X, f, e, b⟩ := M.exists_neutral (ι := Unit) (N := N) k flat r G.degree G.pos l free
  have t := (G.limit.to_lim (M.has_Ψ N s W.fin_top a)).congr f.1 (tendsto_const_nhds.congr' (e.mono fun i e => by simp only [e, Stage.dist_self]))
  refine G.sheaf.fin_of_approx fun ε q => ⟨_, (G.gives.ht_le t f ((b p _ (mul_pos G.pos q)).mono fun i l => ?_)).imp_right fun l => ⟨(dist_self _).trans_le q.le, l⟩⟩
  exact le_of_mul_le_mul_left (by simpa [mul_add, mul_div_cancel₀ _ G.pos.ne'] using l) G.pos

theorem Level.neutral_T (G : M.Level N Λ F s A) (free : M.Free s a) (l : 0 ≤ a) (v) : G.sheaf.Neutral (v, 0) (G.T a) :=
  G.sheaf.neutral_iff_le.2 (by simpa using G.ht_T flat r free l (v, 0))

end GaussianFoundations.Points.Construction.Flat.Master
