import Gln.GaussianModel.RankTwo.MainComponent.Local.Basic
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P} (G : Grids K w) (𝒰 : Ultrafilter I) (N : Fam K P I) (a b : ℝ)

def Grids.Degree : Prop := ∀ Θ ≥ 0, ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ r,
  G.mean (C.rowLen (N.ker i) (N.lat i) Θ r) ≤ (Θ ^ 2 / 2 + b * Θ + ε) * w (N.familySample i).rank

structure Grids.Plain : Prop where
  fst_nonneg : 0 ≤ a
  snd_nonneg : 0 ≤ b
  rank_pos (i) : 0 < w (N.familySample i).rank
  rows : G.Degree 𝒰 N b
  columns : G.swap.Degree 𝒰 N a
  fills : ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in G.filter, ∀ s t, C.ρ.mass s ≤ a - ε ∨ #s ≤ 1 → C.γ.mass t ≤ b - ε ∨ #t ≤ 1 →
    (1 - ε) * (#s * #t * C.μ * w (N.familySample i).rank) ≤ G.mean fun ω => len (N.lat i) (C.van (N.ker i) ω s t 1)

variable {G 𝒰 N a b}

theorem Grids.Plain.swap (h : G.Plain 𝒰 N a b) : G.swap.Plain 𝒰 N b a := ⟨h.snd_nonneg, h.fst_nonneg, h.rank_pos, h.columns, h.rows, fun ε e =>
  (h.fills ε e).mono fun _ h => eventually_map.2 <| h.mono fun C h t s p q => by simpa only [Grid.van_swap, mul_comm (#t : ℝ)] using h s t q p⟩

theorem Grid.move_van {Ω} (C : Grid K P Ω) {g : Equiv.Perm Site} (h : ∀ x ∈ C.sites, g x = x) (A : P → K.Sub Unit) (ω s t Θ) :
    move g (C.van A ω s t Θ) = C.van (fun z => perm g (A z)) ω s t Θ := eq_of_forall_le_iff fun Y => by
  rw [← move_move_inv g Y, move_le_move_iff, C.le_van_iff, C.le_van_iff]
  refine forall₄_congr fun r _ c _ => ?_
  rw [← move_le_move_iff (g := g), Hom.map_sup, move_sub, Hom.map_sup, move_ball, On.fixed ((C.cone ω).on_ker r c) h]

variable (G) in
theorem Grids.len_move (g : Equiv.Perm Site) (A : P → K.Sub Unit) [a : HasLim A] (Y Z : K.Mod Unit) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len (move g Y) (move g Z ⊔ C.van (fun z => perm g (A z)) ω s t Θ) = len Y (Z ⊔ C.van A ω s t Θ) := by
  obtain ⟨⟨S, s, a⟩, T, t, y⟩ := And.intro a.out (exists_lies (Y.prod Z))
  filter_upwards [G.off (s.union t), G.off ((s.union t).image g)] with C d e ω _ _ Θ
  obtain ⟨h, p, q⟩ := Site.exists_glue₂ C.countable (s.union t) 1 g d (by simpa using e)
  rw [← ValuedField.len_move h Y, Hom.map_sup, C.move_van p, Lies.congr (by sites) q, Lies.congr (X := Z) (by sites) q]
  simp only [On.congr (On.inl (a _)) q]

variable (G N) in
theorem Grids.eventually_len_sampledSystem_eq_len_lat (i) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len (lat (N.familySample i).source) (C.van (N.familySample i).kernel ω s t Θ) = len (N.lat i) (C.van (N.ker i) ω s t Θ) := by
  obtain ⟨g, s, k⟩ := Samp.exists_perm (N.source i) (N.kernel i)
  rw [Fam.familySample, s, k]
  simpa [Fam.ker] using! G.len_move g (N.ker i) (lat (N.source i)) ⊥

theorem Grids.degree_of_rowBound (p : ∀ i, 0 < w (N.familySample i).rank) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, G.RowBound (N.familySample i) (b + ε)) : G.Degree 𝒰 N b := fun Θ t ε e => by
  obtain ⟨δ, d, l⟩ := Run.exists_pos_of_lt (f := fun δ => δ * Θ + δ) (c := ε) (by simpa)
  filter_upwards [h δ d] with i h
  filter_upwards [h Θ t _ (mul_pos d (p i)), G.eventually_len_sampledSystem_eq_len_lat N i] with C h k r
  have := h r
  unfold Grid.rowLen Grid.len at this ⊢; simp only [k] at this; nlinarith [p i]

theorem Surface.Rect.plain {𝓢 : Surface K P} (h : 𝓢.Rect 𝒰 N.familySample a b) : 𝓢.grids.Plain 𝒰 N a b where
  __ := h
  rank_pos := h.rank_pos
  rows := Grids.degree_of_rowBound h.rank_pos fun ε e => (h.rows ε e).mono fun _ h => h _ (.refl _)
  columns := Grids.degree_of_rowBound h.rank_pos h.columns
  fills ε e := (h.fills ε e).mono fun i h => by filter_upwards [h, 𝓢.grids.eventually_len_sampledSystem_eq_len_lat N i] with C h k using by simpa only [k] using h

end RankTwoForms.Component
