import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.SmallMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.InducedModels

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model Filter Topology NumberField Finer
open GaussianFoundations (Lin World)
open Twin (π)

namespace Finer
variable {P β : Type} {d : ℕ} {s : ℕ → P} {p : P}

theorem tendsto_of_near {w u : P → ℝ} (le : ∀ᶠ k in atTop, w (s k) ≤ 2 * w p)
    (h : ∀ δ > 0, ∃ v : P → ℝ, Tendsto (v <| s ·) atTop (𝓝 (v p)) ∧ ∀ q, |u q - v q| ≤ δ * w q) : Tendsto (u <| s ·) atTop (𝓝 (u p)) := Metric.tendsto_nhds.2 fun ε z => by
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt z (3 * w p + 1)
  obtain ⟨v, t, near⟩ := h δ o
  filter_upwards [le, Metric.tendsto_nhds.1 t δ o] with k a b
  have x : dist (u (s k)) (v (s k)) ≤ _ := near (s k); have y : dist (u p) (v p) ≤ _ := near p
  linarith [dist_triangle4_right (u (s k)) (u p) (v (s k)) (v p), mul_le_mul_of_nonneg_left a o.le]

variable [Meets d P]

theorem approaches_of_units (lim : ∀ u ∈ units P, Tendsto (u <| s ·) atTop (𝓝 (u p))) (le : ∀ᶠ k in atTop, weak (s k) ≤ 2 * weak p) : Approaches weak s p :=
  ⟨fun _ c => tendsto_of_near le fun δ o => (Meets.dense c δ o).imp fun _ => .imp_left fun ⟨_, ne, m, e⟩ => by
    simp only [e]; exact .finset_sup'_nhds_apply ne fun v i => lim v (m v i), le⟩

theorem approaches_twin {b : P → β} {s : ℕ → Twin b} {x : Twin b} (h : ∀ i, Approaches weak (π i ∘ s) (π i x)) : Approaches Twin.weak s x := by
  have le : ∀ᶠ k in atTop, (s k).weak ≤ 2 * x.weak := (eventually_all.2 (h · |>.2)).mono fun _ l => (Finset.sum_le_sum fun i _ => l i).trans (Finset.mul_sum ..).ge
  refine ⟨fun u (c : Twin.Cone u) => ?_, le⟩
  induction c with
  | pull i c => exact (h i).lim c
  | add _ _ a b => exact a.add b
  | smul _ _ a => exact a.const_mul _
  | sup _ _ a b => exact a.max b
  | limit v _ l a => exact tendsto_of_near le fun δ o => ⟨_, a δ o, fun y => (l δ o y).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => le_weak _) o.le)⟩

end Finer

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S)

namespace Total

@[ext] structure Seen where
  val : T.P
  ne_zero : (T.place val).1.val ≠ 0

@[ext] structure SeenTwin where
  val : Twin T.under
  ne_zero (i : Fin 2) : (T.place (π i val)).1.val ≠ 0

instance : Nonempty T.Seen := not_isEmpty_iff.1 fun no => by
  obtain ⟨Q, q, big, -⟩ := T.sized_joint
  have z (p) : Q ((Over.val (T.place p)).comp (.inl ..)) = 0 := by
    rw [show (Over.val (T.place p)).comp (.inl ..) = 0 from not_not.1 fun k => no.elim ⟨p, by simpa [Over.val] using k⟩, q.toric.map_zero]
  have := T.places.computes (j := 2 * frank n) fun _ => (q.comp (.inl (Joint n) (ℕ →₀ ℝ))).toric
  simp only [z, Fin.prod_const, ← Pi.zero_def, map_zero, zero_pow (Nat.mul_pos two_pos (fieldRank_pos n)).ne'] at this
  exact big.ne (this.trans (by rw [Numbers.comap_num T.count.numbers, map_pow (Chow.map _), Chow.map_of _ q.toric]))

instance : Nonempty T.SeenTwin := let ⟨p⟩ : Nonempty T.Seen := inferInstance; ⟨Twin.diag _ p.1, fun _ => p.2⟩

instance : Divisors T.Seen := induced Seen.val

instance : Divisors T.SeenTwin := induced SeenTwin.val

instance : SMul (Special n) T.Seen := ⟨fun g p => ⟨g • p.1, fun z => p.2 <| AddMonoidHom.ext fun φ => by
  have := DFunLike.congr_fun (val_shift g⁻¹ (T.place (g • p.1))) (φ, 0)
  rw [← T.moves.eq, inv_smul_smul] at this
  simpa [Over.val, FormsAsCovers.Cover.Model.move, z] using this⟩⟩

instance : MulAction (Special n) T.Seen := Function.Injective.mulAction Seen.val (fun _ _ => Seen.ext) fun _ _ => rfl

variable {T}

def SeenTwin.at' (i : Fin 2) (x : T.SeenTwin) : T.Seen := ⟨π i x.1, x.2 i⟩

theorem exists_horizontal (full : T.IsFull) : ∃ p, ∀ χ, Over.val (T.place p) (Square.basic n χ) = 0 := by
  obtain ⟨φ, major, rules, -⟩ := Square.exists_series T
  obtain ⟨χ, sees⟩ := rules.1.exists_seq (Square.basic n)
  obtain ⟨_, ⟨⟨_, ⟨p, rfl⟩, rfl⟩, c⟩, z⟩ := (Square.isProduct_square full).exists_horizontal (by have := T.rank; omega)
    (major.livesOn Joined.two_mul_frank (T.places.lives (T := .range T.place) (.of_forall Set.mem_range_self))) χ
  exact ⟨p, sees _ ⟨⟨_, T.mem_pairs p, rfl⟩, c⟩ z⟩

namespace HasExplicitMajorants
variable (h : T.HasExplicitMajorants) (full : T.IsFull)
include h full

theorem exists_approaches (p : T.P) : ∃ s : ℕ → T.Seen, (∀ k, T.under (s k).1 = T.under p) ∧ Approaches weak (Seen.val ∘ s) p := by
  obtain ne | z := ne_or_eq (T.place p).1.val 0
  · exact ⟨fun _ => ⟨p, ne⟩, fun _ => rfl, fun _ _ => tendsto_const_nhds, .of_forall fun _ => le_mul_of_one_le_left (weak_pos p).le one_le_two⟩
  obtain ⟨⟨W, -, k⟩, o, flat⟩ := And.intro h (exists_horizontal full)
  have det : (T.place o).1.det.val = 0 := AddMonoidHom.ext fun φ => by simpa using flat (φ, 0)
  obtain ⟨φ, ne⟩ : ∃ φ, (T.place o).1.chain.val φ ≠ 0 := not_forall.1 fun e => (k.fits o).2 <| AddMonoidHom.ext fun φ =>
    (add_assoc ..).trans ((congrArg₂ (· + ·) (e φ.1.1) ((Square.val_basic (T.place o) (φ.1.2, φ.2)).symm.trans (flat _))).trans (add_zero 0))
  obtain ⟨w, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have zero : (T.place p).1.det.val = 0 := AddMonoidHom.ext fun φ => by simpa [Pair.val] using DFunLike.congr_fun z (0, φ)
  have this (i) : ∃ s : T.Seen, T.under s.1 = T.under p ∧ (∀ ψ, Over.val (T.place s.1) ψ = w i * (T.place o).1.chain.val ψ.1.1 + Over.val (T.place p) ψ) ∧
      weak s.1 ≤ w i * Build.maj (Measure.orders n W.k).weak (T.place o).1.chain + weak p := by
    obtain ⟨q, e, val, mem⟩ := exists_small_pair (T.mem_pairs o).1.1.1 det zero (pos i)
    have eq (ψ) : q.val ψ = w i * (T.place o).1.chain.val ψ.1 := (congrArg₂ (· + ·) (val ψ.1) (DFunLike.congr_fun (e ▸ zero) ψ.2)).trans (add_zero _)
    have seen := (eq (φ, 0)).trans_ne (mul_ne_zero (pos i).ne' ne)
    obtain ⟨order, small⟩ := Build.hasOrder_and_majorant_le (c := q.chain) (k := (Measure.orders n W.k).weak) fun ψ l =>
      (val ψ).trans_le (mul_le_mul_of_nonneg_left ((le_of_abs_le ((k.fits o).1.1.abs_le l)).trans_eq (one_mul _)) (pos i).le)
    obtain ⟨s, place⟩ := k.all (q := (q, (T.place p).2)) ⟨e.symm ▸ T.mem_base p, mem ..⟩ ⟨order, e.symm ▸ (k.fits p).1.2⟩
      fun z => seen (by simpa [Over.val] using DFunLike.congr_fun z ((φ, 0), 0))
    refine ⟨⟨s, fun z => seen (by rw [place] at z; exact DFunLike.congr_fun z _)⟩, by simp only [under, place, e], fun ψ => by simp [place, Over.val, eq, z], ?_⟩
    simp only [k.weak_eq, Weights.upper, place, e]; linarith [(k.fits p).1.1.nonneg]
  choose s same val le using this
  have t (a b : ℝ) : Tendsto (w · * a + b) atTop (𝓝 b) := by simpa using (lim.mul_const a).add_const b
  refine ⟨s, same, approaches_of_units (fun u m => ?_) (((t ..).eventually_le_const (lt_two_mul_self (weak_pos p))).mono fun i => (le i).trans)⟩
  obtain ⟨ψ, rfl⟩ := (T.places.mem_units u).1 m
  exact (t ..).congr fun i => (val i ψ).symm

theorem dense : AreDense (Seen.val (T := T)) weak := areDense fun p => (h.exists_approaches full p).imp fun _ => And.right

theorem denseTwin : AreDense (SeenTwin.val (T := T)) Twin.weak := areDense fun x => by
  choose s same t using fun i => h.exists_approaches full (π i x)
  exact ⟨fun k => ⟨⟨fun i => (s i k).1, by rw [same, same, x.base 0 1]⟩, fun i => (s i k).2⟩, approaches_twin t⟩

end HasExplicitMajorants
end Total
end FormsAsCovers.Summit
