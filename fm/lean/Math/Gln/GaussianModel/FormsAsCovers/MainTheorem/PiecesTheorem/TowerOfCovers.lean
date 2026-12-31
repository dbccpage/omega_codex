import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.ConjugateMeans

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology
open Ground.Cell (limit)

variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} [A.IsNormal] {C : ℝ}

def Frame.excess {V : Tuple A} (F : Frame V) (X : A.L.Sub Unit) : ℝ := rk (img (F.row true) X) - F.l * rk (img (F.row false) X)

structure Frame.IsLevel {V : Tuple A} (F : Frame V) (t : V.Test C) (r ε : ℝ) (β φ : (ℕ → B.ring → ℝ) → ℝ) : Prop where
  pure : F.IsPure C (C * ε)
  galois : Nonempty F.Galois
  nonneg (c : B.Cell 𝒮) : 0 ≤ β c.slow
  rational {c : B.Cell 𝒮} {Y : F.L.Sub Unit} : letI X := F.j Y; c.Within r → c.IsPower →
    V.IsSub X → A.Fixes V.group X → F.excess X ≤ 2 * (C * ε) → V.irr X ≤ 3 * C ^ 2 * ε → 0 ≤ F.excess X + ε * (t.val c X + β c.slow)
  lift {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = 𝒮) (c : B.Cell 𝒰) : (c.along π h).Within r → (c.along π h).IsPower →
    ∃ (c' : B.Cell 𝒰) (P : _), c.Embeds c' ∧ V.IsLift c' h P ∧ F.tilt (c'.along π h) (limit P) + ε * (t.t (c'.along π h) ⊥ P + β c.slow + φ c.slow) ≤ 0

def Exhaust {V : ℕ → Tuple A} (F : ∀ n, Frame (V n)) (t : ∀ n, (V n).Test C) (e : ℝ) : Prop := ∀ W ∈ 𝓝 (1 : B.G), ∀ᶠ n in atTop, ∃ U ≤ (V n).group, IsClosed (U : Set B.G) ∧ (U : Set B.G) ⊆ W ∧
  ∀ c : B.Cell 𝒮, c.IsPower → ∀ Y : (F n).L.Sub Unit, letI X := (F n).j Y
    (V n).IsSub X → A.Fixes U X → ∀ g ∈ (V n).group, (t n).val c (A.conj (fun _ => g) X) ≤ (t n).val c X + 3 * C * (V n).irr X + e

theorem tower (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (K : ℝ) (ι : Type) [Fintype ι] {α η : ℝ} (ap : 0 < α) (a1 : α ≤ 1) (one : 1 ≤ C) (pos : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {B : Ground} [TopologicalSpace.PseudoMetrizableSpace B.G] {J : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} [A.IsNormal] {V : ℕ → Tuple A}
      (F : ∀ n, Frame (V n)) {t : ∀ n, (V n).Test C} {β φ r : ℕ → _} {ψ}, A.IsFull K → AreDeterminedTests A t ι η (α / 192) → (∀ n, Emb k₀ (F n).L) →
      Tendsto r atTop atTop → (∀ n, (F n).IsLevel (t n) (r n) ε (β n) (φ n)) → Antitone (fun n => (V n).group) → Exhaust F t (α / 4) → IsAverage ψ →
      (∀ c : B.Cell 𝒮, Tendsto (φ · c.slow) (hyperfilter ℕ) (𝓝 (ψ c.slow + 5 * α))) → ∀ c : B.Cell 𝒮, ψ c.slow ≤ α := by
  have cp : 0 < C := by linarith
  filter_upwards [pieces k₀ K ι ap a1 one pos, Ioo_mem_nhdsGT (show 0 < α / (78 * C ^ 3) by positivity)]
    with ε H ⟨ep, small⟩ B _ J _ 𝒮 A _ V F t β φ ρ ψ full robust hard grows level nested exhaust mean lim
  rw [lt_div_iff₀ (by positivity)] at small
  refine H F full robust (fun n => let ⟨G⟩ := (level n).galois; ⟨G.closed, ⟨hard n⟩, (level n).pure, G.hasOrbits⟩) mean fun s W near I ν _ _ 𝒰 π h c good => ?_
  obtain ⟨n, big, ⟨U, le, closed, sub, inv⟩, within, late⟩ := ((eventually_all.2 fun a => (lim ((c a).along π h)).eventually_const_lt (lt_add_of_pos_left _ (good a).2)).and <|
    Nat.hyperfilter_le_atTop ((exhaust _ (interior_mem_nhds.2 near)).and ((eventually_all.2 fun a => grows.eventually ((c a).along π h).eventually_within).and
    (s.eventually_all.2 fun k _ => eventually_ge_atTop k)))).exists
  refine ⟨n, fun a => ⟨β n ((c a).along π h).slow + α, add_nonneg ((level n).nonneg _) ap.le, fun Y y tight => ?_, ((level n).lift h _ (within a) (good a).1).imp fun _ ⟨P, e, k⟩ =>
    ⟨P, e, k.1, by rw [show (c a).slow = ((c a).along π h).slow from rfl] at k; linear_combination k.2 + ε * big a⟩⟩⟩
  have irr : (V n).irr ((F n).j Y) ≤ 3 * C ^ 2 * ε := by linear_combination y.irr_le (level n).pure + C * tight
  obtain ⟨r, e⟩ : ∃ r, (F n).growth Y = ε * r := ⟨_, (mul_div_cancel₀ _ ep.ne').symm⟩
  obtain ⟨γ, mem, high⟩ := (level n).galois.some.exists_high (r := -r - β n ((c a).along π h).slow - α) (t n) (full 𝒮.map_id).1 cp.le _ closed le
    (fun u m => mem_interior_iff_mem_nhds.1 (sub m)) (inv _ (good a).1) y fun X₀ x fixed same => by
      let X := (F n).j X₀
      have k i := same _ (.inr ⟨((F n).row_mem i).1, ((F n).row_mem i).2.1.mono Set.subset_union_left⟩)
      have q : (F n).excess X = (F n).growth Y := by
        have r i : rk (img ((F n).row i) X) = rk (img ((F n).val ((F n).row i)) Y) := by rw [k, ← (F n).j.rk_eq, ← img_up, (F n).up_val ((F n).row_mem i).1]
        simp only [Frame.excess, r, Frame.growth, Kron.tilt, show ∀ a, up (.id (F n).L) a = a by simp [up]]; rfl
      exact lt_of_mul_lt_mul_left (by linear_combination (level n).rational (within a) (good a).1 x fixed (q ▸ tight) (same.irr ▸ irr) + q + e + ε * (13 * C * y.err_le (level n).pure cp.le (by positivity) tight + small / 2 + ap / 4)) ep.le
  exact ⟨γ, fun j => ⟨(mem j).1, fun k m => nested (late k m) (mem j).2⟩, by linear_combination ε * high - e⟩

end FormsAsCovers.Summit.Prime
