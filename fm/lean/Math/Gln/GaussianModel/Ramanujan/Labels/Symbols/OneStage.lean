import Gln.GaussianModel.Ramanujan.Labels.Symbols.GeneralRows
import Gln.GaussianModel.Ramanujan.Labels.Statement

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations MeasureTheory TensorProduct symmDiff
open GaussianFoundations.Laurent (Op)

variable {L L' : Lin} [Ranked L] [Ranked L'] {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] {μ : Measure Ω}

variable (L μ) in
structure Stage (T : Finset Γ) (D : Finset (Set Ω)) (ε : ℝ) where
  R : Type
  A : Type
  G : Type
  [ringR : Ring R]
  [ringA : Ring A]
  [monoid : AddCommMonoid G]
  char (p : ℕ) [HasChar L p] : (p : R) = 0
  regular (x : R) : ∃ y, x * y * x = x
  op : R →+* Op L
  spectators : HasCommutingMatrixRings ((opRank L).comap op) .univ
  ν : RankFn A
  Φ : R →+* A
  π : G →+ A →+ Op L
  norm_π (g a) : ‖π g a‖ ≤ ν a
  left (z g) : ∃ g', ∀ a, π g' a = z * π g a
  right (y g) : ∃ g', ∀ a, π g' a = π g (y * a)
  b : SimpleFunc Ω A
  rank_b (ω) : ν (b ω) ≤ 1
  spread (x) : ∃ g : A → G, ∫ ω, ‖π (g (b ω)) (Φ x * b ω) - 1‖ ∂μ ≤ 1 - ‖op x‖ + ε
  colour : ∀ C ∈ D, ∃ x y, ‖op y‖ ≤ ε ∧ ∀ ω, Φ (1 - y) * (Φ x * b ω) = Φ (1 - y) * C.indicator b ω
  ρ : Γ → R
  ρ_one : ρ 1 = 1
  ρ_mul : ∀ γ ∈ T, ∀ δ ∈ T, γ * δ ∈ T → ∃ y, ‖op y‖ ≤ ε ∧ ∫ ω, ν (Φ (1 - y) * (Φ (ρ (γ * δ)) * b ω - Φ (ρ γ * ρ δ) * b ω)) ∂μ ≤ ε
  c : Γ → SimpleFunc Ω A
  Θ : A → Op L
  π_c (g a γ ω) : π g (a * c γ ω) = π g a * Θ (c γ ω)
  move : ∀ γ ∈ T, ∃ y, ‖op y‖ ≤ ε ∧ ∫ ω, ν (Φ (1 - y) * (Φ (ρ γ) * b ω - b (γ • ω) * c γ ω)) ∂μ ≤ ε

attribute [instance] Stage.ringR Stage.ringA Stage.monoid

namespace Stage

variable {T : Finset Γ} {D : Finset (Set Ω)} {ε : ℝ} (S : Stage L μ T D ε) {p : ℕ} [HasChar L p] [HasChar L' p]

def mono {T' : Finset Γ} {δ : ℝ} (s : T' ⊆ T) (l : ε ≤ δ) : Stage L μ T' D δ where
  __ := S
  spread x := (S.spread x).imp fun _ h => h.trans (by gcongr)
  colour C m := (S.colour C m).imp fun _ => .imp fun _ => .imp_left l.trans'
  ρ_mul γ a η b c := (S.ρ_mul γ (s a) η (s b) (s c)).imp fun _ => .imp l.trans' l.trans'
  move γ a := (S.move γ (s a)).imp fun _ => .imp l.trans' l.trans'

instance : Algebra (ZMod p) S.R := zmodAlgebra (S.char p)

variable (p) in
def symbol (j : Op L →+* Op L') (g : S.G) : S.R →ₗ[ZMod p] SimpleFunc Ω (Op L') :=
  (AddMonoidHom.mk' (fun x => S.b.map fun a => j (S.π g (S.Φ x * a))) fun _ _ => by ext1; simp [add_mul]).toZModLinearMap p

@[simp] theorem symbol_apply (j : Op L →+* Op L') (g x ω) : S.symbol p j g x ω = j (S.π g (S.Φ x * S.b ω)) := rfl

variable [IsProbabilityMeasure μ]

theorem integral_le {C : Set Ω} (m : MeasurableSet C) {v : Ω → S.A} (h : ∀ ω ∈ C, S.ν (v ω) ≤ S.ν (S.b ω)) (k : ∀ ω ∉ C, v ω = 0) :
    ∫ ω, S.ν (v ω) ∂μ ≤ μ.real C := by
  rw [← integral_indicator_one m]
  refine integral_mono_of_nonneg (.of_forall fun _ => S.ν.nonneg _) ((integrable_const 1).indicator m) (.of_forall fun ω => ?_)
  by_cases i : ω ∈ C
  · simpa [i] using (h ω i).trans (S.rank_b ω)
  · simp [i, k ω i]

theorem colour_near {C C' : Set Ω} (m : MeasurableSet C) (m' : MeasurableSet C') (h : C' ∈ D) :
    ∃ x y, ‖S.op y‖ ≤ ε ∧ ∫ ω, S.ν (S.Φ (1 - y) * (S.Φ x * S.b ω - SimpleFunc.restrict 1 C ω * S.b ω)) ∂μ ≤ μ.real (C ∆ C') := by
  obtain ⟨x, y, l, e⟩ := S.colour C' h
  refine ⟨x, y, l, S.integral_le (m.symmDiff m') (fun ω => ?_) fun ω => ?_⟩ <;> rw [mul_sub, e] <;> generalize S.Φ (1 - y) = z <;>
    by_cases i : ω ∈ C <;> by_cases i' : ω ∈ C' <;> simp [Set.mem_symmDiff, m, i, i', S.ν.mul_le_right]

theorem norm_le (x : S.R) : ‖S.op x‖ ≤ ∫ ω, S.ν (S.Φ x * S.b ω) ∂μ + ε := by
  obtain ⟨g, h⟩ := S.spread x
  have i := integrable_step μ S.b fun a => S.ν (S.Φ x * a)
  have j := integrable_step μ S.b fun a => ‖S.π (g a) (S.Φ x * a) - 1‖
  have := integral_mono (integrable_const 1) (i.add j) fun ω => by
    have := (opRank L).le_add_sub 1 (S.π (g (S.b ω)) (S.Φ x * S.b ω))
    rw [opRank_one, RankFn.sub_comm, opRank_apply, opRank_apply] at this
    exact this.trans (add_le_add_left (S.norm_π ..) _)
  rw [integral_add' i j] at this; simp only [integral_const, probReal_univ, one_smul] at this; linarith

theorem general [Fact p.Prime] (sp : HasCommutingMatrixRings (opRank L) .univ) (j : Op L →+* Op L') (hj : ∀ x, ‖j x‖ = ‖x‖) {J ι : Type} {K : J → Type}
    [∀ l, CommRing (K l)] [∀ l, Nontrivial (K l)] [∀ l, Algebra (ZMod p) (K l)] [∀ l, Module.Finite (ZMod p) (K l)] (t : Finset J) (s : J → Finset ι)
    (φ : ∀ l, ι → K l ⊗[ZMod p] S.R) (x : J → S.R) (inv : ∀ l, ∃ ψ : ι → K l ⊗[ZMod p] S.R, ∑ i ∈ s l, ψ i * φ l i = 1 ⊗ₜ x l) (pos : 0 < ε) :
    ∃ g : ι → S.G, ∀ l ∈ t, NearUnit ((opRank L').mean μ) (1 - ‖S.op (x l)‖ + ε + ε) (∑ i ∈ s l, (S.symbol p j (g i)).baseChange (K l) (φ l i)) := by
  choose g₀ good using S.spread
  obtain ⟨g, h⟩ := sp.exists_row (F := ZMod p) (R := S.R) (G := S.G) (K := fun q : J × S.A => K q.1) (t ×ˢ S.b.range)
    (fun q => ⟨⟨fun g => ((S.π g).comp ((AddMonoidHom.mulRight q.2).comp S.Φ.toAddMonoidHom)).toZModLinearMap p, by ext1; simp⟩, fun _ _ => by ext1; simp⟩)
    (fun z g => (S.left z g).imp fun _ h _ _ => h _) (fun y g => (S.right (S.Φ y) g).imp fun _ h _ _ => by simp [h, mul_assoc])
    (s ·.1) (fun q => φ q.1) (x ·.1) (fun q => inv q.1) (fun q => g₀ (x q.1) q.2) pos
  refine ⟨g, fun l m => ?_⟩
  obtain ⟨v, unit, near⟩ := exists_unit_pi (K := K l) (A := fun _ => Op L) (S.b.range : Set S.A) fun a i => h (l, a) (Finset.mk_mem_product m i)
  let E : (S.A → Op L) →+* SimpleFunc Ω (Op L') := .mk' ⟨⟨fun f => S.b.map fun a => j (f a), by ext1; simp⟩, fun _ _ => by ext1; simp⟩ fun _ _ => by ext1; simp
  refine ⟨_, unit.map (ext (K l) ⟨E, RingHom.congr_fun (Subsingleton.elim (E.comp (algebraMap (ZMod p) _)) _)⟩), fun f => ?_⟩
  have i := integrable_step μ S.b fun a => ‖S.π (g₀ (x l) a) (S.Φ (x l) * a) - 1‖
  refine (integral_mono (integrable_step ..) (i.add (integrable_const ε)) fun ω => ?_).trans ?_
  · have := near (S.b ω) (by simp) f
    simp only [opRank_apply] at this ⊢
    rw [← hj] at this
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    have sum (y : ι → SimpleFunc Ω (Op L')) : (∑ i ∈ s l, y i) ω = ∑ i ∈ s l, y i ω :=
      map_sum (AddMonoidHom.mk' (fun y : SimpleFunc Ω (Op L') => y ω) fun _ _ => rfl) ..
    simp [coef_baseChange, coef_ext, sum]; rfl
  · rw [integral_add' i (integrable_const ε)]; simpa using good (x l)

end Stage

end RamanujanBound.Labels
