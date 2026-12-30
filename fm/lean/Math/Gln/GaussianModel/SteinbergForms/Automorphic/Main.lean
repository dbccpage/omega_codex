import Gln.GaussianModel.SteinbergForms.Automorphic.VirtualCharacter
import Gln.GaussianModel.SteinbergForms.Automorphic.RiemannHypothesis

namespace SteinbergForms.Analysis
open Filter Finset GaussianFoundations LanglandsGroupTheory SteinbergForms.Statement
open GaussianFoundations.Ideles (Place pnorm)

def Geometry : Prop := ∀ ⦃n : ℕ⦄ ⦃F D : Type⦄ [Field F] [NumberField F] [DivisionRing D] [Algebra F D] ⦃f : Eigenform n F D⦄,
  Admissible n F D → f.IsSteinberg → f.Ramanujan → Coefficient fun v => ∑ i, f.α v i

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] {L : Lin} [World L] [large : Integers.Large L]
  {Θ : Integers.Theta L} {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] {n : ℕ} {f : Eigenform n F D} {α : Place F → Multiset ℂ}

theorem represents_charAt (h : Equipped L) (χ) : Represents Θ fun v : Place F => {SteinbergRankThree.Statement.charAt v χ} :=
  have ⟨O, copy⟩ := h.exists_origin large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ _)
    (represents_character (hasClassFields_ground O.codes (Classical.arbitrary _)) ⟨χ, rfl⟩))).represents h.hard Θ

theorem represents_one (h : Equipped L) : Represents Θ fun _ : Place F => {1} := by simpa using represents_charAt (Θ := Θ) (F := F) h 1

namespace Geometry
variable [HasStandard] (geometry : Geometry)
include geometry

theorem exists_virtual {Z : GaussianFoundations.Flow} {G : Subgroup Z} {W : Automorphic.Weil F G} (h : Equipped L) (k : Carries Θ W) (a : Admissible n F D) (st : f.IsSteinberg)
    (r : f.Ramanujan) : ∃ φ ∈ SteinbergRankThree.Analysis.Image.charSpan G, ∀ᶠ v in cofinite, ∀ k > 0, ∑ i, f.α v i ^ k = φ (W.Fr v ^ (k : ℕ)) :=
  have ⟨_, le, unit⟩ := ((eventually_ge_atTop f.S).and (eventually_outside r)).exists
  Analysis.exists_virtual h k (geometry a st r) (HasStandard.out f a st le unit) unit

variable (Θ) in
theorem virtual (h : Equipped L) (t : SteinbergForms.Statement.IsTensor α) : Virtual Θ α := by
  induction t with
  | @form n D _ _ f a st r =>
    obtain ⟨_, _, W, k⟩ := hasWeil F Θ h
    obtain ⟨φ, m, e⟩ := geometry.exists_virtual h k a st r
    refine ⟨represents_one h, ⟨n, r.mono (by simp [Eigenform.satake])⟩, (Virtual.of_represents (represents_one h) (represents_one h)).congr_mem
      (g := fun v k => φ (W.Fr v ^ (k : ℕ))) ?_ (e.mono fun v e => funext fun k => (e k k.pos).symm.trans (by simp [sums, Forms.powerSum, Eigenform.satake, -Fin.univ_val_map]))⟩
    refine Submodule.span_induction (p := fun φ _ => (fun v (k : ℕ+) => φ (W.Fr v ^ (k : ℕ))) ∈ Algebra.adjoin ℂ (covers F Θ)) ?_ (Subalgebra.zero_mem _)
      (fun _ _ _ _ => Subalgebra.add_mem _) (fun c _ _ m => Subalgebra.smul_mem _ m c) m
    rintro φ ⟨d, c⟩
    exact Algebra.subset_adjoin ((k.represents c).imp fun _ => .imp_right fun e => .of_forall fun v => funext fun k => e v k)
  | character χ => exact .of_represents (represents_one h) (represents_charAt h χ)
  | tensor _ _ a b => exact a.tensor b
  | symmetric m _ a => exact (a.powers m).2
  | exterior m _ a => exact (a.powers m).1
  | sum _ _ a b => exact a.add b
  | dual _ a => exact a.dual

theorem virtualCovers : VirtualCovers := fun _ _ _ Θ h _ _ _ _ t => (geometry.virtual Θ h t).isVirtual

theorem tensors (t : SteinbergForms.Statement.IsTensor α) : LogRiemann α := have ⟨_, _, _, ⟨Θ⟩, h⟩ := exists_equipped; (geometry.virtual Θ h t).logRiemann

theorem riemann (a : Admissible n F D) (st : f.IsSteinberg) (r : f.Ramanujan) : f.Riemann := fun χ => by
  filter_upwards [(geometry.tensors (.tensor (.character χ) (.form a st r))).zeros, eventually_ge_atTop f.S, eventually_outside r] with S zeros le unit
  obtain ⟨L, d, σ, e⟩ := (HasStandard.out f a st le unit).entire χ
  have (z : ℂ) (s) : LanglandsGroupTheory.Statement.tensor {z} s = s.map (z * ·) := by simp [LanglandsGroupTheory.Statement.tensor, SProd.sprod, Multiset.product]
  simp only [this, Eigenform.satake, Multiset.map_map] at zeros
  exact ⟨L, d, zeros L σ d.differentiableOn e⟩

theorem claims (ramanujan : ∀ n, RamanujanBound.Statement.Ramanujan n) : Claims :=
  ⟨geometry.riemann, geometry.tensors, fun ⟨φ, c, e⟩ => e.mono fun v => ramanujan _ _ v φ _ c⟩

end Geometry
end SteinbergForms.Analysis
