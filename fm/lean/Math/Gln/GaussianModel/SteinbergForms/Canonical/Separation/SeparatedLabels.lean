import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SingleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.TwinSeparation
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.RationalUnits
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.WidthPullback
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.Main

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology SteinbergForms.Filling PairedFactors
open Cover (Framed)

namespace Labels
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {P Γ ι : Type} [Finite ι] [Group Γ] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {T : Y.Toric Γ} {G : DimGroup}
  [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} (dim : G.m + 1 = n)

theorem isFun {A : Y.Pt → K.Sub ι} (h : (exprs V pt).Mem A) (F : Framed Y V pt) : (Framed.target Y V pt dim).IsFun A := by
  obtain ⟨κ, _, B, R, rfl⟩ := h
  refine FunctionFieldWithConstants.Mem.isFun (.closure ?_ _)
  refine ⟨κ, ‹_›, fun k => ⟨B k, ?_⟩, R, rfl⟩
  obtain ⟨N, ψ, f, e⟩ := (B k).2
  exact ⟨Framed.stalk N, ψ, ⟨⟨N, ⟨V.subset_full f.mem, F.algebraic f.mem⟩, rfl⟩, f.small, f.wide⟩, e⟩

variable (Y V pt) in
def HasLines : Prop := ∃ (F : Framed Y V pt) (σ : Scales), (∀ w, F.width (Filling.Divisor.deg (σ.div (n := n) w)) = w) ∧ Wide (Framed.target Y V pt dim) σ.div

end Labels

section
open Cover Frac GaussianFoundations.Laurent
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Q : Subring (Frac Y 𝒰)}

theorem Labels.exists_unit (rat : ∀ x ∈ Q, IsUnit x → x⁻¹ ∈ Q) {e : Fin 2 → Fin n → ℝ} (h : ∀ {D} {e : Bool → Fin 2 → Fin n → ℝ}, 0 ≤ e →
    (∀ j k, ∑ i, e j k i = Filling.Divisor.deg D k) → HasMonomials Q D (monomial <| e ·)) (d : ∀ k, ∑ i, e k i = 0) :
    ∃ z ∈ S Y 𝒰 (monomial e), IsGauss z ∧ ∃ t ∈ Q, Tiny (t - z) := by
  have eq (k) : ∑ i, e⁻ k i = ∑ i, e⁺ k i := (sub_eq_zero.1 (by rw [← Finset.sum_sub_distrib, ← d k]; simp)).symm
  obtain ⟨q, u, k⟩ := @h (monomial e⁺) (cond · e⁺ e⁻) (Bool.rec (negPart_nonneg e) (posPart_nonneg e)) (by rintro (_ | _) k <;> rw [deg_monomial]; exacts [eq k, rfl])
  obtain ⟨⟨s, rs, -, x, mx, gx, a⟩, t, rt, -, y, my, gy, b⟩ := And.intro (k true) (k false)
  have g := a.hasVal gx
  have us := u.mul_left_iff.1 g.unit
  refine ⟨_, mul_S (inv_S mx gx.unit (by simp)) my (by simp [← map_sub]), (gx.inv (q := 0)).mul gy, _, mul_mem (rat s rs us) rt, ?_⟩
  have := ((a.symm.left g.above_inv).right (gx.above_inv.mul gy.above le_rfl))
  rw [mul_assoc, mul_inv_left gx.unit, inv_mul g.unit, one_mul] at this
  simpa only [inv_mul_rev u us, mul_assoc, inv_mul_left u] using (b.left g.above_inv).trans this

end

theorem _root_.SteinbergForms.Cover.Points.Twin.symm [SteinbergForms.Base] {B : Type} [DivisionRing B] [Algebra F B] [SteinbergForms.Cyclic B] {p : ℕ} [Fact p.Prime] {P : SplitPrime B p} {z w}
    (h : Cover.Points.Twin P z w) : Cover.Points.Twin P w z := by
  obtain ⟨δ, c, a, b, norm, e⟩ := h
  refine ⟨δ⁻¹, fun L _ t => Split.central_iff.2 fun u => by simpa [mul_assoc] using (Split.central_iff.1 (c L t) u).inv_left, a⁻¹, b⁻¹, by simp [norm], ?_⟩
  have u := Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 (e ▸ Units.isUnit _))
  refine .trans (congrArg Units.val (by simp [mul_assoc])) (Units.inv_eq_of_mul_eq_one_right ((congrArg (· * _) e).trans ?_))
  rw [Cover.Points.levi, Cover.Points.levi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1 with i
  have := (u i).ne_zero
  cases i using Fin.cases <;> exact mul_inv_cancel₀ this

section
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Φ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Γ] {E Fn K : Lin} [Tensor E] [Complete E] [Tensor Fn]
  [Complete Fn] [Tensor K] [ValuedField K] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} {Y : Fibre n K} {T : Y.Toric Γ} {j : SitedFieldEmbedding E K} (φ : Cover.ToModel T 𝓜 j) (τ : 𝓕.Point j)

abbrev Labels.funs := exprs (𝓜.variety τ) (φ.mapped τ).pt

abbrev Labels.Lined (dim : G.m + 1 = n) := HasLines Y (𝓜.variety τ) (φ.mapped τ).pt dim

variable {φ τ} in
theorem Labels.Lined.separates [𝓜.S.Generating] [𝓜.S.Smooth] {dim A k} (h : Lined φ τ dim) (erg : T.Ergodic) (flags : T.Flags)
    (dense : ∃ᶠ x in 𝓜.S.generic, ∃ g : G, g • 𝓜.v.pt = x) (ne : ∀ j, ¬(φ.mapped τ).Collapses j)
    (atom : ∀ F : Framed Y (𝓜.variety τ) (φ.mapped τ).pt, ∀ m > 0, ∃ g > 0, F.kernels.Atom g m)
    (labels : ∀ B ∈ [A, Aᶜ], Cover.Points.Recognised T B k (φ.pt · |>.emb) ∧ ∃ e b c, Cover.Points.IsLabel T B e b c) : (funs φ τ).Separates Y.gauss.mean A := by
  obtain ⟨F, σ, width, wide⟩ := h
  have : (𝓜.variety τ).Generating := (𝓜.like τ).generating
  have : (𝓜.variety τ).Smooth := (𝓜.like τ).smooth
  have : Unbounded (hyperfilter ℕ : Filter ℕ) := .of_tendsto ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left Nat.hyperfilter_le_atTop)
  have units := hasUnits (φ.mapped τ) (κ := ⊤) <| exists_unit ((φ.mapped τ).isRationals _ _).inv <|
    (φ.mapped τ).hasMonomials (k₀ := ValuedField.Data.const) (Variety.Var.exists_isForms _ Nat.hyperfilter_le_atTop).choose_spec rfl (𝓜.dense_inr τ τ dense)
      ⟨⟨Cover.Rational.split_top _, fun _ => trivial⟩, le_top, fun _ _ _ => trivial⟩ erg flags dim ne atom
  exact Labels.separates (untrapped F wide width (isFun dim · F) units) (j := τ.emb) (fun _ => ⟨(𝓜.field_var τ).ge (τ.emb.range_self _), by simp⟩) (atom F) labels

end

open Crossing.Fibres
open Cover.Points (leafLattice OfLabels Twin label)

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E']
  [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰}
  {𝓜 : 𝓕.Framed} {T : SteinbergForms.Legs.Tower C.N} {X : Base 𝓜₀ 𝓜 T} {q : Quot C} {S : O.Stretch} {𝒲 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲} {G : AtPrime T q 𝔊} {γ : C.Z}
  {z : (Full D)ˣ} {j : ℕ} {𝔪 : 𝔰.Marks} (A : FilledFibreOverMultiple X G γ z j 𝔪)

theorem FilledFibreOverMultiple.separates {J U} (tubular : Cover.Points.Tubular A.Y J) (atom : Filling.FilledFibreOverMultiple.HasAtom A.toModel)
    (lines : Labels.Lined A.toModel A.point rfl) (i : OfLabels (leafLattice G.c.𝔭) J (· ∈ U))
    (null : Cover.Points.haar G.c.𝔭 (frontier U) = 0) (twin : ∀ z w, Twin G.c.𝔭 z w → Cover.Points.flip w ∈ U → Cover.Points.flip z ∈ U) :
    (Labels.funs A.toModel A.point).Separates A.Y.gauss.mean (label A.Y J ⁻¹' U) := by
  have := X.smooth; have := X.generating
  have c := A.input.covering (k := ⊤) (.of_forall fun _ => A.isRational le_top le_top) (𝓜.moves G.c)
  refine lines.separates (k := ⊤) A.input.ergodic A.flags X.dense A.wide (atom _) ?_
  have key {U} (i : OfLabels _ J (· ∈ U)) (null twin) : _ ∧ ∃ e b c, Cover.Points.IsLabel A.Y.toric (label A.Y J ⁻¹' U) e b c :=
    ⟨c.recognised tubular i null twin, (tubular.exists_isLabel Cover.Points.spreads i null Set.countable_empty).imp fun _ h => ⟨_, _, h.2.2⟩⟩
  simp only [List.forall_mem_cons, emb_toModel]
  exact ⟨key i null twin, key (U := Uᶜ) (fun _ a _ b w => congrArg Not (i _ a _ b w)) (by simpa) fun z w t => mt (twin w z t.symm), by simp⟩

end SteinbergForms.Canonical
