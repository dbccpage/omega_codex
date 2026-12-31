import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Frame
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U U₁ U₂ I ι : Type} [Finite ι]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule c.spectrum U']
  {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : Stages c U I} {𝒰 : Ultrafilter I}

@[reducible] def rearrange (W : Stages c U I) (s : ShiftEquivariantMap U' U) : Stages c U' I :=
  { W with stage n := { W n with piece j := { W n j with probe := (W n j).probe.comp s, form := Form.comap s (W n j).form, subq x := (W n j).subq (s x) } } }

def Prod.rearrange {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {f₁ f₂} (p : W.Prod W₁ W₂ f₁ f₂) (s : ShiftEquivariantMap U' U) :
    (W.rearrange s).Prod W₁ W₂ (f₁.comp s) (f₂.comp s) :=
  { p with piece n j := { p.piece n j with probe x := (p.piece n j).probe (s x), form x := (p.piece n j).form (s x) } }

def Limit.rearrange (Λ : W.Limit 𝒰 k K) (s : ShiftEquivariantMap U' U) : (W.rearrange s).Limit 𝒰 k K :=
  { Λ with
    has h := ⟨fun n j => { h.has.1 n j with }, h.has.2⟩
    exists_lim h := Λ.exists_lim ⟨fun n j => { h.1 n j with }, h.2⟩ }

theorem Limit.Gives.rearrange [FiniteDimensional ℝ U] [FiniteDimensional ℝ U'] {Λ : W.Limit 𝒰 k K} {F} (G : Λ.Gives F) {s : ShiftEquivariantMap U' U}
    (onto : Function.Surjective s) : (Λ.rearrange s).Gives (F.comap s) := by
  have fin {ι : Type} [Finite ι] {X : W.Family ι} (h : (W.rearrange s).Fin X) : W.Fin X :=
    ⟨⟨fun n j => { h.has n j with }, h.on⟩, fun n j => onto.forall.2 (h.fin n j)⟩
  refine ⟨⟨G.1.size, fun q p => ?_⟩, fun t f => G.ht_le t (fin f), fun Y => ?_, fun t' t f' f => G.tendsto_h0 t' t (fin f') (fin f)⟩
  · obtain ⟨r, d, l⟩ := Product.exists_small p s one_pos
    exact (G.1.defect r d).mono fun n h x => (h (s x)).trans ((l x).trans_eq (one_mul _))
  · obtain ⟨X, t, f, b⟩ := G.exists_best Y
    refine ⟨X, t, ⟨(Λ.rearrange s).has t, fun n j v => f.fin n j (s v)⟩, fun q p => ?_⟩
    obtain ⟨r, d, l⟩ := Product.exists_small p s one_pos
    obtain ⟨u, b⟩ := b r d
    simp only [one_mul] at l
    exact ⟨|u|, b.mono fun n h x m => (f.price_stageDegreeExcess_antitone n (s x) (mul_le_mul (le_abs_self u) (l x) (d.nonneg _) (abs_nonneg u))).trans ((h (s x) m).trans (l x))⟩

end GaussianFoundations.Points.Construction.Flat.Stages
