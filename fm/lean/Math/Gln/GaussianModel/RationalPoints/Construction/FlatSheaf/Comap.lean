import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
variable {Z : Flow} {S : Zeros.Spectrum Z} {k U U' ι : Type} [Field k] [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U]
  [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] [FiniteDimensional ℝ U'] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {f : ShiftEquivariantMap U' U} {x v : U'}
  {N : Submodule ℝ S.N} [IsProbeSpace N] {A : ℝ} {Y : K.Sub ι}

theorem form_comap_apply (h : W.Fin (f x) Y) : (W.comap f).form Y x = W.form Y (f x) := (form_eq (W := W.comap f) h).trans (W.form_eq h).symm

theorem bil_form_comap (h : W.Fin (f x) Y) (h' : W.Fin (f v) Y) (φ : S.N) :
    ((W.comap f).form Y).bil (Probe.mul x φ) v = (W.form Y).bil (Probe.mul (f x) φ) (f v) := by
  let V : Submodule ℝ U := ⟨⟨⟨{y | W.Fin y Y}, W.fin_add⟩, W.fin_zero Y⟩, fun t _ => W.fin_smul t⟩
  have : IsProbeSpace V := ⟨inferInstance, fun z _ => W.fin_shift z⟩
  have m : W.Fin (f (Probe.mul x φ)) Y := f.map_mul x φ ▸ IsProbeSpace.mul_mem (U := V) h φ
  rw [Form.bil_eq, Form.bil_eq, form_comap_apply m, form_comap_apply h', form_comap_apply ((W.comap f).fin_add m h'), map_add, f.map_mul]

variable (f) in
def Sections.comap (G : W.Sections (f x) N A) (onto : Function.Surjective f) : (W.comap f).Sections x N A where
  lin := G.lin
  sheaf := G.sheaf.comap ((f.comp .fst).prod .snd)
  Φ := G.Φ
  Γ := G.Γ
  T := G.T
  Λ := G.Λ
  pos := G.pos
  fin_Φ := G.fin_Φ
  h0_Φ := G.h0_Φ
  Γ_inf := G.Γ_inf
  Sections_scalarComap := G.Sections_scalarComap
  Γ_le_Φ := G.Γ_le_Φ
  Γ_le_Λ := G.Γ_le_Λ
  T_mono := G.T_mono
  fin_T _ := G.fin_T _
  neutral_T _ := G.neutral_T _
  rk_Ψ := G.rk_Ψ
  Ψ_eq := G.Ψ_eq
  fin_Γ φ Y := show G.sheaf.Fin (f 0, φ) _ by rw [map_zero]; exact G.fin_Γ φ Y
  neutral_Γ := G.neutral_Γ
  fin_Λ := G.fin_Λ
  rk_Λ := G.rk_Λ
  h0_layer := G.h0_layer
  descend := G.descend
  cut {_ _ _ _ Y' Y X v _ _ _} e n g d cl l l' b := by
    have k := G.cut (Y' := Y') (Y := Y) (X := X) ⟨onto.forall.2 e.fin, let ⟨μ, _, E', E, p, q, a, b, c, d, h⟩ := e.out
      ⟨μ, ‹_›, E', E, p, q, onto.forall.2 a, b, c, d, onto.forall.2 h⟩⟩ n g d cl l l' b
    simp only [form_comap_apply (W := W) (e.fin _).2.2, map_add, f.map_shift]; exact k
  ht_twist r s h := by rw [bil_form_comap s.fin h]; exact G.ht_twist r { s with } h
  ht_sup_twist r s' s := G.ht_sup_twist r { s' with } { s with }
  h1_twist r s := G.h1_twist r { s with }
  h0_twist r s' s := G.h0_twist r { s' with } { s with }

def AllSections.comap (G : W.AllSections (f x) N) (onto : Function.Surjective f) : (W.comap f).AllSections x N :=
  ⟨fun A p => (G.on A p).comap f onto, G.ht_eq⟩

end GaussianFoundations.Points.Construction.FlatSheaf
