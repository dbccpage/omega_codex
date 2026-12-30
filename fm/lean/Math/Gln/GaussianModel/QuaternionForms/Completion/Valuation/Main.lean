import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Germ
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Equidistribution

namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set MeasureTheory Translations Orders
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {o : α.Place} {Γ : Ideals α} {Ω V : Set (RankType (Entire L))}

theorem Chart.exists_germ (T : Chart Γ κ Ω) (h : o.orbit ⊆ Ω) : ∃ A : o.Germ, A.Normal Γ := by
  obtain ⟨e⟩ := T.nonempty_parts
  obtain ⟨S⟩ := nonempty_spread e
  obtain ⟨y, car, cen⟩ := S.exists_centre h
  obtain ⟨c, p, n⟩ := car.exists_normal h
  obtain ⟨A, e⟩ := (cen.scale p).exists_germ fun _ => (cen.scale p).tr_eq n
  exact ⟨A, fun P => (len_of Γ A P).trans (e ▸ n P)⟩

theorem Chart.order_eq (T : Chart Γ κ Ω) (e : T.Parts) (h : o.orbit ⊆ Ω) {A : o.Germ} (n : A.Normal Γ) {w} (c : IsCut o.D w)
    {a : Entire L} (p : a ⫫ T.act) (m : MeasurableSet V) (s : V ⊆ o.orbit) :
    e.order a V = ∫⁻ σ in {σ | α.tp σ o.z.tp ∈ V}, .ofReal (expo σ)⁻¹ * len (A.ι (α σ a)) ∂w.measure := by
  obtain ⟨S⟩ := nonempty_spread e
  obtain ⟨y, car, cen⟩ := S.exists_centre h
  obtain ⟨r, q, k⟩ := car.exists_normal h
  obtain ⟨B, e⟩ := (cen.scale q).exists_germ fun _ => (cen.scale q).tr_eq k
  obtain ⟨t, u, f⟩ := exists_pt_eq B A
  rw [e] at f
  rw [S.order p m, Spread.Carries.lintegral_len (y := A.y.hom.pt) (f ▸ (car.scale q).scale u) h (f ▸ (cen.scale q).scale u)
    (fun P => (len_of Γ A P).symm.trans (n P)) c a m s]
  simp [preimage]

end QuaternionForms.Global
