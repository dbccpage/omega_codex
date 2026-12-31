import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Adic.SupportDisjointness

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H α : Type} [Leaf P] {g : Equiv.Perm Site}

theorem _root_.SteinbergRankThree.Spanned.perm_of_fixed {ι : σ → Type} [∀ i, Fintype (ι i)] {R : Chart ι} {Λ} {s : α → Bop K} (h : Spanned R Λ s)
    (f : ∀ x ∈ R.sites, g x = x) : Spanned R Λ fun a => g • s a := fun A q o l => by
  have e m : g • ordOp K R m = ordOp K R m := Bop.On.fixed (S := R.sites) (by sites) f
  simpa [Finset.smul_sum, e] using (Bop.norm_perm g _).trans_le (h A q o l)

namespace Jets

variable {J : Jets K P} (f : ∀ x ∈ J.chart.sites, g x = x) (s : J.Fun)

def Fun.shuffle : J.Fun := .mk (fun z => g • s z) fun R => (s.exists_bdd R).imp fun _ h => Spanned.perm_of_fixed h f

@[simp] theorem Fun.shuffle_apply (z) : s.shuffle f z = g • s z := rfl

theorem app_shuffle {A} (h : IsOper A) : J.app A (s.shuffle f) = (J.app A s).shuffle f := by
  refine DFunLike.coe_injective (Takes.app_eq ((takes_app h s).imp fun 𝕜 k R => (k R).imp fun t k => ?_) h)
  unfold Lies
  convert Spanned.perm_of_fixed k f using 1
  ext1 ⟨n, z⟩; fin_cases n <;> rfl

end Jets

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]

theorem Label.exists_shuffle {L : Label K P Γ H} {j : Cocycle σ P Γ} {s : L.Fun} (h : s ∈ L.sections j)
    (f : ∀ x ∈ L.sites ∪ L.chart.sites, g x = x) : ∃ s' ∈ L.sections j, ∀ z, s' z = g • s z := by
  have f' : ∀ x ∈ L.chart.sites, g x = x := fun x m => f x (.inr m)
  have o Z : L.only Z (s.shuffle f') = (L.only Z s).shuffle f' := by
    ext1; simp [Cuts.only_apply, (L.on_cut Z).fixed fun x m => f x (.inl m)]
  have p γ : L.push γ (s.shuffle f') = (L.push γ s).shuffle f' := by ext1; simp [push_apply, (L.on_move ..).fixed f]
  rw [mem_sections] at h
  refine ⟨s.shuffle f', mem_sections.2 ⟨by rw [o, h.1], fun γ => ?_⟩, fun _ => rfl⟩
  rw [o, ← h.2, act, Module.End.mul_apply, p]
  exact Jets.app_shuffle _ _ (j.isMult γ).isOper

end SteinbergRankThree.Lam
