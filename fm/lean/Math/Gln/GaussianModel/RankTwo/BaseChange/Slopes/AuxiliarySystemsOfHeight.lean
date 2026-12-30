import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Castelnuovo

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) (x : ℝ)

structure IsFrame (l : Filter (Pad Ω)) : Prop where
  mem : ∀ᶠ P in l, F P.A
  off {R : Set Site} : R.Countable → ∀ᶠ P in l, On Rᶜ P.A
  even {η} : 0 < η → ∀ᶠ P in l, IsEven ⊤ (h.emb P.A) x η η
  full {η} : 0 < η → ∀ᶠ P in l, x - η ≤ P.cost k x (⊥ : Ω.Sub Unit)
  bound {Y : Ω.Sub Unit} {ν γ} : F Y → 0 < ν → 0 < γ → γ < 1 → ∀ᶠ P in l, CastelnuovoBound h ⊤ (Y ⊔ P.A) P.κ ν γ

def good : Filter (Pad Ω) := sSup {l | IsFrame h x l}

theorem isFrame : IsFrame h x (good h x) :=
  ⟨eventually_sSup.2 fun _ l => l.mem, fun c => eventually_sSup.2 fun _ l => l.off c, fun e => eventually_sSup.2 fun _ l => l.even e,
    fun e => eventually_sSup.2 fun _ l => l.full e, fun a b c d => eventually_sSup.2 fun _ l => l.bound a b c d⟩

theorem good_indep (Y : Ω.Sub Unit) : ∀ᶠ P in good h x, Indep Y P.A :=
  (exists_on Y).elim fun _ o => ((isFrame h x).off o.1).mono fun _ => On.indep_compl o.2

theorem good_indep_emb (M : h.L.Sub Unit) : ∀ᶠ P in good h x, Indep M (h.emb P.A) := by
  obtain ⟨R, c, o⟩ := exists_on M
  filter_upwards [(isFrame h x).off c, (isFrame h x).mem] with P p a using On.indep_compl o (h.on a p)

theorem even_top {A : Ω.Sub Unit} {D t η} (a : F A) : h.Even (sys ⊤ A) D t η ↔ IsEven ⊤ (h.emb A) D t η := by rw [h.even_sys k.top a, h.emb.map_top]

@[simp] theorem excess_top_unit (A : Ω.Sub Unit) : exc ⊤ A = 1 - rk A := by simp [exc]

end RankTwoForms.Slopes
