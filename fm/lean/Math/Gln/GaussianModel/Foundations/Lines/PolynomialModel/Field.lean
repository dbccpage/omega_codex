import Gln.GaussianModel.Foundations.Lines.PolynomialModel.TensorPower
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Lines.Example
open Lin.Sub Filter Galois Nat
variable (K : Type) [Field K] {ι : Type} [Finite ι]

scoped instance instNeZeroNatFactorial (n : ℕ) : NeZero n ! := ⟨n.factorial_ne_zero⟩
scoped notation "𝒰" => hyperfilter ℕ

def field : Lin := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose

instance : Tensor (field K) := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose_spec.choose

def Λ : Ultra 𝒰 (fun n => lin K (Fin n !)) (field K) := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose_spec.choose_spec.choose

instance : (Λ K).Termwise := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose_spec.choose_spec.choose_spec
instance : Complete (field K) := (Λ K).complete

variable {K} in
theorem isPacking_lim {Φ : ∀ n, (lin K (Fin n !)).Sub (ι ⊕ Unit)} (h : ∀ᶠ n in 𝒰, IsPacking (Φ n)) : IsPacking ((Λ K).lim Φ) :=
  ⟨⟨(Λ K).lim fun n => packBase (Φ n), by simpa using (Λ K).lim_congr (h.mono fun _ h => h.packs.map_fst)⟩,
    by simpa using (Λ K).lim_congr (h.mono fun _ h => h.target), by simpa using (Λ K).lim_congr (h.mono fun _ h => h.functional),
    by simpa using (Λ K).lim_congr (h.mono fun _ h => h.injective)⟩

theorem rich : (⊤ : SubField (field K)).Rich := by
  refine ⟨fun ι _ _ => ?_, fun g R _ fix ι _ X _ ε pos => ?_⟩
  · have (n) (c : Nat.card ι ≤ n) : ∃ Φ : (lin K (Fin n !)).Sub (ι ⊕ Unit), IsPacking Φ := by
      obtain ⟨m, d⟩ := dvd_factorial card_pos c
      obtain ⟨r⟩ : Nonempty (Fin n ! ≃ ι × Fin m) := Finite.card_eq.1 (by simpa)
      exact exists_packing r
    choose! Φ h using this
    exact ⟨_, isPacking_lim (((eventually_ge_atTop _).mono h).filter_mono Nat.hyperfilter_le_atTop), trivial⟩
  · obtain ⟨X, rfl⟩ := (Λ K).surjective X
    choose A _ o using fun n => exists_on (X n)
    choose Θ a o b using fun n => exists_swap g _ (o n)
    refine ⟨(Λ K).lim Θ, trivial, (Λ K).on_lim trivial (.of_forall fun n => On.mono (o n) fun s m r => m.2 (fix s r)),
      isPacking_lim (.of_forall a), ?_⟩
    suffices turn ((Λ K).lim Θ) ((Λ K).lim X) = (Λ K).lim fun n => turn (Θ n) (X n) by simpa [this, b]
    simp [turn, pack, packAlong]

end GaussianFoundations.Lines.Example
