import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Defs

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Filter

variable [Datum] (σ : Scale) (ι : Type) [Fintype ι]

abbrev Width : Type := {w : ℝ // 0 < w}

abbrev Scalars : Type := Width → σ → (ι → G) → (ι → Hs) → Cl

abbrev piPolar : Polarisation (ι → Hs) (ι → Γ) := .pi fun _ => polarisation

theorem polar_eq : Line.polar (ι → G) (piPolar ι) = 2 • ∑ a, Line.canon a := by
  ext : 3 <;> simp [polarisation, ← Finset.prod_pow, ← pow_mul]

@[simp] theorem polar_mem_admissible : Line.polar _ (piPolar ι) ∈ admissible ι := polar_eq ι ▸ nsmul_mem (sum_mem fun a _ => canon_mem a) 2

def cox : Cox (admissible ι) (Scalars σ ι) where
  sec μ :=
    { carrier := {f | ∀ w : Width, IsSect 0 μ.1 w (f w)}
      zero_mem' _ := .zero
      add_mem' a b w := (a w).add (b w)
      neg_mem' a w := (a w).neg }
  one_mem _ := .one
  mul_mem a b w := add_zero (0 : PiLine ι) ▸ (a w).mul (b w)
  ϖ w i _ _ := ℓ ^ expo w i
  ϖ_mem w := (IsPower.of_pow (ν := 0) (μ := 0) Bundles.IsUnitFn.ell.1 (fun _ _ => rfl) (by simpa using inv_le_one_of_one_le₀ one_lt_ell.le)).1
  IsNet μ x := μ.1.Wide (piPolar ι) ∧ ∀ w : Width, IsNet μ.1 w (x · w)
  net_mem h c w := ((h.2 w).power c).1
  exists_net := ⟨⟨_, polar_mem_admissible ι⟩, fun μ => by
    have k := (Line.wide_polar (p := piPolar ι)).add_right μ.1
    choose n q h using k.exists_isNet σ
    exact ⟨n, fun c w => q w w.2 c, k, fun w => h w w.2⟩⟩
  generates {κ _ l n x} h := (eventually_ge_atTop (n + 1)).mono fun a le j s m => by
    classical
    obtain ⟨ν, k, e⟩ : ∃ ν : PiLine ι, ν.Wide (piPolar ι) ∧ (∑ i, a i • l i).1 = Fintype.card (Fin (n j)) • (l j).1 + ν := by
      obtain ⟨d, e⟩ : ∃ d, a j = n j + (d + 1) := Nat.exists_eq_add_of_lt (le j)
      exact ⟨_, ((h j).1.nsmul d.succ_ne_zero).add_right (∑ i ∈ .erase .univ j, a i • l i).1, by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), e, add_nsmul, add_assoc, Fintype.card_fin]; rfl⟩
    have e' : (∑ i, a i • l i + l j).1 = (Fintype.card (Fin (n j)) + 1) • (l j).1 + ν := by rw [AddSubmonoid.coe_add, e, succ_nsmul, add_right_comm]
    choose t p r using fun w : Width => ((h j).2 w).generate w.2 k (e' ▸ m w)
    refine ⟨fun c w => t w c, fun c w => e ▸ p w c, _, fun w => e' ▸ IsSect.trans (IsPower.of_pow (ν := 0) (μ := .const _ _ _ 1)
      Bundles.IsUnitFn.ell.2 (fun _ _ => rfl) (by simp)).1 (r w), ?_⟩
    ext w i g z; simp [mul_comm (t ..), mul_left_comm (ℓ ^ _ : Cl), NeZero.ne ℓ]

end SteinbergRankThree.Picard
