import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.FormImages
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a b : Y.Pt → Bop K} {s t u ε η : ℝ}

@[fun_prop] theorem bdd_gens {P ι : Type} [Finite ι] (M N : P → K.Mod ι) : Bdd fun y => gens (M y) (N y) :=
  .of_le (fun _ => gens_nonneg ..) fun y => gens_le_rk (M y) _

theorem ae_deep (h : Y.gauss.Vanishes (wt n t) s a) : ∀ᶠ y in Y.gauss.mean.ae, (a y).Deep s := by simpa [Bop.deep_iff] using h.ae

namespace NearUnit

theorem mono (h : NearUnit Y s η a) (l : s ≤ t := by linarith) (e : η ≤ ε := by linarith) : NearUnit Y t ε a :=
  ⟨integral_mono h.integral l, by linarith [h.le]⟩

theorem one : NearUnit Y 0 0 1 := ⟨Fits.one.integral, by simpa [Frames.List.depth] using (Y.gauss.depth_one zero_le_one).ge⟩

protected theorem perm (h : NearUnit Y t η a) (g : Equiv.Perm Site) : NearUnit Y t η (g • a) := ⟨h.integral.perm g, by simpa using h.le⟩

theorem mul (h : NearUnit Y s ε a) (k : NearUnit Y t η b) : NearUnit Y (s + t) (ε + η) (a * b) := by
  have : (Y.gauss.mean fun y => lenIn 0 1 (a y) + lenIn 0 1 (b y) - 1) ≤ Y.gauss.length 0 1 (a * b) := Y.gauss.mean.mono_ae <| by
    filter_upwards [ae_deep h.integral.vanishes, ae_deep k.integral.vanishes] with y p q
    have e {c : Bop K} (d : c.Deep 0) : lenIn 0 1 c = c.len 1 := FilledFibreForms.lenIn_eq (Bop.deep_iff.1 d) 1
    rw [e p, e q, Pi.mul_apply, e (p.mul q)]
    linarith [p.len_le_mul 1 (b y), q.colen zero_le_one]
  have p := h.le
  have q := k.le
  exact ⟨h.integral.mul k.integral (map_add ..).symm, by simp [Frames.List.length] at *; linarith⟩

end NearUnit

namespace Kernels

variable (𝒦 : Kernels Y) (𝒲 : Ultrafilter 𝒦.Cell) (w : Weight Y.Pt)

@[fun_prop] theorem bdd_ρ (ψ s t S a) : Bdd fun y => 𝒦.ρ ψ y s t S a := bdd_gens ..

@[fun_prop] theorem bdd_rank (ψ s t) (a : Y.Pt → _) : Bdd fun y => 𝒦.rank ψ y s t (a y) := .exc ..

def Kills (τ s t : ℝ) : Prop :=
  ∀ η > 0, ∀ S ≥ 0, ∃ a, NearUnit Y (t - s) η a ∧ Off Y.sites a ∧ ∀ᶠ ψ in 𝒲, w (𝒦.ρ ψ · s t S a) ≤ τ * 𝒦.ν ψ

variable {𝒦 𝒲}

theorem exists_share (le : ↑𝒲 ≤ 𝒦.thin) (p : 0 < u) (st : s < t) (tu : t ≤ u) (e : 0 < ε) :
    ∃ τ, ∃ x ∈ Set.Ioc s t, 𝒦.Kills 𝒲 w τ x u ∧ ∃ z ∈ Set.Ioo s x, ¬𝒦.Kills 𝒲 w (τ - ε) z u := by
  by_contra! h
  have k (j : ℕ) : ∃ x ∈ Set.Ioc s t, 𝒦.Kills 𝒲 w (w.mass - j * ε) x u := by
    induction j with
    | zero =>
      refine ⟨t, ⟨st, le_rfl⟩, fun η _ S _ => ⟨1, NearUnit.one.mono, .one, ?_⟩⟩
      refine le ((𝒦.exc_le p).mono fun ψ l => (w.le_mass_mul (f := (𝒦.ρ ψ · t u S 1)) fun y => le_trans ?_ (l y)).trans (by simp))
      exact (gens_mono (Fits.one.im_le t u) (le_sup_right (b := sub (𝒦.Z y ψ u)))).trans (by simpa using Pure.generators_le_excess₂ (Λ Y u) _)
    | succ j ih =>
      obtain ⟨x, m, k⟩ := ih
      obtain ⟨z, l⟩ := exists_between m.1
      exact ⟨z, ⟨l.1, l.2.le.trans m.2⟩, by simpa [add_mul, sub_sub] using h _ x m k z l⟩
  obtain ⟨j, l⟩ := exists_lt_nsmul e w.mass
  obtain ⟨x, -, k⟩ := k j
  obtain ⟨a, -, -, k⟩ := k 1 one_pos 0 le_rfl
  obtain ⟨ψ, k, p⟩ := (k.and (le 𝒦.pos)).exists
  exact (mul_neg_of_neg_of_pos (by simpa using l) p).not_ge ((w.nonneg fun _ => gens_nonneg ..).trans k)

end Kernels

end SteinbergForms.Tame
