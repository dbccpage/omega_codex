import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Defs
import Gln.GaussianModel.MaassForms.Variety.Order.Main

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology

theorem Sys.preHull_mul_submodular {Ω : Lin} [Tensor Ω] {k : SubField Ω} {K R R' : Ω.Sub Unit} {Λ : ℝ} (l : 0 ≤ Λ) (h : R' ≤ K ⊓ R) (A) (M : Sys Ω) :
    (sys (K ⊔ R) A * M).raw k Λ + (sys R' A * M).raw k Λ ≤ (sys K A * M).raw k Λ + (sys R A * M).raw k Λ := by
  grw [Sys.unnormalizedHull_mul_mono l h (le_refl A) M]
  obtain ⟨P, B, S, c, r, a, -, p, b, rfl⟩ := M.exists_apart₄ K R A A
  simp only [sys_mul c a p b, sys_mul r a p b, sys_mul (Class.sup _ c r) a p b, sys_mul (Class.inf _ c r) a p b, Sys.raw_sys_eq_unnormalisedHull]
  simpa only [sup_idem, inf_idem, (On.indep_compl c p).sup_inf (On.indep_compl r p), inf_inf_distrib_right K R P] using
    unnormalisedHull_submodular (k := k) l (K ⊓ P) (A ⊔ B) (R ⊓ P) (A ⊔ B)

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {N A K R R' V B : ∀ n, (Ω n).Sub Unit} {σ ρ ρ' : ℝ}

theorem Over.isSubsystem (x : 𝓕.Over fun n => sys (N n) (A n)) : 𝓕.IsSubsystem N A N 1 :=
  have o := Eventually.mono x fun _ => Sys.over_sys.1
  ⟨o.mono fun _ h => h.1, .of_forall fun _ => le_rfl, tendsto_const_nhds.congr' (o.mono fun _ h => (div_self h.2.2.ne').symm)⟩

theorem exists_isSubsystem (c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (K n)) (l : ∀ᶠ n in 𝓕.𝒰, K n ≤ N n) (A) : ∃ σ, 𝓕.IsSubsystem N A K σ :=
  ⟨_, c, l, 𝓕.tendsto_lim (a := 0) (b := 1) (l.mono fun _ l =>
    ⟨div_nonneg (exc_nonneg ..) (exc_nonneg ..), div_le_one_of_le₀ (excess_mono₃ l le_rfl) (exc_nonneg ..)⟩)⟩

namespace IsSubsystem
variable (h : 𝓕.IsSubsystem N A K σ)
include h

theorem nonneg : 0 ≤ σ := ge_of_tendsto' h.share fun _ => div_nonneg (exc_nonneg ..) (exc_nonneg ..)

theorem le_one : σ ≤ 1 := le_of_tendsto h.share (h.le.mono fun _ l => div_le_one_of_le₀ (excess_mono₃ l le_rfl) (exc_nonneg ..))

theorem share_le (r : 𝓕.IsSubsystem N A R ρ) (l : ∀ᶠ n in 𝓕.𝒰, K n ≤ R n) : σ ≤ ρ :=
  le_of_tendsto_of_tendsto h.share r.share (l.mono fun _ l => div_le_div_of_nonneg_right (excess_mono₃ l le_rfl) (exc_nonneg ..))

theorem rational (x : 𝓕.Rational fun n => sys (N n) (A n)) (p : 0 < σ) : 𝓕.Rational fun n => sys (K n) (A n) :=
  (x.pieces (h.const.and h.le) h.share).1 p

theorem mul (r : 𝓕.IsSubsystem V B R ρ)
    (o : ∀ᶠ n in 𝓕.𝒰, ∃ S, (On S (N n) ∧ On S (A n) ∧ On S (K n)) ∧ On Sᶜ (V n) ∧ On Sᶜ (B n) ∧ On Sᶜ (R n)) :
    𝓕.IsSubsystem (N ⊓ V) (A ⊔ B) (K ⊓ R) (σ * ρ) :=
  ⟨(h.const.and r.const).mono fun n h => (𝓕.const n).inf h.1 h.2, (h.le.and r.le).mono fun _ h => inf_le_inf h.1 h.2,
    (h.share.mul r.share).congr' (o.mono fun n ⟨S, ⟨a, b, c⟩, d, e, f⟩ => by
      simp only [Pi.inf_apply, Pi.sup_apply, excess_inf_sup_of_on_compl₂ a b d e, excess_inf_sup_of_on_compl₂ c b f e, div_mul_div_comm])⟩

end IsSubsystem

theorem IsSubsystem.mono (h : 𝓕.IsSubsystem N A K 1) (c : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (R n)) (lo : ∀ᶠ n in 𝓕.𝒰, K n ≤ R n) (hi : ∀ᶠ n in 𝓕.𝒰, R n ≤ N n) :
    𝓕.IsSubsystem N A R 1 := by
  obtain ⟨σ, r⟩ := exists_isSubsystem c hi A
  rwa [r.le_one.antisymm (h.share_le r lo)] at r

theorem IsSubsystem.sup (h : 𝓕.IsSubsystem N A K 1) (r : 𝓕.IsSubsystem N A R σ) : 𝓕.IsSubsystem N A (K ⊔ R) 1 :=
  h.mono ((h.const.and r.const).mono fun _ h => Class.sup _ h.1 h.2) (.of_forall fun _ => le_sup_left) ((h.le.and r.le).mono fun _ h => sup_le h.1 h.2)

variable [∀ n, Complete (Ω n)]

theorem IsSubsystem.incl (h : 𝓕.IsSubsystem N A K 1) (x : 𝓕.Over fun n => sys (N n) (A n)) :
    𝓕.Incl (fun n => sys (K n) (A n)) fun n => sys (N n) (A n) := incl_sys h.le x (by simp) h.share

variable (x : 𝓕.Rational fun n => sys (N n) (A n))
include x

theorem Rational.cls_submodular (k : 𝓕.IsSubsystem N A K σ) (r : 𝓕.IsSubsystem N A R ρ) (r' : 𝓕.IsSubsystem N A R' ρ')
    (s : 𝓕.IsSubsystem N A (K ⊔ R) (σ + ρ - ρ')) (l : ∀ᶠ n in 𝓕.𝒰, R' n ≤ K n ⊓ R n) :
    (σ + ρ - ρ') • 𝓕.cls (fun n => sys (K n ⊔ R n) (A n)) + ρ' • 𝓕.cls (fun n => sys (R' n) (A n)) ≤
      σ • 𝓕.cls (fun n => sys (K n) (A n)) + ρ • 𝓕.cls fun n => sys (R n) (A n) := by
  let C := ![K, R, K ⊔ R, R']
  let w := ![σ, ρ, σ + ρ - ρ', ρ']
  let e : Fin 4 → ℝ := ![1, 1, -1, -1]
  have c (j) : 𝓕.IsSubsystem N A (C j) (w j) := by fin_cases j; exacts [k, r, s, r']
  have all := eventually_all.2 fun j => (c j).const
  have := sum_cls_nonneg (𝓕 := 𝓕) (X := fun j n => sys (C j n) (A n)) (q := fun j => e j * w j) (by simp [Fin.sum_univ_four, e, w])
    (fun j h => (c j).rational x ((c j).nonneg.lt_of_ne' (right_ne_zero_of_mul h))) (fun j => (c j).share.const_mul (e j)) (by
      filter_upwards [all, l] with n c l M m Λ p
      have f (j) : e j * (exc (C j n) (A n) / exc (N n) (A n)) * (sys (C j n) (A n) * M).hull (𝓕.const n) Λ =
          e j * (sys (C j n) (A n) * M).raw (𝓕.const n) Λ / M.rank / exc (N n) (A n) := by
        rw [mul_div_assoc (e j) _ M.rank, ← Sys.excess_mul_hull_mul (c j) m p]; ring
      simp only [f, ← Finset.sum_div]
      refine div_nonneg (div_nonneg ?_ m.pos.le) (exc_nonneg ..)
      simp [Fin.sum_univ_four, e, C]
      linarith [Sys.preHull_mul_submodular (k := 𝓕.const n) p l (A n) M]) (all.mono fun n h j => Sys.source_mem_sys.2 (h j))
  simp only [Fin.sum_univ_four, e, w, C, Matrix.cons_val, Pi.sup_apply] at this
  exact sub_nonneg.1 (this.trans_eq (by module))

theorem Rational.cls_sup_le (k : 𝓕.IsSubsystem N A K 1) (r : 𝓕.IsSubsystem N A R σ) (r' : 𝓕.IsSubsystem N A R' σ) (l : ∀ᶠ n in 𝓕.𝒰, R' n ≤ K n ⊓ R n) :
    𝓕.cls (fun n => sys (K n ⊔ R n) (A n)) + σ • 𝓕.cls (fun n => sys (R' n) (A n)) ≤
      𝓕.cls (fun n => sys (K n) (A n)) + σ • 𝓕.cls fun n => sys (R n) (A n) := by
  simpa using x.cls_submodular k r r' (by simpa using k.sup r) l

theorem Rational.cls_sup_add_inf (k : 𝓕.IsSubsystem N A K 1) (r : 𝓕.IsSubsystem N A R 1) (i : 𝓕.IsSubsystem N A (K ⊓ R) 1) :
    𝓕.cls (fun n => sys (K n ⊔ R n) (A n)) + 𝓕.cls (fun n => sys (K n ⊓ R n) (A n)) ≤
      𝓕.cls (fun n => sys (K n) (A n)) + 𝓕.cls fun n => sys (R n) (A n) := by
  simpa using x.cls_sup_le k r i (.of_forall fun _ => le_rfl)

end Varieties
end Maass
