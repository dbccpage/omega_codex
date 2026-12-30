import Gln.GaussianModel.RankTwo.FatPointMass.Hamming
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section
namespace RankTwoForms.Mass.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset Filter Topology

variable {Ω : Lin} [Tensor Ω] {S T : Set Site} {Z A : Ω.Sub Unit} {g : ℕ → Perm Site} {σ β : ℝ} (c : Copies S T g) (z : On T Z) (a : On T A)
include c z a

theorem excess_atLeast_eq_binTail (e : exc Z A = σ * (1 - rk A)) (s : Finset ℕ) (r) :
    exc (atLeast s (fun i => perm (g i) Z) r) (s.sup fun i => perm (g i) A) = binTail σ #s r * (1 - rk A) ^ #s := by
  induction s using Finset.induction generalizing r with
  | empty => cases r <;> simp
  | insert i s n h =>
    have off {X : Ω.Sub Unit} (x : On T X) (j) (m : j ∈ s) : On (g i '' T)ᶜ (perm (g j) X) := On.compl (On.image x _) (c.pairwise fun e => n (e ▸ m))
    have J (r) : On (g i '' T)ᶜ (atLeast s (fun i => perm (g i) Z) r) := Class.atLeast _ (off z)
    have B : On (g i '' T)ᶜ (s.sup fun i => perm (g i) A) := Class.finsetSup _ (off a)
    have all (r) := excess_inf_sup_of_on_compl₂ (Class.top _) (On.image a (g i)) (J r) B
    simp only [top_inf_eq, h, show exc ⊤ (perm (g i) A) = 1 - rk A by simp [exc]] at all
    rw [sup_insert, card_insert_of_notMem n]
    obtain _ | r := r
    · simpa [pow_succ'] using all 0
    rw [atLeast_insert_indep n fun j m => (On.indep_compl (On.image z _) (off z j m)).symm, sup_comm, Hulls.excess_sup_eq_add₅, all, inf_comm, sup_assoc,
      excess_inf_sup_of_on_compl₂ (On.image z _) (On.image a _) (J _) (Class.sup _ B (J _)), Hulls.exc_sup_eq_sub_of_le (atLeast_antitone _ _ r.le_succ), h, h, (perm _).excess_hom_eq, e,
      binTail_succ]
    ring

theorem tendsto_share (r : rk A < 1) (p : 0 ≤ β) (l : β * (1 - rk A) < exc Z A) : Tendsto (fun n : ℕ =>
    exc (atLeast (range n) (fun i => perm (g i) Z) ⌈β * n⌉₊) ((range n).sup fun i => perm (g i) A) / (1 - rk ((range n).sup fun i => perm (g i) A)))
      atTop (𝓝 1) := by
  have q := sub_pos.2 r
  have h := excess_atLeast_eq_binTail c z a (div_mul_cancel₀ _ q.ne').symm
  have top (X : Ω.Sub Unit) : 1 - rk X = exc ⊤ X := by simp [exc]
  refine (tendsto_binTail_one (div_nonneg (exc_nonneg ..) q.le) (div_le_one_of_le₀ (sub_le_sub_right (rk_le_one _) _) q.le) ((lt_div_iff₀ q).2 l)
    (k := fun n => ⌈β * n⌉₊) (.of_forall fun n => (Nat.ceil_lt_add_one (by positivity)).le)).congr fun n => ?_
  have := h (range n) 0
  rw [atLeast_zero, ← top] at this
  simp [h, this, q.ne']

end RankTwoForms.Mass.Volumes
