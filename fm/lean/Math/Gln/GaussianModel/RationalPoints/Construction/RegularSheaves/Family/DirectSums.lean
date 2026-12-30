import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Defs
import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.Points.Construction.Fam
open Finset Filter Topology Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι J σ β : Type} [Finite ι] [Finite J] [Finite β] {L : Lin} [World L]
  [Module k L.M] [Scalars k L] {X Y E E' : (Fam (J → M k) L).Sub ι} {A B : L.Sub Unit} {t : J → ℤ} {w : β → M k → k} {n : ℤ}

theorem fixed_eq : fixed k ι J A = (const _ A).pow ι := by simp [fixed]
theorem fixed_inf : fixed k ι J (A ⊓ B) = fixed k ι J A ⊓ fixed k ι J B := by simp [fixed_eq, pow_inf]
theorem fixed_sup : fixed k ι J (A ⊔ B) = fixed k ι J A ⊔ fixed k ι J B := by simp [fixed_eq, pow_sup]
@[simp] theorem fixed_bot : fixed k ι J (⊥ : L.Sub Unit) = ⊥ := by simp [fixed_eq]
@[simp] theorem fixed_top : fixed k ι J (⊤ : L.Sub Unit) = ⊤ := by simp [fixed_eq]
@[gcongr] theorem fixed_mono (l : A ≤ B) : fixed k ι J A ≤ fixed k ι J B := (const _).mono (pow_mono l)
theorem fin_fixed : Fam.Fin t (fixed k ι J A) := fin_const _
@[simp] theorem deg_fixed : Fam.deg t (fixed k ι J A) = 0 := deg_const _

theorem fixed_finsetSup (s : Finset σ) (K : σ → L.Sub Unit) : fixed k ι J (s.sup K) = s.sup fun a => fixed k ι J (K a) :=
  apply_sup_eq_sup_comp _ (fun _ _ => fixed_sup) fixed_bot

theorem Γ_fixed (b : IsBasis w n) : Γ t w (fixed k ι J A) = fixed k _ J A := by
  rw [fixed, Γ_const _ b]; congr 1; ext; simp

theorem Γ_mono' (l : X ≤ Y) : Γ t w X ≤ Γ t w Y := by rw [← inf_eq_left, ← Γ_inf, inf_eq_left.2 l]

section
variable (d : Disjoint A B) (x : X ≤ fixed k ι J A) (y : Y ≤ fixed k ι J B)
include d x y

theorem inf_direct : X ⊓ Y = ⊥ := le_bot_iff.1 ((inf_le_inf x y).trans (by rw [← fixed_inf, d.eq_bot, fixed_bot]))

theorem rk_direct : rk (X ⊔ Y) = rk X + rk Y := by simpa [inf_direct d x y] using rk_sup_add_inf X Y

theorem Γ_direct (b : IsBasis w n) : Γ t w (X ⊔ Y) = Γ t w X ⊔ Γ t w Y := by
  have part {A B X Y} (d : Disjoint A B) (x : X ≤ fixed k ι J (L := L) A) (y : Y ≤ fixed k ι J B) :
      (Γ t w (X ⊔ Y) ⊔ fixed k _ J B) ⊓ fixed k _ J A ≤ Γ t w X := calc
    _ ≤ Γ t w (X ⊔ fixed k ι J B) ⊓ Γ t w (fixed k ι J A) :=
      inf_le_inf (sup_le (Γ_mono' (by gcongr)) ((Γ_fixed b).ge.trans (Γ_mono' le_sup_right))) (Γ_fixed b).ge
    _ = _ := by rw [← Γ_inf, sup_inf_assoc_of_le _ x, inf_direct d.symm le_rfl le_rfl, sup_bot_eq]
  refine le_antisymm (fun z m => ?_) (sup_le (Γ_mono' le_sup_left) (Γ_mono' le_sup_right))
  have := Γ_mono' (sup_le_sup x y) m
  rw [← fixed_sup, Γ_fixed b, fixed_sup] at this
  obtain ⟨p, hp, q, hq, rfl⟩ := Lin.Sub.mem_sup.1 this
  exact Lin.Sub.mem_sup.2 ⟨p, part d x y ⟨Lin.Sub.mem_sup.2 ⟨_, m, _, neg_mem hq, by simp⟩, hp⟩,
    q, part d.symm y x ⟨Lin.Sub.mem_sup.2 ⟨p + q, by rwa [sup_comm], _, neg_mem hp, by simp⟩, hq⟩, rfl⟩

theorem deg_direct (f : Fam.Fin t X) (g : Fam.Fin t Y) : Fam.deg t (X ⊔ Y) = Fam.deg t X + Fam.deg t Y := by
  refine tendsto_nhds_unique (tendsto_count (Class.sup _ f g)) (((tendsto_count f).add (tendsto_count g)).congr fun a => ?_)
  have b := isBasis_sec (.single (0 : M k) a)
  simp only [count]
  rw [Γ_direct d x y b, rk_direct d x y, rk_direct d ((Γ_mono' x).trans (Γ_fixed b).le) ((Γ_mono' y).trans (Γ_fixed b).le)]; ring

end

theorem Plain.on (h : Plain k J L E) : (On ∅ : Class L).fam _ E := h.1.mono fun _ o => Class.sInf_apply.1 o _ (inferInstanceAs (Class.HasScalars k _))

theorem rk_fixed_inf (o : (On ∅ : Class L).fam _ E) : rk (fixed k ι J A ⊓ E) = rk A * rk E := by
  refine eventually_const (f := general (J → M k)).1 ?_
  filter_upwards [o, fibre_rk (fixed k ι J A ⊓ E), fibre_rk E, fibre_inf (fixed k ι J A) E, fibre_const _ (A.pow ι)] with p o a b i e
  rw [← a, ← b, i, fixed, e, inf_comm, rk_inf_pow (On.indep_compl o (by simpa using on_univ A)), mul_comm]

theorem deg_fixed_inf (o : (On ∅ : Class L).fam _ E) : Fam.deg t (fixed k ι J A ⊓ E) = rk A * Fam.deg t E := by
  have := of_scales t (Y := E) (Y' := fixed k ι J A ⊓ E) (scales_pow k ι (bot_le (a := A))) (by simp) <| by
    filter_upwards [o, fibre_inf (fixed k ι J A) E, fibre_const _ (A.pow ι)] with p o i e
    exact ⟨⟨On.indep_compl o (Class.bot _), On.indep_compl o (by simpa using on_univ A)⟩, by rw [i, fixed, e]; simp [inf_comm]⟩
  simpa using this.2

theorem fixed_sup_inf (o : (On ∅ : Class L).fam _ E) : fixed k ι J (A ⊔ B) ⊓ E = fixed k ι J A ⊓ E ⊔ fixed k ι J B ⊓ E := by
  refine (eq_of_le_of_rk_le (sup_le (by gcongr; simp) (by gcongr; simp)) ?_).symm
  have := rk_sup_add_inf (fixed k ι J A ⊓ E) (fixed k ι J B ⊓ E)
  rw [← inf_inf_distrib_right, ← fixed_inf] at this
  simp only [rk_fixed_inf o] at this ⊢; linear_combination rk E * rk_sup_add_inf A B - this

variable {K : σ → L.Sub Unit} {F F' : σ → (Fam (J → M k) L).Sub ι} {s : Finset σ}

variable (s K F) in
def total : (Fam (J → M k) L).Sub ι := s.sup fun a => fixed k ι J (K a) ⊓ F a

theorem total_le : total K F s ≤ fixed k ι J (s.sup K) := by rw [fixed_finsetSup]; exact sup_mono_fun fun _ _ => inf_le_left
theorem total_mono (l : ∀ a ∈ s, F a ≤ F' a) : total K F s ≤ total K F' s := sup_mono_fun fun a m => inf_le_inf_left _ (l a m)
theorem fin_total (f : ∀ a, Fam.Fin t (F a)) : Fam.Fin t (total K F s) := Class.finsetSup _ fun a _ => Class.inf _ fin_fixed (f a)
theorem total_cons {a} (h : a ∉ s) : total K F (.cons a s h) = fixed k ι J (K a) ⊓ F a ⊔ total K F s := sup_cons h
@[simp] theorem total_empty : total K F ∅ = ⊥ := rfl

theorem fibre_total (K : σ → L.Sub Unit) (F : σ → (Fam (J → M k) L).Sub ι) (s) :
    ∀ᶠ p in general _, (total K F s).fibre p = s.sup fun a => (K a).pow ι ⊓ (F a).fibre p := by
  filter_upwards [fibre_finsetSup s fun a => fixed k ι J (K a) ⊓ F a,
    s.eventually_all.2 fun a _ => (fibre_inf (fixed k ι J (K a)) (F a)).and (fibre_const _ ((K a).pow ι))] with p e h
  exact e.trans (sup_congr rfl fun a m => by rw [(h a m).1, fixed, (h a m).2])

def Direct (K : σ → L.Sub Unit) : Prop := ∀ ⦃a s⦄, a ∉ s → Disjoint (K a) (Finset.sup s K)

omit [Module k L.M] [Scalars k L] in
theorem Direct.mono {K' : σ → L.Sub Unit} (d : Direct K) (l : ∀ a, K' a ≤ K a) : Direct K' := fun a _ h => (d h).mono (l a) (sup_mono_fun fun a _ => l a)

theorem direct_of_rk [Fintype σ] (h : rk (univ.sup K) = ∑ a, rk (K a)) : Direct K := fun a s n => by
  classical
  have le (s : Finset σ) : rk (s.sup K) ≤ ∑ a ∈ s, rk (K a) := apply_sup_le_sum rk_bot (rk_sup_le _ _) s
  have := (rk_sup_le ((insert a s).sup K) ((insert a s)ᶜ.sup K))
  rw [← sup_union, union_compl, h, ← sum_add_sum_compl (insert a s), sum_insert n, sup_insert] at this
  exact disjoint_iff.2 (rk_eq_zero.1 (le_antisymm (by linarith [le s, le (insert a s)ᶜ, rk_sup_add_inf (K a) (s.sup K)]) (rk_nonneg _)))

namespace Direct
variable (d : Direct K)
include d

theorem rk_total (o : ∀ a, (On ∅ : Class L).fam _ (F a)) : rk (total K F s) = ∑ a ∈ s, rk (K a) * rk (F a) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s h i => rw [total_cons, rk_direct (d h) inf_le_left total_le, i, rk_fixed_inf (o a), sum_cons]

theorem deg_total (o : ∀ a, (On ∅ : Class L).fam _ (F a)) (f : ∀ a, Fam.Fin t (F a)) : Fam.deg t (total K F s) = ∑ a ∈ s, rk (K a) * Fam.deg t (F a) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s h i => rw [total_cons, deg_direct (d h) inf_le_left total_le (Class.inf _ fin_fixed (f a)) (fin_total f), i, deg_fixed_inf (o a), sum_cons]

theorem Γ_total (b : IsBasis w n) : Γ t w (total K F s) = total K (fun a => Γ t w (F a)) s := by
  induction s using cons_induction with
  | empty => simpa using Γ_fixed (ι := ι) (t := t) (A := (⊥ : L.Sub Unit)) b
  | cons a s h i => rw [total_cons, total_cons, Γ_direct (d h) inf_le_left total_le b, i, Γ_inf, Γ_fixed b]

end Direct
end GaussianFoundations.Points.Construction.Fam
