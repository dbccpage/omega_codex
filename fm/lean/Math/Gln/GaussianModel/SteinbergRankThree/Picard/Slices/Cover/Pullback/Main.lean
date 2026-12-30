import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.PencilRegularSequence
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.RayRegularSequence
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Homology.Main

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Nets.Cover
open GaussianFoundations Finset Picard.Graded

variable {κ S : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} (X : N.Cover) {D W : κ → ℕ} {E : Graded N.sec D}

variable (E) in
abbrev pull : Graded X.sec (D ∘ X.π) := (X.free E).modulo ((X.free E).multiples univ X.w_mem)

def pullSub (A : E.Sub) : (X.pull E).Sub :=
  ⟨(X.pull (E.modulo A)).bot, fun _ => sup_le_sup_right (spread_mono A.bot_le) _, (X.pull (E.modulo A)).bot_le, (X.pull (E.modulo A)).act_bot⟩

theorem kills_pull {s} (h : E.Kills 0 s) : (X.pull E).Kills 0 (.C s) := fun k w x m => by
  refine ((X.free E).multiples univ X.w_mem).bot_le _ (mem_spread.2 fun μ => ?_)
  have t := mem_spread.1 m μ
  show X.coef μ (X.times E k (k + 0) _ x) ∈ X.slot E.bot k μ
  rw [coef_times_C (e := 0) (l := k + 0) rfl w m]
  by_cases p : ∃ a : κ → ℕ, a ∘ X.π + pencilDegree μ = k
  · obtain ⟨a, p⟩ := p
    rw [slot_eq p] at t ⊢
    rw [rest_eq p]; exact h a (le_window p w).1 _ t
  · rw [slot_eq_bot p, Lin.Sub.mem_bot] at t
    rw [t, map_zero]; exact zero_mem _

variable [Fintype κ]

theorem exists_regular_pull (w : X.ρ + W ∘ X.π + (fun _ => Fintype.card X.σ + 3) + ∑ c, X.d c ≤ D ∘ X.π) : ∃ C > 0, ∀ (E : Graded N.sec D) l,
    ∀ ε ≥ 0, E.Regular N.x ε → ((X.pull E).part (W := W ∘ X.π) (X.ρ + ∑ c, X.d c) l).Regular X.pencil (C * ε) := by
  obtain ⟨C, h⟩ := exists_defect_le (D ∘ X.π) X.pencil_mem X.w_mem
  refine ⟨max C 1, by positivity, fun E l ε o r i a u => ?_⟩
  rw [defect_part, add_right_comm]
  refine (h (X.free E) (.range fun m : κ → ℕ => X.ρ + m ∘ X.π) ε o ⟨pencil_inj, pencil_mid, fun i => ?_, ?_, ?_, ?_⟩ _ ⟨W, rfl⟩ w _
    (add_le_add le_rfl (le_self_add.trans u)) i).trans (by gcongr; exact le_max_left ..)
  · exact ⟨_, _, X.place (X.π i), fun c => by rw [d, line_place], exact_fibre o r i⟩
  · rintro _ ⟨m, rfl⟩; exact ⟨m + 1, (add_assoc X.ρ (m ∘ X.π) 1).symm⟩
  · rintro _ ⟨m, rfl⟩ c; exact ⟨m + Pi.single (X.line c) 1, (add_assoc ..).symm⟩
  · rintro _ J c x ⟨m, rfl⟩; exact X.ray_regular E

theorem exists_pull : ∃ c c' : κ → ℕ, ∀ W, ∃ C > 0, ∀ η > 0, ∀ r, HasPair N.sec N.x N.ϖ (W + c') η r →
    ∃ r', HasPair X.sec X.pencil (.C N.ϖ) (W ∘ X.π) (C * η) r' X.equations ∧ ∀ a ≤ W, r' (a ∘ X.π) = r (c + a) := by
  obtain ⟨c, e⟩ : ∃ c : κ → ℕ, ∑ c, X.d c = c ∘ X.π := ⟨∑ c, Pi.single (X.line c) 1, by ext; simp [d]⟩
  obtain ⟨b, B⟩ := Finite.exists_le X.ρ
  refine ⟨c, c + fun _ => b + Fintype.card X.σ + 3, fun W => ?_⟩
  set D := W + (c + fun _ => b + Fintype.card X.σ + 3)
  have l : X.ρ + ∑ c, X.d c + W ∘ X.π ≤ D ∘ X.π := fun i => by have := B i; simp [e, D]; omega
  obtain ⟨C, p, R⟩ := X.exists_regular_pull (W := W) (D := D) fun i => by have := B i; simp [e, D]; omega
  obtain ⟨v, q, V⟩ := X.exists_rank_ray D
  refine ⟨C / v, by positivity, fun η o r ⟨E, A, B, i, g, ⟨M, k⟩, _, u, t, a, b, h⟩ => ?_⟩
  let f (A : E.Sub) := (X.pullSub A).part _ l
  have G : ((X.pull E).part _ l).Regular X.pencil := (R E l 0 le_rfl g).mono (by simp)
  have F {A : E.Sub} (a : A.graded.Regular N.x (u * η)) : (f A).graded.Regular X.pencil (u * v * (C / v * η)) :=
    Regular.sub (A := whole _) (B := f A) (k := (f A).le_top) G
      (R (E.modulo A) l (u * η) (by positivity) (Regular.quot (A := E.whole) g a N.x_mem)) X.pencil_mem (le_of_eq (by field_simp; ring))
  refine ⟨fun a => (rk ((f A).obj a) - rk ((f B).obj a)) / (u * v), ⟨_, f A, f B, fun _ => sup_le_sup_right (spread_mono i) _, G,
    ⟨M, ?_⟩, ?_, u * v, by positivity, F a, F b, fun _ _ => (mul_div_cancel₀ _ (by positivity)).symm⟩, fun a w => ?_⟩
  · rw [← map_pow]; exact (X.kills_pull k).part _ l
  · rintro _ ⟨c, rfl⟩
    exact Kills.part (E := X.pull E) (fun k w x m => act_mem_multiples (E := X.free E) (h := X.w_mem) (mem_univ c) rfl w m) _ l
  have s : X.ρ + ∑ c, X.d c + a ∘ X.π = X.ρ + (c + a) ∘ X.π := by rw [e, add_assoc]; rfl
  have V (A : E.Sub) : rk ((X.pull E).top (X.ρ + ∑ c, X.d c + a ∘ X.π)) - rk ((f A).obj (a ∘ X.π)) = v * (rk (E.top (c + a)) - rk (A.obj (c + a))) :=
    (congrArg (X.pull (E.modulo A)).rank s).trans (V (E.modulo A) _ (s ▸ (add_le_add le_rfl fun i => w _).trans l))
  refine (div_eq_iff (by positivity)).2 ?_
  linear_combination V B - V A + v * h (c + a) fun j => by have : a j ≤ W j := w j; simp [D]; omega

end SteinbergRankThree.Picard.Slices.Nets.Cover
