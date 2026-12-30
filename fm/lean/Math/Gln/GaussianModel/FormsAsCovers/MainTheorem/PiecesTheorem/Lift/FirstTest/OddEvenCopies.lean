import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Lift

open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Filtration DirectSum Model.Over

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d) (H : (convex P).Convex)

theorem exists_halves : ∃ T : Halves (X.self.all.deg H), T.IsTrue ∧ ∀ s ∈ Transport.injective X.self H, T.ev s ∈ Transport.injective X.self H := by
  classical
  let F := X.self.all
  let od : F.Map F H H := ⟨.id _, X.self.oddCopy, oddCopy_mem⟩
  let ev : F.Map F H H := ⟨.id _, X.self.toEven, toEven_mem⟩
  have fixed (f : F.Map F H H) (deg : ∀ g, f.deg g = g) (k : ∀ s : X.self.Ring, ∃ γ : GaussianFoundations.Laurent.Sym, f.ring s = γ • s) (x : Subring.center (F.Alg H)) : f.alg x = x := by
    rw [← sum_support_decompose (F.deg H) x.1, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨s, m, e⟩ := exists_of (decompose (F.deg H) x.1 g).2
    obtain ⟨γ, k⟩ := k s
    obtain ⟨θ, o, θ', -, i, l⟩ := X.self.hasSwaps γ s
    replace o : θ ∈ F.sec (0 : Deg H) := o
    have c := congr((decompose (F.deg H) $(Subring.mem_center_iff.1 x.2 (F.of 0 θ)) g).1)
    rw [coe_decompose_mul_of_left_mem_zero _ (of_mem ..), coe_decompose_mul_of_right_mem_zero _ (of_mem ..), ← e] at c
    replace c := congrArg F.value c
    rw [map_mul, map_mul, value_of o, value_of m] at c
    rw [← e, f.alg_of m, deg, k, ← l, c, mul_assoc, i, mul_one]
  refine ⟨⟨od.alg, ev.alg, od.alg_mem _ _, ev.alg_mem _ _, fun x y => ?_, fun x => ⟨fixed od (fun _ => rfl) (fun _ => exists_oddCopy_eq _) x,
    fixed ev (fun _ => rfl) (fun s => (QuaternionForms.exists_move_eq GaussianFoundations.TestsBoundedBy.even s).imp fun _ e =>
      funext fun n => (QuaternionForms.map_move GaussianFoundations.TestsBoundedBy.even (fun s : X.self.Ring => s n) (fun _ _ => rfl) s).symm.trans (congrFun e n)) x⟩⟩,
    fun _ _ m => ⟨od.alg_of m, ev.alg_of m⟩, fun _ ⟨g, s, m, u, e⟩ => ⟨g, _, toEven_mem m, u.map _, e ▸ (ev.alg_of m).symm⟩⟩
  rw [← sum_support_decompose (F.deg H) x, ← sum_support_decompose (F.deg H) y, map_sum, map_sum]
  refine .sum_left _ _ _ fun a _ => .sum_right _ _ _ fun b _ => ?_
  obtain ⟨⟨s, m, p⟩, t, n, q⟩ := And.intro (exists_of (decompose (F.deg H) x a).2) (exists_of (decompose (F.deg H) y b).2)
  rw [← p, ← q, od.alg_of m, ev.alg_of n]
  exact (of_mul (od.mem m) (ev.mem n) rfl).symm.trans ((congrArg _ (funext fun _ => (Grand.Variety.evenEmbedding_apart_oddEmbedding ..).commute.symm)).trans (of_mul (ev.mem n) (od.mem m) (add_comm ..)))

end FormsAsCovers.Summit.Prime.Lift
