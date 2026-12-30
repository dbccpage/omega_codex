import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.CutErrorBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Tests Tests.Filtration
open GaussianFoundations.TestsBoundedBy (even odd)

theorem commute_decompose {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {θ z : B}
    (m : θ ∈ 𝒜 0) (c : Commute θ z) (g) : Commute θ (DirectSum.decompose 𝒜 z g) :=
  (DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 m).symm.trans (c.eq ▸ DirectSum.coe_decompose_mul_of_right_mem_zero 𝒜 m)

theorem nonempty_moves {P A : Type} [Ring A] [MulSemiringAction Laurent.Sym A] [Nominal A] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole]
    (swaps : Labels.Koszul.HasSwaps F) (comm : ∀ {S} {a b : A}, Lies S a → Lies Sᶜ b → Commute a b) (inv : ∀ a b : A, a * b = 1 → b * a = 1) (H : S.Convex) :
    Nonempty (Rate.Moves (F.deg H) .univ) := by
  have key (J : Site ↪ Site) {g : S.under H} {s} (m : s ∈ F.sec g) : move J s ∈ F.sec g ∧
      ∃ θ ∈ F.deg H 0, ∃ θ' ∈ F.deg H 0, θ * θ' = 1 ∧ θ' * θ = 1 ∧ θ * F.of g s * θ' = F.of g (move J s) := by
    obtain ⟨γ, e⟩ := exists_move_eq J s
    obtain ⟨θ, a, θ', b, i, k⟩ := swaps γ s
    have n : θ * s ∈ F.sec g := by simpa using F.mul a m
    rw [e, ← k]
    exact ⟨by simpa using F.mul n b, _, of_mem 0 θ, _, of_mem 0 θ', by rw [← of_mul (g := 0) (g' := 0) a b (add_zero _), i, of_one],
      by rw [← of_mul (g := 0) (g' := 0) b a (add_zero _), inv _ _ i, of_one], by rw [← of_mul (g := 0) a m (zero_add _), ← of_mul (g' := 0) n b (add_zero _)]⟩
  let f : F.Map F H H := ⟨.id _, moveHom even, fun m => (key even m).1⟩
  refine ⟨f.alg, f.alg_mem _ _, fun z => ?_, fun _ e => ?_⟩
  · classical
    rw [← DirectSum.sum_support_decompose (F.deg H) z.1, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨s, m, e⟩ := exists_of (DirectSum.decompose (F.deg H) z.1 g).2
    obtain ⟨θ, a, θ', -, i, -, k⟩ := (key even m).2
    rw [e, (commute_decompose a (Subring.mem_center_iff.1 z.2 θ) g).eq, mul_assoc, i, mul_one] at k
    exact (e ▸ f.alg_of m).trans k.symm
  obtain ⟨s, m, rfl⟩ := exists_of e
  obtain ⟨n, θ, a, θ', b, i, j, k⟩ := key odd m
  refine ⟨θ, a, θ', b, i, j, fun x => k ▸ ?_⟩
  induction x using DirectSum.Decomposition.inductionOn (F.deg H) with
  | zero => simp
  | add _ _ a b => exact map_add f.alg .. ▸ a.add_right b
  | homogeneous x =>
    obtain ⟨t, m, e⟩ := exists_of x.2
    have l := (key even m).1
    rw [← e, f.alg_of m]
    refine (of_mul n l rfl).symm.trans (.trans (congrArg _ (comm (lies_move odd (Nominal.lies s)) ((lies_move even (Nominal.lies t)).mono ?_)).eq)
      (of_mul l n (add_comm ..)))
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, e⟩; exact TestsBoundedBy.even_ne_odd _ _ e.symm

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Model P d}

def moves (Y : X.Over) (H : (convex P).Convex) : Rate.Moves (Y.all.deg H) .univ :=
  (nonempty_moves Y.hasSwaps (Language.Thick.commute_tower Y.tower) (fun _ _ e => funext fun n => mul_eq_one_symm (congrFun e n)) H).some

theorem exists_frame (d : ℕ) [NeZero d] : ∃ C, ∀ {P : Type} [Grand.Limit.Divisors P] {X : Model P d} (Y : X.Over) {H} (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R]
    {h}, IsAmple (Y.all.rich H) h → ∃ σ : RamanujanBound.Stability ((Y.all.axes H).Mod R), IsFrame (Y.all.rich H) h C σ :=
  (exists_isFrame d).imp fun _ e _ _ _ Y H R _ _ _ => @e ⟨Y.all.rich H, ⟨R⟩⟩ (moves Y H)

end FormsAsCovers.Summit.Transport.Frame
