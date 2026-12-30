import Gln.GaussianModel.RankTwo.Multipliers.Tails.RigidSum
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundleJets
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Weight

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ}

theorem Tails.minimiser_le {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {N N' A A' : Ω.Sub Unit} {Λ : ℝ} (n : k N) (n' : k N') (p : 0 ≤ Λ) (l : N ≤ N')
    (l' : N ⊓ A ≤ A') : minimiser k Λ N A ≤ minimiser k Λ N' A' := by
  have x := isMinimiser n p A
  have y := isMinimiser n p (N ⊓ A)
  have e {C} (l : C ≤ N) : exc C (N ⊓ A) = exc C A := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 l]
  exact (isMinimiser_of_le n p x.mem x.le (by rw [y.eq, e x.le, e y.le]; exact x.cost_minimiser_excess_add_le y.mem)).le_minimiser.trans (minimiser_mono n n' p le_rfl l l')

@[simps] def Probe.pt (p : Probe K) {μ : ℝ} (pos : 0 < μ) : Pt K.S.V.const K.S.V.field :=
  { p with
    le := K.S.V.le
    splits n a := (K.S.V.rich.exists_compl_in (K.S.V.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps a) n).imp fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩
    mass := μ
    mass_pos := pos
    value := p.value
    value_mem n _ := p.value_mem n _
    on_value := p.on_value
    value_perm n _ := p.value_perm n
    value_mono n _ n' _ o o' l l' := by
      refine inf_le_inf_left _ (sup_le_sup (inf_le_inf_left _ l) (minimiser_le (Class.inf _ p.source_mem n) (Class.inf _ p.source_mem n') p.price_pos.le
        (inf_le_inf_left _ l) ?_))
      rw [Degree.kernel_mul p.on_source p.on_kernel o o']; order
    value_const n _ q _ i j := by
      obtain ⟨⟨S, _, _⟩, T, _, _⟩ := And.intro i j
      exact (p.value_const (S := S ∪ T) n q (by sites) (by sites) (by sites)).ge }

@[simps] def MovingFatPoint₂.points (T : MovingFatPoint₂ O B u) : Points (K.scaled u) :=
  ⟨fun n => (T.probe n).pt (T.mass_pos n), fun n => (T.probe n).jets, fun n _ _ c _ => (T.probe n).jets_sys c⟩

@[simp] theorem MovingFatPoint₂.points_jets (T : MovingFatPoint₂ O B u) : T.points.jets = T.jets := rfl

theorem MovingFatPoint₂.Line.good {T : MovingFatPoint₂ O B u} {X} (x : T.Line X) : T.points.Good X :=
  ⟨fun _ e => by filter_upwards [x.rational.over, x.eventually_excess_value e] with n o h using ⟨o, h _ _ _⟩, x.rational_jets⟩

theorem MovingFatPoint₂.Line.deg_le_sq {T : MovingFatPoint₂ O B u} {X b} {x : ℝ} (h : T.Line X) (box : (K.scaled u).Box X b) (x1 : 1 ≤ x) (l : ∀ k, b k ≤ x + 1) (i) :
    (K.scaled u).deg (T.jets X) i ≤ (‖(K.S.cls (O.prod B.members)).1‖ + 3) ^ 3 / O.weight B * x ^ 2 := by
  have w := T.small.weight_pos
  have lo := (Surf.nef_cls (S := K.S) (O.prod B.members)).fst_nonneg
  have one := h.deg_jets_le i
  have two := h.vol_le
  generalize (K.S.cls (O.prod B.members)).1 = d at *
  have hi (k) : d k ≤ ‖d‖ := (le_abs_self _).trans (norm_le_pi_norm d k)
  have vol : T.vol X ≤ ∏ _k : Fin 2, (‖d‖ + 3) * x := two.trans <| by
    rw [box.even.deg_eq]
    gcongr with k
    exacts [fun k _ => by linarith [lo k, box.even.nonneg k], by nlinarith [hi k, l k, norm_nonneg d]]
  have := lo i
  grw [one, vol, Fin.prod_const, (hi i).trans (le_add_of_nonneg_right zero_le_three)]
  exact le_of_eq (by ring)

end RankTwoForms
