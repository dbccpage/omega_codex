import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.GenericValue

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Filter Topology Equiv
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Finite α]

def _root_.RankTwoForms.Letter.entry (x : Letter) : Entry (Fin 1) := (x.1.elim (.inr 0) .inl, x.2)

def Problem.rows (P : Problem) : Rows (Fin 1) := ⟨fun _ => P.B, P.s, P.w⟩

@[simp] theorem letter_entry (x : Letter) : x.entry.letter = x := by obtain ⟨_ | _, _⟩ := x <;> rfl

theorem problem_entry {P : Problem} (z : P.α = 0) (x : Letter) : P.rows.on (fun _ => P.sheet) x.entry = x.problem P := by
  obtain ⟨⟩ := P; subst z; obtain ⟨_ | _, _⟩ := x <;> rfl

theorem of_genericRows {B : G} {Q : (Letter → Problem) → Prop} (h : ∀ᶠ c in genericRows fun _ : Fin 1 => B, Q fun x => c.problem x.entry) :
    ∀ᶠ P in genericLimit B, Q (·.problem P) := by
  simp only [eventually_genericRows, genericLimit, successive, eventually_bind, eventually_pure, eventually_map, Fin.snoc_zero] at h ⊢
  exact h.mono fun l h => h.mono fun ζ h => by simpa only [← problem_entry (P := onLine B l ζ) rfl] using! h

instance genericLimit_neBot (B) : (genericLimit B).NeBot :=
  ⟨fun e => (eventually_bind.1 (eventually_false_iff_eq_bot.2 e)).exists.elim fun _ h => h.exists.elim fun _ => id⟩

theorem Rules.tendsto_ex_letter (Y : Rules W) (B) (x : Letter) : Tendsto (fun P => Y.ex (x.problem P)) (genericLimit B) (𝓝 (Y.least x)) :=
  fun s m => of_genericRows (Q := fun P => Y.ex (P x) ∈ s) (tendsto_sub_nhds_zero_iff.1 (Y.tendsto_surplus _ x.entry) (by simpa))

theorem Rules.tendsto_letters (Y : Rules W) (B) (p : α → Perm Site) (x : α → Letter) {K} (n : Neutral K) :
    Tendsto (fun P => rk (blockOf (Y.letter P) p x ⊓ K)) (genericLimit B) (𝓝 (Y.generic p (fun a => (x a).entry) K)) :=
  have := Fintype.ofFinite α
  fun s m => of_genericRows (Q := fun P => rk (blockOf (fun x => Y.val (P x)) p x ⊓ K) ∈ s) (((Y.weighted_block p).neutral n).tendsto _ (fun a => (x a).entry) m)

theorem Rules.late (Y : Rules W) (α : Type) [Finite α] (x : α → Letter) : ∀ ε > 0, ∃ ξ > 0, ∀ P : Problem, P.α = 0 →
    (∀ a, Y.ex ((x a).problem P) ≤ Y.least (x a) + ξ) →
    ∀ᶠ Q in genericLimit 1, ∀ p K, Neutral K → rk (blockOf (Y.letter Q) p x ⊓ K) ≤ rk (blockOf (Y.letter P) p x ⊓ K) + ε := fun ε e => by
  have := Fintype.ofFinite α
  obtain ⟨ξ, o, h⟩ := Y.exists_eventually_test_array_le α 1 e
  refine ⟨ξ, o, fun P z l => of_genericRows (Q := fun Q => ∀ p K, Neutral K → rk (blockOf (fun x => Y.val (Q x)) p x ⊓ K) ≤ rk (blockOf (Y.letter P) p x ⊓ K) + ε) ?_⟩
  filter_upwards [@h (fun a => (x a).entry) P.rows (fun _ => P.sheet) (by simpa [problem_entry z, add_comm] using l) _] with d h p K n
  simpa only [Rows.array, problem_entry z, one_mul] using! h ((Y.weighted_block p).neutral n)

namespace Coordinate
variable (Y : Coordinate W)

theorem least_none (m) : Y.least (none, m) = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_) (Y.zero_le_least _)
  obtain ⟨B, s, w, l⟩ := Y.exists_ex_le ε e
  refine (sub_nonneg.1 (Y.surplus_nonneg ⟨fun _ => m.g⁻¹ * B, s / m.leg 0, w / m.leg 1⟩ (.inr (), m))).trans ?_
  simpa

theorem hasLimits : Y.HasLimits where
  ratio {α} _ p _ _ _ n h := have := Fintype.ofFinite α; ((Y.weighted_block p).neutral n).scale h _
  line {α} _ p m B l K ord := by
    have := Fintype.ofFinite α
    refine exists_tendsto_of_almost_antitone (fun _ => rk_nonneg _) fun ε e => ?_
    obtain ⟨N, b, d⟩ := Degrees.dense.exists_dist_lt K (ε := ε / 4) (by positivity)
    obtain ⟨t, h⟩ := ((Y.weighted_block p).isTest b).line B ord
    filter_upwards [h.eventually_const_le (u := t - ε / 4) (by linarith)] with z lo
    filter_upwards [h.eventually_le_const (u := t + ε / 4) (by linarith)] with ζ hi
    have (X : L.Sub _) : |rk (X ⊓ K) - rk (X ⊓ N)| ≤ dist K N := (abs_rk_sub_le ..).trans (by simpa using dist_inf_inf X K X N)
    change _ ≤ rk (blockOf (Y.member _) p m ⊓ N) at lo
    change rk (blockOf (Y.member _) p m ⊓ N) ≤ _ at hi
    linarith [(abs_le.1 (this (blockOf (Y.member (onLine B l z)) p m))).1, (abs_le.1 (this (blockOf (Y.member (onLine B l ζ)) p m))).2]
  least_moving := Y.least_none
  ex := Y.tendsto_ex_letter
  tests p x _ n := ⟨_, fun B => Y.tendsto_letters B p x n⟩
  le α _ ε e := by
    have := Fintype.ofFinite α
    obtain ⟨ξ, o, h⟩ := Y.exists_eventually_test_array_le α 1 e
    refine ⟨ξ, o, fun p x K t P n lim z l => le_of_tendsto lim (of_genericRows (Q := fun Q => rk (blockOf (fun x => Y.val (Q x)) p x ⊓ K) ≤ _) ?_)⟩
    filter_upwards [@h (fun a => (x a).entry) P.rows (fun _ => P.sheet) (by simpa [problem_entry z, add_comm] using l) _] with d h
    simpa only [Rows.array, problem_entry z, one_mul] using! h ((Y.weighted_block p).neutral n)

theorem hasGeneric : Y.HasGeneric where
  toHasLimits := Y.hasLimits
  tendsto_surplus := Y.tendsto_surplus
  tendsto_generic {α} _ _ B p x _ n := have := Fintype.ofFinite α; ((Y.weighted_block p).neutral n).tendsto B x
  generic_le α _ n ε e :=
    have := Fintype.ofFinite α
    let ⟨ξ, o, h⟩ := (Y.limit_le α n e).exists_gt
    ⟨ξ, o, fun p _ _ _ k l => by simpa only [one_mul] using! h l ((Y.weighted_block p).neutral k)⟩
  generic_map f p x K := Y.limit_map f (fun P => rk (blockOf Y.val p P ⊓ K)) x

end Coordinate
end RankTwoForms.Planes
