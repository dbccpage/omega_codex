import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Kernels.Jets

noncomputable section
namespace RankTwoForms.Square.Factor
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {A B : Posn → L.Sub ι} {U V : L.Sub ι} {φ : Posn → ℝ} {ε η r : ℝ} (F : Q.Factor)

theorem eventually_lt_jets (p : Profile φ) (m : 0 < mass φ) (h : r * (F.width + mass φ) < F.width * rk U) :
    ∀ᶠ t in cocompact Posn, r < F.jets (shift t φ) U ⊥ := by
  by_contra f
  simp only [not_eventually, not_lt] at f
  have n : 0 ≤ r := f.exists.elim fun t => (F.jets_nonneg (p.shift t) _ _).trans
  have k (n : ℕ) : ∃ ψ, Profile ψ ∧ mass ψ = n * mass φ ∧ F.width * exc U ((F.K ψ).pow ι) ≤ n * mass φ * r := by
    induction n with
    | zero => exact ⟨0, by simp [exc]⟩
    | succ n ih =>
      obtain ⟨ψ, q, e, l⟩ := ih
      obtain ⟨t, j, d⟩ := (f.and_eventually (p.eventually_disjoint q)).exists
      refine ⟨_, (p.shift t).add q, by rw [mass_add (p.shift t) q, mass_shift, e]; push_cast; ring, ?_⟩
      have a := F.mass_mul_jets (φ := shift t φ) (by simpa using m.ne') U ⊥
      rw [mass_shift, bot_sup_eq] at a
      rw [F.K_add (p.shift t) q d, pow_inf]; push_cast
      nlinarith [excess_inf_le₂ U ((F.K (shift t φ)).pow ι) ((F.K ψ).pow ι), F.width_pos]
  obtain ⟨ψ, q, e, l⟩ := k ⌈F.width / mass φ⌉₊
  have z := F.K_inf_T_eq_bot q (e ▸ (div_le_iff₀ m).1 (Nat.le_ceil _)) le_rfl
  have c := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos F.width_pos m).le) m
  rw [add_mul, div_mul_cancel₀ _ m.ne'] at c
  simp only [T_width, inf_top_eq] at z
  simp only [z, pow_bot, excess_bot₂] at l
  nlinarith

theorem fills_of_mass (p : Profile φ) (m : 0 < mass φ) (U : L.Sub ι) (h : Nat.card ι * mass φ < ε * F.width) :
    ∀ᶠ t in cocompact Posn, rk U - ε ≤ F.jets (shift t φ) U ⊥ := by
  have e : 0 < ε := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) h) F.width_pos.le
  exact (F.eventually_lt_jets p m (by nlinarith [rk_le_card U])).mono fun _ => le_of_lt

theorem fills (U : L.Sub ι) (e : 0 < ε) : ∀ᶠ φ in thin, ∀ᶠ t in cocompact Posn, rk U - ε ≤ F.jets (shift t φ) U ⊥ := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (mul_pos e F.width_pos) (Nat.card ι)
  filter_upwards [eventually_thin one_pos, eventually_mass_le d] with φ p m
  exact F.fills_of_mass p.toProfile p.pos U (lt_of_le_of_lt (by gcongr) l)

theorem follows_const (U : L.Sub ι) (e : 0 ≤ ε) : F.Follows ε U fun _ => U := by simp [Follows, e]

theorem follows_Γ {X : L.Sub Unit} (a : Q.curve.Alg X) (o : On F.sitesᶜ X) (e : 0 < ε) : F.Follows ε (F.raw.Γ X) fun t => Θ.tr t X := by
  obtain ⟨δ, d, h⟩ := F.raw.values a o _ (div_pos e F.width_pos)
  refine (eventually_thin d).mono fun φ p => .of_forall fun t => ?_
  have n := F.raw.neutral_Γ X
  rw [← Θ.tr_neutral t n, F.jets_tr p.toProfile t (Θ.neutral_mem n) (Q.mem_of_alg a), jets, div_le_iff₀ p.pos, ← le_div_iff₀' F.width_pos]
  simpa [sup_comm, K, div_mul_eq_mul_div] using h _ p.raw

namespace Follows
variable {F} (u : F.Follows ε U A)
include u

theorem of_le {V : L.Sub κ} {B : Posn → L.Sub κ}
    (h : ∀ᶠ t in cocompact Posn, ∀ φ, Profile φ → F.jets φ U (A t) ≤ ε → F.jets φ V (B t) ≤ η) : F.Follows η V B := by
  filter_upwards [u, eventually_thin one_pos] with φ u p
  filter_upwards [u, h] with t u h using h _ (p.toProfile.shift t) u

theorem weaken (l : ε ≤ η) : F.Follows η U A := u.of_le (.of_forall fun _ _ _ h => h.trans l)

theorem anti (l : V ≤ U) (k : ∀ᶠ t in cocompact Posn, A t ≤ B t) : F.Follows ε V B := u.of_le (k.mono fun _ k _ p => (F.jets_mono p l k).trans)

theorem map (f : Mat ι κ) : F.Follows ε (U.map f) fun t => (A t).map f := u.of_le (.of_forall fun _ _ p => (F.jets_map_le p ..).trans)

theorem copy (g) : (F.copy g).Follows ε (perm g U) fun t => perm g (A t) := by simpa only [Follows, jets_copy] using u

theorem sup (v : F.Follows η V B) : F.Follows (ε + η) (U ⊔ V) fun t => A t ⊔ B t := by
  filter_upwards [u, v, eventually_thin one_pos] with φ u v p
  filter_upwards [u, v] with t u v
  have q := p.toProfile.shift t
  exact (F.jets_sup_le q ..).trans (add_le_add ((F.jets_mono q le_rfl le_sup_left).trans u) ((F.jets_mono q le_rfl le_sup_right).trans v))

theorem prod {V : L.Sub κ} {B : Posn → L.Sub κ} (v : F.Follows η V B) : F.Follows (ε + η) (U.prod V) fun t => (A t).prod (B t) := by
  filter_upwards [u, v] with φ u v
  filter_upwards [u, v] with t u v using (F.jets_prod ..).trans_le (add_le_add u v)

variable (a : ∀ t, On F.sitesᶜ (A t))
include a

theorem eventually_rk_le (e : 0 < η) : ∀ᶠ t in cocompact Posn, rk U ≤ rk (A t) + ε + η := by
  obtain ⟨φ, u, f, p⟩ := (Eventually.and u ((F.fills U e).and (eventually_thin one_pos))).exists
  filter_upwards [u, f] with t u f
  have q := p.toProfile.shift t
  linarith [F.jets_le_add_excess q U (a t) (Class.bot _), excess_bot₂ (A t)]

theorem of_eventually_exc_le (b : ∀ t, On F.sitesᶜ (B t)) (h : ∀ᶠ t in cocompact Posn, exc (A t) (B t) ≤ η) : F.Follows (ε + η) U B :=
  u.of_le (h.mono fun t h _ p l => (F.jets_le_add_excess p U (a t) (b t)).trans (add_le_add l h))

theorem comap (f : Mat κ ι) : F.Follows ε (U.comap f) fun t => (A t).comap f :=
  u.of_le (.of_forall fun t _ p l => by rw [F.jets_comap f _ (a t)]; exact (F.jets_mono p (map_le_iff.2 le_rfl) le_rfl).trans l)

theorem inf (v : F.Follows η V B) (b : ∀ t, On F.sitesᶜ (B t)) : F.Follows (ε + η) (U ⊓ V) fun t => A t ⊓ B t := by
  filter_upwards [u, v, eventually_thin one_pos] with φ u v p
  filter_upwards [u, v] with t u v
  have q := p.toProfile.shift t
  exact (F.jets_inf_le q _ (a t) (b t)).trans
    (add_le_add ((F.jets_mono q inf_le_left le_rfl).trans u) ((F.jets_mono q inf_le_right le_rfl).trans v))

end Follows
end RankTwoForms.Square.Factor
