import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Basic

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' α : Type} [Finite κ] [Finite κ'] {c d : τ → Qbar} [PolyClosed R] [Q.Linear] {a m σ : ℝ}

def stretch (c : τ → Qbar) (i : τ) (p : Qbar[X]) : Qbar[X] := p.comp (C (c i) * X + C 0)

theorem degree_stretch (i p) : (stretch c i p).degree ≤ p.degree := Acts.degree_affine_le ..

theorem dvd_stretch {i} {f g : Qbar[X]} (h : g ∣ stretch c i f) (n : ℕ) (p) : g ^ n ∣ stretch c i (p %ₘ f ^ n) - stretch c i p := by
  obtain ⟨k, e⟩ := dvd_modByMonic_sub p (f ^ n)
  rw [stretch, stretch, ← sub_comp, e, mul_comp, pow_comp]; exact (pow_dvd_pow_of_dvd h n).mul_right _

variable (w : IsOper R (stretch c))
include w

theorem rem_stretch {L : Lin} (𝒜 : Acts Q R L) {f g : τ → Qbar[X]} {n : τ → ℕ} (p : IsMonic R Q (fun i => f i ^ n i) a) (q : IsMonic R Q (fun i => g i ^ n i) a)
    (h : ∀ᶠ i in τ.𝒰, g i ∣ stretch c i (f i)) (y) : 𝒜.rem κ (fun i => g i ^ n i) (𝒜.oper κ κ (stretch c) y) =
      𝒜.oper κ κ (fun i p => stretch c i p %ₘ g i ^ n i) (𝒜.rem κ (fun i => f i ^ n i) y) := by
  rw [𝒜.oper_rem (q.rem.comp w) p, Acts.rem, 𝒜.oper_oper q.rem w degree_stretch,
    𝒜.oper_congr ((q.rem.comp w).comp p.rem) (h.mono fun i h p => modByMonic_eq_of_dvd_sub (q.monic i) (dvd_stretch h _ p))]

variable (u : ∀ ⦃n : τ → ℕ⦄, Short n → R fun i => d i ^ n i) (e : ∀ᶠ i in τ.𝒰, d i * c i = 1)
include u e

theorem stretch_mem_window {L : Lin} [Ranked L] (𝒜 : Acts Q R L) {Γ Γ' : L.Sub κ'} (ideal : 𝒜.IsIdeal Γ') (z : 0 ≤ a + m)
    (h : ∀ x ∈ Γ, 𝒜.oper κ' κ' (stretch c) x ∈ Γ') {y} (k : y ∈ 𝒜.window κ Γ a m) : 𝒜.oper κ κ (stretch c) y ∈ 𝒜.window κ Γ' a m := by
  have s := Planes.IsPoly.const (u (Q.short_len a))
  have r : IsOper R fun i p => X ^ Q.len a i * p := .mul (.pow X_mem_powerRing (Q.short_len a))
  have q : IsMonic R Q (fun i => X ^ Q.len (a + m) i) (a + m) := .X_pow (Q.ratio_len z)
  have : 𝒜.raise κ κ' a (𝒜.oper κ κ (stretch c) y) = 𝒜.mul κ' (fun i => C (d i ^ Q.len a i)) (𝒜.oper κ' κ' (stretch c) (𝒜.raise κ κ' a y)) := by
    rw [Acts.raise, Acts.mul, 𝒜.oper_oper r w degree_stretch, 𝒜.oper_oper (.mul s) w degree_stretch, 𝒜.oper_oper_cut ((IsOper.mul s).comp w) r]
    refine DFunLike.congr_fun (𝒜.oper_congr_cut (r.comp w) (e.mono fun i e p _ => modByMonic_eq_of_dvd_sub (monic_X_pow _) ?_)) y
    convert (dvd_stretch (c := c) (i := i) (f := X) (g := X) (by simp [stretch]) (Nat.card κ' * Q i) (X ^ Q.len a i * p)).mul_left (-C (d i ^ Q.len a i)) using 1
    have := congr(C $e ^ Q.len a i)
    simp only [stretch, map_mul, map_one, one_pow, mul_pow, mul_comp, pow_comp, X_comp, map_zero, add_zero, map_pow] at this ⊢
    linear_combination -(X ^ Q.len a i * p.comp (C (c i) * X)) * this
  rw [Acts.window, Lin.Map.mem_preimage] at k ⊢
  obtain ⟨g, i, t, j, k⟩ := Lin.Sub.mem_sup.1 k
  rw [this, ← k]
  refine ideal.sup (𝒜.isIdeal_deep z) s _ (Lin.Sub.mem_sup.2 ⟨_, h g i, _, ?_, (map_add ..).symm⟩)
  rw [Acts.mem_deep, Acts.cut_eq] at j ⊢
  rw [rem_stretch w 𝒜 q q (by simp [stretch]), j, map_zero]

theorem stretch_jets {K : Lin} [Tensor K] [ValuedField K] [Infinite α] {𝒜 : Ordinary Q R K} {x y : Row α 𝒜} {A} (h : x.HasJets A σ) (h' : y.HasJets A σ)
    (pt : ∀ k, ∀ᶠ i in τ.𝒰, x.pt k i = c i * y.pt k i) (z : 0 ≤ m) (l : m ≤ Nat.card κ) :
    (𝒜.res.oper κ κ (stretch c)).image (x.jets κ A m) ≤ y.jets κ A m := by
  refine le_of_tendsto_of_tendsto (((𝒜.res.oper κ κ (stretch c)).continuous_image.tendsto _).comp (h.tendsto z l)) (h'.tendsto z l)
    ((Row.eventually_le_half_mass α m).mono fun D ⟨p, q, _⟩ => Lin.Map.image_le_iff.2 fun _ k => Lin.Map.mem_preimage.2 ?_)
  refine stretch_mem_window w u e _ (y.isIdeal_fibre h.on p) (by positivity) (fun _ => 𝒜.oper_mem_red w fun t i => y.mem_relations.2 fun k m => ?_) k
  erw [rem_stretch w _ (x.isMonic_root k (p k)) (y.isMonic_root k (p k)) ((pt k).mono fun i e => ⟨C (c i), by simp [stretch, e]; ring⟩)]
  exact 𝒜.oper_mem ((y.isMonic_root k (p k)).rem.comp w) (𝒜.stable (h.on k)) (x.mem_relations.1 i k m)

end RankTwoForms.Integers.Orbits.Galois
