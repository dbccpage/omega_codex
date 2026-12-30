import Gln.GaussianModel.RankTwo.Points.Grid.Cone.LocalEquations

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass ValuedField Component Filter Topology Finset
open Module (End)

variable {B : Base} {n : ℕ} {k k' : B.J → ℕ} {ε μ w θ : ℝ} {row col : B.J → Side n} {s t : Finset (Fin n)}

theorem Base.ratio_succ (h : B.Ratio k w) (c : ℕ) : B.Ratio (k · + c) w :=
  add_zero w ▸ B.ratio_add h ((tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp B.tendsto_N)

theorem Base.le_of_ratio (h : B.Ratio k θ) (h' : B.Ratio k' w) (l : θ < w) : ∀ᶠ j in B.𝒱, k j ≤ k' j :=
  (B.eventually_lt h h' l).mono fun _ h => mod_cast h.le

def Side.mass (a : Side n) (s : Finset (Fin n)) : ℕ := #s * a.d / a.ℓ + 1

theorem Side.Good.le_mass {a : Side n} {e p} (h : a.Good e p) : #s * a.d ≤ a.ℓ * a.mass s := (Nat.lt_mul_div_succ _ h.pos).le

variable (s) in
theorem Side.ratio_mass (h : Tendsto (fun j => ((row j).d / (row j).ℓ / B.N j : ℝ)) B.𝒱 (𝓝 ε)) : B.Ratio (fun j => (row j).mass s) (#s * ε) := by
  have h := h.const_mul (#s : ℝ); have k := h.add (tendsto_one_div_atTop_nhds_zero_nat.comp B.tendsto_N)
  refine h.squeeze (add_zero (#s * ε) ▸ k) (fun j => ?_) fun j => ?_ <;>
    simp only [mass, Function.comp, ← mul_div_assoc, ← add_div, ← Nat.cast_mul, ← Nat.floor_div_eq_div (K := ℝ) (_ * _), Nat.cast_succ] <;> gcongr ?_ / _
  exacts [(Nat.lt_floor_add_one _).le, add_le_add_left (Nat.floor_le (by positivity)) _]

variable {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {V : B.J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)]
  [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)] (P : Plot V row col ε μ) {F : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)}

namespace Plot

abbrev At (j : B.J) := Net (B.nat (2 * ε) j) (B.p j) (row j) (col j) (P.Z · · j)

variable (w row col s t) in
def exponent (j : B.J) : ℕ := B.nat w j ⊔ ((row j).mass s ⊔ (col j).mass t)

variable (w s t) in
def eqn (j : B.J) : End (LocalRingAtPrime (B.p j)) (V j) := Classical.epsilon fun F =>
  ∃ h : Nonempty (P.At j), h.some.IsEqn (exponent w row col s t j) s t F

variable (w s t) in
theorem isEqn : ∀ᶠ j in B.𝒱, ∃ h : Nonempty (P.At j), h.some.IsEqn (exponent w row col s t j) s t (P.eqn w s t j) :=
  P.net.mono fun j h => Classical.epsilon_spec (p := fun F => ∃ h : Nonempty (P.At j), h.some.IsEqn (exponent w row col s t j) s t F) <|
    (h.some.exists_isEqn (h.some.row.le_mass.trans (Nat.mul_le_mul_left _ (le_sup_of_le_right le_sup_left)))
      (h.some.col.le_mass.trans (Nat.mul_le_mul_left _ (le_sup_of_le_right le_sup_right)))).imp fun _ k => ⟨h, k⟩

omit [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)] in
include P in
theorem ratio_exponent (h : #s * ε ≤ w) (k : #t * ε ≤ w) : B.Ratio (exponent w row col s t) w := by
  have := P.pos
  simpa [Base.Ratio, exponent, max_div_div_right, h, k] using
    (B.ratio_nat (le_trans (by positivity) h)).max ((Side.ratio_mass s P.ratio_row).max (Side.ratio_mass t P.ratio_col))

end Plot

variable [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V j)] (ψ : Rep K B V S)

theorem Rep.image_le_ball_sup {U X} (r : B.Ratio k θ) (h : ∀ᶠ j in B.𝒱, (F j).range ≤ deep (k j) (B.p j) (V j) ⊔ U j) (l : ψ.space U ≤ X) :
    opImage (ψ.hom F) (ball 0) ≤ ball θ ⊔ sub X := by
  rw [← ψ.mod_range, ← ψ.mod_scalar r]; exact (ψ.mod_mono h).trans ((ψ.mod_sup ..).trans_le (sup_le_sup_left (span_le_iff.1 l) _))

theorem Rep.space_inf_le {Z : Fin n → ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)} : (ψ.space fun j => univ.inf (Z · j)) ≤ univ.inf fun c => ψ.space (Z c) :=
  Finset.le_inf fun _ m => ψ.space_mono (.of_forall fun _ => inf_le m)

theorem Rep.isFunction {Z : Fin n → Fin n → ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)} {p : 0 < ε} (h : ∀ᶠ j in B.𝒱, KeepsKernels (Z · · j) (F j)) :
    IsFunction (ρ := ⟨n, ε, p⟩) (γ := ⟨n, ε, p⟩) S (fun r c => ψ.space (Z r c)) (ψ.hom F) :=
  ⟨ψ.on F, ψ.integral F, fun r c => sub_le_sub_iff_le.1 (by simpa [opImage] using ψ.image_space (h.mono fun _ h => h r c))⟩

namespace Plot

theorem isolates (σ : ∀ j, LocalRingAtPrime (B.p j)) (ratio : B.Ratio k w) (h : ∀ᶠ j in B.𝒱, ∃ N : P.At j, N.IsEqn (k j) ∅ t (F j)) :
    Isolates (ρ := ⟨n, ε, P.pos⟩) (γ := ⟨n, ε, P.pos⟩) S (fun r c => ψ.space (P.Z r c)) (ψ.hom fun j => σ j • F j) w := by
  intro θ (l : ε ≤ θ) _ s (m : #s * ε ≤ _) r _
  have p := P.pos.trans_le l; have q := B.ratio_nat p.le
  have le := B.le_of_ratio (B.ratio_succ (B.ratio_add (Side.ratio_mass s P.ratio_row) (B.ratio_add q (B.ratio_add q q))) 2) (B.ratio_add ratio ratio) (by linarith)
  obtain ⟨G, h⟩ := skolem.1 <| (h.and le).mono fun j ⟨⟨N, h⟩, l⟩ =>
    (h.isolates (s := s) (θ := B.nat θ j) (σ j) N.row.le_mass (by omega) r : ∃ G, KeepsKernels (P.Z · · j) G ∧
      ∀ r' ∈ s, (G - if r' = r then σ j • F j else 0).range ≤ deep (B.nat θ j) (B.p j) (V j) ⊔ univ.inf (P.Z r' · j))
  refine ⟨_, ψ.isFunction (h.mono fun _ => And.left), fun r' m => ?_⟩
  convert ψ.image_le_ball_sup q (h.mono fun _ h => h.2 r' m) ψ.space_inf_le using 2
  split <;> simp [← map_sub, Pi.sub_def]

def cone : Cone K ⟨n, ε, P.pos⟩ ⟨n, ε, P.pos⟩ S μ where
  ker r c := ψ.space (P.Z r c)
  on_ker _ _ := ψ.on_space _
  exc_ker r c := ψ.exc_top_space_eq (T := fun j => Fin ((row j).d * (col j).d) → LocalRingAtPrime (B.p j)) (P.net.mono fun j ⟨N⟩ =>
    have e := (Module.finBasisOfFinrankEq (LocalRingAtPrime (B.p j)) _ (N.finrank_eq r c)).equivFun
    ⟨e ∘ₗ N.eval r c, e.surjective.comp (N.surjective r c), (e.ker_comp _).trans (N.ker_eval r c)⟩) (by simpa using P.ratio)
  eqn s t w := ψ.hom (P.eqn w s t)
  isFunction _ _ := ψ.isFunction ((P.isEqn ..).mono fun _ h => h.2.lifts.keeps)
  value {s t w} h k r c := by
    have z := le_sub_span (ψ.mod (P.Z r c))
    rw [← ψ.mod_range]; split <;> rename_i m
    · simpa using! (ψ.mod_mono ((P.isEqn w s t).mono fun _ h => h.2.range_le m)).trans z
    have e := (P.isEqn w s t).mono fun _ h => h.2.range_sup (not_or.1 m).1 (not_or.1 m).2
    rw [Rep.space, ← sup_eq_right.2 z, ← sup_assoc, ← sup_assoc, ← ψ.mod_scalar (P.ratio_exponent h k), ← ψ.mod_sup, ← ψ.mod_sup,
      le_antisymm (ψ.mod_mono (e.mono fun _ => Eq.le)) (ψ.mod_mono (e.mono fun _ => Eq.ge))]
  rows {t w} h := by
    simpa using P.isolates ψ 1 (P.ratio_exponent (le_trans (by have := P.pos; simp [Axis.mass]; positivity) h) h)
      ((P.isEqn w ∅ t).mono fun _ h => ⟨_, h.2⟩)
  columns {s w} h := by
    simpa [smul_smul, ← mul_pow] using P.swap.isolates ψ (fun j => (-1) ^ exponent w row col s ∅ j)
      (P.ratio_exponent h (le_trans (by have := P.pos; simp [Axis.mass]; positivity) h)) ((P.isEqn w s ∅).mono fun _ h => ⟨_, h.2.swap⟩)

@[simp] theorem cone_ker (r c) : (P.cone ψ).ker r c = ψ.space (P.Z r c) := rfl

end Plot
end RankTwoForms.Points.Grid
