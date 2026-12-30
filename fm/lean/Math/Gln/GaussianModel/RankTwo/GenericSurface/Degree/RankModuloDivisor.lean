import Gln.GaussianModel.RankTwo.GenericSurface.Degree.PolynomialRank
import Gln.GaussianModel.RankTwo.GenericSurface.Degree.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Primes

noncomputable section
namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Filter Finset
open GaussianFoundations.Motives (Qbar)
open Planes.Degree (Divides)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι] (F : Frame W (.N τ)) {V : L.Div} {v n t θ ε δ : ℝ}
  {T : τ → ℤ[X] → ℤ[X]} {Z : Finset ℤ} {e : τ → ℕ}

def admissibleAction : Act τ L := ⟨Adm, F.toActs, id⟩

def residues (m : Modulus W V) : Act τ (Red V) :=
  ⟨W.Integral V, F.mod V, fun a => AllFields.integral_of_isIntegral (Planes.Degree.infty_inf m) a (.of_forall fun _ => isIntegral_intCast _)⟩

theorem kills {a : ℤ} (m : Modulus W V) (o : a ≠ 0) (r : (Width.N τ).Ratio e θ) (d : Divides W V θ a) : (residues F m).Kills (a ^ e ·) := by
  refine fun v n T t H => F.mod_eq_zero _ _ m.1 (entries_mat fun j k l l' => ?_)
  replace H : ∀ᶠ i in τ.𝒰, (a : Qbar) ^ e i * ((T i (X ^ k i)).coeff (j i) / a ^ e i : ℤ) = (T i (X ^ k i)).coeff (j i) := by
    filter_upwards [H, l, l'] with i h l l' using mod_cast Int.mul_ediv_cancel' (dvd_coeff (h _ l') l)
  refine ((d r).mul_right ((residues F m).int ?_)).congr H
  exact ((Adm.pow a⁻¹ (.of_ratio r)).mul (t.adm j l')).congr (H.mono fun i h => by rw [← h]; simp [o])

theorem kills_prime (p : RayPrime) (o : 0 < θ) : (residues F (modulus_power (p := p) o)).Kills ((p : ℕ) ^ dim θ ·) :=
  kills F _ (mod_cast p.2.ne_zero) (ratio_dim o.le) fun _ r => by
    simpa using AllFields.vanishes_prime_pow p.rat r (power_nonneg o.le) (power_le o.le)

theorem lifts (m : Modulus W V) (t : Tame T) : Lifts V ((admissibleAction F).op (ι := ι) v n T) ((residues F m).op v n T) := by
  unfold Act.op; exact .comp (.ofMat _) (.comp (.pi fun _ => (F.red_graph _ _ ((residues F m).entries t)).le) (.ofMat _))

theorem hasMap_op_of_tame (t : Tame T) : Bdl.HasMap ((admissibleAction F).op (ι := ι) v n T) := by unfold Act.op; exact (F.bdl_hasMap_op _ _ ((admissibleAction F).entries t)).left

theorem mor_op {b : ℕ} (o : 0 < b) (r : (Width.N τ).Ratio e t) (H : ∀ i, ∀ k < dim v i, major 1 (T i (X ^ k)) ≤ b ^ e i) :
    ((admissibleAction F).op (ι := ι) v n T).Mor 0 fun _ => (t * Real.log b) • W.infty := by
  have := F.mor (space v) (space n) (entries_mat (T := T) fun j k _ l => .int (c := b) (by positivity) r (l.mono fun i l => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast le_major.trans (H i _ l)))
  unfold Act.op; exact .comp (.ofMat (.const _ _)) (.comp (.pi (D := 0) fun _ => this) (.ofMat (.const _ 0)))

theorem mor_jet (p : 0 ≤ v) {z : ℤ} {b : ℕ} (l : z.natAbs < b) : ((admissibleAction F).jet (ι := ι) v n z).Mor 0 fun _ => (v * Real.log b) • W.infty :=
  mor_op F l.pos (ratio_dim p) fun i k h => by grw [taylor_X_pow, major_pow, major_line]; gcongr <;> omega

structure Clear (A : L.Sub ι) : Prop where
  bdl : Bdl A
  on : On F.sitesᶜ A

theorem clear_top : Clear F (⊤ : L.Sub ι) := ⟨Class.top _, Class.top _⟩

theorem neutral_polys : Neutral ((admissibleAction F).polys v (⊤ : L.Sub ι)) := by unfold Act.polys; exact Neutral.tens (F.neutral_sub _) Neutral.top

theorem rk_space (p : 0 ≤ n) : rk ((admissibleAction F).acts.sub (space n)) = n := Acts.rk_sub _ _ (by simpa only [Fintype.card_fin] using ratio_dim (τ := τ) p)

variable {F}

namespace Clear
variable {A B : L.Sub ι} (a : Clear F A) (b : Clear F B) (m : Modulus W V) (p : 0 ≤ n)
include a

theorem stable : (admissibleAction F).acts.Stable A := F.stable a.on
theorem stable_mod : (residues F m).acts.Stable (red V A) := F.stable_mod (On.redOn a.on)
theorem indep : Indep ((admissibleAction F).acts.sub (space n)) A := On.indep_compl (F.on_sub _) a.on
theorem bdl_ints_polys : Bdl ((admissibleAction F).polys n A) := by unfold Act.polys; exact Bdl.tens (F.neutral_sub _).1 a.bdl
theorem red_polys : red V ((admissibleAction F).polys n A) = (residues F m).polys n (red V A) := by
  unfold Act.polys; rw [red_tens a.indep]; exact congrArg (Lin.Sub.tens · _) (F.red_sub _)

theorem cancel {g : ℤ[X]} {y} (o : g.coeff 0 ≠ 0) (s : Short e) (t : Tame T) :
    (admissibleAction F).op v n (fun i f => g ^ e i * T i f) y ∈ (admissibleAction F).polys n A → (admissibleAction F).op v n T y ∈ (admissibleAction F).polys n A :=
  Act.Kills.cancel (a := 0) (d := fun _ => 1) o (Act.kills_zero _) (.const 1) s (fun _ => Adm.pow _) (by simp) a.stable t

include p
theorem rk_polys : rk ((admissibleAction F).polys n A) = n * rk A := by rw [Act.polys, rk_tens a.indep, rk_space F p]
theorem ht_polys : ht ((admissibleAction F).polys n A) = n * ht A := by
  have : Neutral ((admissibleAction F).acts.sub (space n)) := F.neutral_sub _
  simp [Act.polys, ht_tens this.1 a.bdl a.indep, rk_space F p, this.2]

include b
theorem dist_polys : dist ((admissibleAction F).polys n A) ((admissibleAction F).polys n B) = n * dist A B := by
  unfold Act.polys; rw [dist_tens_right a.indep b.indep, rk_space F p]

theorem rankModulo_residues_polys_le_distAt : exc ((residues F m).polys n (red V A)) ((residues F m).polys n (red V B)) ≤ n * distAt V A B := by
  grw [excess_le_dist₂, ← a.red_polys, ← b.red_polys, ← distAt_eq m.1]
  unfold Act.polys; rw [distAt_tens_right m.1 a.indep b.indep, rk_space F p]

end Clear

theorem red_polys_top (m : Modulus W V) : red V ((admissibleAction F).polys n (⊤ : L.Sub ι)) = (residues F m).polys n ⊤ := by rw [(clear_top F).red_polys m, Lax.map_top]

variable {A : ℤ → L.Sub ι} (c : ∀ z, Clear F (A z)) (m : Modulus W V)
include c

theorem bdl_ints_kern : Bdl ((admissibleAction F).kern v n Z A) := Bdl.inf (neutral_polys F).1 (Bdl.finsetInf fun z _ => (hasMap_op_of_tame F (.taylor z)).preimage (c z).bdl_ints_polys)

theorem mod_le_rank : (residues F m).rank v n Z (fun z => red V (A z)) ≤ (admissibleAction F).rank v n Z A := by
  refine (excess_mono₃ (red_polys_top m).ge (le_inf ?_ (Finset.le_inf fun z i => ?_))).trans ((red V).excess_spec_le ..)
  · grw [Act.kern, inf_le_left, red_polys_top m]
  · grw [Act.kern, inf_le_right, inf_le i, (lifts F m (.taylor z)).preimage, (c z).red_polys m]

omit c in
theorem rank_le_mod {A : Leg → ℤ → L.Sub ι} (c : ∀ t z, Clear F (A t z)) (h : ∀ z, ∃ C : ℝ, ∀ t, ht (A t z) ≤ C * t) (p : 0 ≤ v) (q : 0 ≤ n) (e : 0 < ε) :
    ∀ᶠ x in mostly W, ∀ B : ℤ → L.Sub ι, (∀ z, Clear F (B z)) → (∀ z ∈ Z, distAt x.V (A x.t z) (B z) ≤ δ) →
      (admissibleAction F).rank (x.t * v) (x.t * n) Z (A x.t) ≤ (residues F x.modulus).rank (x.t * v) (x.t * n) Z (fun z => red x.V (B z)) + x.t * (ε + #Z * n * δ) := by
  choose C h using h
  obtain ⟨b, big⟩ := (Z.eventually_all.2 fun z _ => eventually_gt_atTop z.natAbs).exists
  refine (mostly_le (f := fun x => ((admissibleAction F).rank (x.t * v) (x.t * n) Z (A x.t) - (residues F x.modulus).rank (x.t * v) (x.t * n) Z fun z => red x.V (A x.t z)) / x.t)
    (v * Real.log b * (v * Nat.card ι) + n * ∑ z : Z, C z) e fun t J _ V m d => ?_).mono fun ⟨t, V, m⟩ l B c' d => ?_
  all_goals have o := t.pos
  · have key {L : Lin} [Ranked L] (𝒜 : Act τ L) (A : ℤ → L.Sub ι) {v n} :
        exc ((Lin.Map.tuple fun z : Z => 𝒜.jet v n z).image (𝒜.polys v ⊤)) (.pi fun z : Z => 𝒜.polys n (A z)) = 𝒜.rank v n Z A := by
      rw [excess_image_eq_preimage, Act.rank, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; ext; simp [Act.kern]
    have := zeros_le (u := .tuple fun z : Z => (admissibleAction F).jet (t * v) (t * n) z) (.tuple fun z => mor_jet F (by positivity) (big z z.2)) (by positivity) m d
      (fun j => .tuple fun z => lifts F (m j) (.taylor z)) (neutral_polys F).1 (Bdl.pi fun z : Z => (c t z).bdl_ints_polys)
    simp only [Lax.map_pi, red_polys_top (m _), (c _ _).red_polys (m _), key _ (A t), key _ fun z => red _ (A t z), (neutral_polys F).2,
      ht_pi fun z : Z => (c t z).bdl_ints_polys, (c _ _).ht_polys (mul_nonneg o.le q)] at this
    simp only [← mul_div_assoc, ← sum_div]
    grw [div_le_iff₀ o, this, ← ht_nonneg (Bdl.sup ((Class.HasMap.tuple fun z : Z => hasMap_op_of_tame F (.taylor z)).image (neutral_polys F).1)
      (Bdl.pi fun z : Z => (c t z).bdl_ints_polys)), Act.rank, excess_le_rk₂, Act.rk_polys_top _ (by positivity), ← mul_sum, sum_le_sum fun (z : Z) _ => h z t, ← sum_mul]
    linarith
  · dsimp only at l d ⊢
    suffices (residues F m).rank (t * v) (t * n) Z (fun z => red V (A t z)) ≤ (residues F m).rank (t * v) (t * n) Z (fun z => red V (B z)) + ∑ z ∈ Z, t * n * δ by
      rw [sum_const, nsmul_eq_mul] at this; linarith [(div_le_iff₀ o).1 l]
    refine (excess_triangle₄ _ _ _).trans (add_le_add le_rfl ?_)
    grw [Act.kern, Act.kern, excess_inf_inf, excess_self₃, zero_add, exc_finsetInf_le_sum₂]
    gcongr with z i
    grw [Lin.Map.excess_preimage_le₄, (c' z).rankModulo_residues_polys_le_distAt (c t z) m (by positivity), distAt_comm m.1, d z i]

end RankTwoForms.Degree
