import Gln.GaussianModel.Foundations.Moduli.Germ.FourGermLimit
import Gln.GaussianModel.Foundations.Moduli.Germ.SquareRules
import Gln.GaussianModel.Foundations.Moduli.Germ.Square
import Gln.GaussianModel.Foundations.CodesAndCurves.Growth.Count

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Filter Topology Set Rules GaussianFoundations.Flow MeasureTheory

theorem le_integral {f : line → ℝ} {z h r W b b' : ℝ} (k : Continuous f) (l : b ≤ b') (H : ∀ ξ, θ z h ξ ≠ 0 → r ≤ W * f ξ) :
    r * ((b' - b) * mass (θ z h)) ≤ W * ∫ ξ, ((b' • θ z h) ξ - (b • θ z h) ξ) * f ξ := by
  have p : IsProfile ((b' - b) • θ z h) := profile_θ.smul (sub_nonneg.2 l)
  rw [← mass_smul, mass, ← integral_const_mul, ← integral_const_mul]
  refine (integral_mono (p.2.const_mul r) (p.integrable_mul (k.const_mul W)) fun ξ => ?_).trans_eq (by congr 1; ext; simp; ring)
  by_cases e : θ z h ξ = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_right (H ξ e) (p.1 ξ)

namespace Germs
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {ℓ R a b a' b' o o' : ℝ} {I : Type} {𝒰 : Ultrafilter I} {Ω : I → Lin}
  [∀ n, Tensor (Ω n)] (g : Germs c ℓ 𝒰 Ω) {i j k : Fin 4} {ψ ψ' P B : line → ℝ}

private theorem alg {X : L.Sub Unit} (h : c.square.Alg X := by member) : c.Alg X := h

def E (i j : Fin 4) (ψ : line → ℝ) (a b : ℝ) (n : I) : (Ω n).Sub Unit :=
  g.point n ((g.leg n j).Γ ((g.leg n i).K ψ) ⊓ (g.leg n i).K (a • θ (g.z i) (g.h n i)) ⊓ (g.leg n j).K (b • θ (g.z j) (g.h n j)))

@[simp] theorem E_zero : g.E i j ψ 0 0 = g.D i j ψ := by ext1; simp [E, D]

theorem on_E {S} (m : i ∈ S) (m' : j ∈ S) (n) : On (g.sites S n) (g.E i j ψ a b n) := by
  have := g.sub_sites m n; have := g.sub_sites m' n; exact (g.point n).on alg (by member)

theorem on_D {S} (m : i ∈ S) (m' : j ∈ S) (n) : On (g.sites S n) (g.D i j ψ n) := g.E_zero ▸ g.on_E m m' n

theorem E_le (p : 0 ≤ a) (q : 0 ≤ b) (n) : g.E i j ψ a b n ≤ g.D i j ψ n ⊓ g.x i a n ⊓ g.x j b n := by
  rw [g.x_eq p, g.x_eq q]; exact ((g.point n).inf_le alg alg).trans (inf_le_inf_right _ ((g.point n).inf_le alg alg))

theorem D_anti (p : IsProfile ψ) (q : IsProfile ψ') (l : ψ ≤ ψ') (n) : g.D i j ψ' n ≤ g.D i j ψ n :=
  (g.point n).mono alg alg (Factor.Γ_mono _ (Factor.K_anti _ p q l))

theorem twoLegs (ne : i ≠ j) {n v w} (l : v ≤ (g.leg n i).width) (l' : w ≤ (g.leg n j).width) : c.TwoLegs (g.leg n i) (g.leg n j) v w :=
  ⟨g.isLeg .., g.isLeg .., g.disjoint n ne, l, l'⟩

variable {g} {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] (Λ : Limit 𝒰 (g.floor fun _ => R) α) (p : 0 < R) (ne : i ≠ j)
include p ne

theorem isSquare : IsSquare R (fun a => Λ.lim (g.x i a)) fun b => Λ.lim (g.x j b) := by
  have A i : Antitone fun a => Λ.lim (g.x i a) := fun _ _ l => Λ.mono fun n => g.x_anti i n l
  have Z i : Λ.lim (g.x i 0) = ⊤ := eq_of_le_of_rk_le le_top (by simp [rk_lim_x Λ p i ⟨le_rfl, p.le⟩, Λ.rk_top])
  refine ⟨p, A i, A j, Z i, Z j, fun m m' => ?_⟩
  rw [(isLegs Λ p).indep (lies_lim Λ (g.on_x (mem_singleton i) _)) (lies_lim Λ (g.on_x (mem_singleton j) _)) (disjoint_singleton.2 ne),
    rk_lim_x Λ p i m, rk_lim_x Λ p j m']
  field_simp

variable [Regularity c] (A : Admissible c ℓ (g.z i) (g.z j) o ψ)
include A

theorem law (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (l : b ≤ b') :
    R ^ 2 * exc (Λ.lim (g.E i j ψ 0 b)) (Λ.lim (g.E i j ψ a b) ⊔ Λ.lim (g.E i j ψ 0 b')) ≤ a * (b' - b) := by
  have O {a b} n : On (g.sites ({i, j} : Finset _) n) (g.E i j ψ a b n) := g.on_E (by simp) (by simp) n
  rw [← Λ.lim_sup, ← Finset.card_pair ne]
  refine excess_lim_le Λ p {i, j} O (fun n => Class.sup _ (O n) (O n)) (.of_forall fun h ε q => ?_)
  obtain ⟨w, H⟩ := c.two_legs (max (a * g.μ h i) (b' * g.μ h j)) A.fin (half_pos q)
  have T a b := tendsto_gap₂ A.fin (g.tendsto_width h i) (g.tendsto_width h j) (a * g.μ h i) (b * g.μ h j)
  filter_upwards [g.wider_ge h w, (((T 0 b).add (T a b')).sub ((T a b).add (T 0 b'))).eventually_le_const (u := ε / 2) (by linarith)]
  rintro n W T rfl
  have K {a b} (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) : (g.leg n i).width * (g.leg n j).width * rk (g.E i j ψ a b n) =
      c.square.V ψ ((g.leg n i).width - a * g.μ (g.h n) i) ((g.leg n j).width - b * g.μ (g.h n) j) := by
    rw [E, (g.point n).rk_eq alg, rk_two (g.disjoint n ne) A.fin (profile_θ.smul a₀) (profile_θ.smul b₀), mass_smul, mass_smul]
  have b₁ := b₀.trans l
  have H := H (g.regular n) (g.twoLegs ne le_rfl le_rfl) (le_max_of_le_left (W i)) (profile_θ.smul a₀) (profile_θ.smul b₁)
    (mass_smul.trans_le le_sup_left) (mass_smul.trans_le le_sup_right)
  simp only [Factor.T_width, inf_top_eq, ← g.x_eq a₀, ← g.x_eq b₁] at H
  change _ * exc (g.D i j ψ n ⊓ _ ⊓ _) (g.E i j ψ a b' n) ≤ _ at H
  have M {a b a' b'} (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (l : a ≤ a') (l' : b ≤ b') : g.E i j ψ a' b' n ≤ g.E i j ψ a b n := by
    have K (F : Rules.Factor c.square) {z h} {a b : ℝ} (p : 0 ≤ a) (l : a ≤ b) : F.K (b • θ z h) ≤ F.K (a • θ z h) :=
      F.K_anti (profile_θ.smul p) (profile_θ.smul (p.trans l)) (smul_le_smul_of_nonneg_right l profile_θ.1)
    exact (g.point n).mono alg alg (inf_le_inf (inf_le_inf_left _ (K _ a₀ l)) (K _ b₀ l'))
  have e : rk (g.E i j ψ a b n ⊓ g.E i j ψ 0 b' n) ≤ rk (g.D i j ψ n ⊓ g.x i a n ⊓ g.x j b' n) :=
    rk_mono (inf_le_inf ((g.E_le a₀ b₀ n).trans inf_le_left) ((g.E_le le_rfl b₁ n).trans inf_le_right))
  have := (g.leg n i).width_pos; have := (g.leg n j).width_pos
  rw [Finset.prod_pair ne, Finset.prod_pair ne, excess_of_ge₂ (sup_le (M le_rfl b₀ a₀ le_rfl) (M le_rfl b₀ le_rfl l))]; unfold Cross.gap at T
  linear_combination (g.leg n i).width * (g.leg n j).width * (e.trans (rk_le_rk_add_excess _ (g.E i j ψ a b' n)) -
    rk_sup_add_inf (g.E i j ψ a b n) (g.E i j ψ 0 b' n)) + H + T + K le_rfl b₀ + K a₀ b₁ - K a₀ b₀ - K le_rfl b₁

theorem lead (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (l : b ≤ b') (l' : b' ≤ R) :
    (R - a - o) * (b' - b) ≤ R ^ 2 * exc (Λ.lim (g.E i j ψ a b)) (Λ.lim (g.x j b')) := by
  refine le_of_tendsto ((Continuous.tendsto (f := fun o => (R - a - o) * (b' - b)) (by fun_prop) o).mono_left (nhdsWithin_le_nhds (s := Ioi o)))
    (eventually_nhdsWithin_of_forall fun e lt => ?_)
  rw [← Finset.card_pair ne]
  refine le_pow_mul_excess_lim Λ p {i, j} (g.on_E (by simp) (by simp)) (g.on_x (by simp) _) ((eventually_short i j (A.exists_small g.pos a₀ lt)).mono fun h S ε q => ?_)
  have Θ i {a : ℝ} (p : 0 ≤ a) : IsProfile (a • θ (g.z i) (h i)) := profile_θ.smul p
  have b₁ := b₀.trans l
  obtain ⟨v, H⟩ := c.two_legs (max (a * g.μ h i) (b * g.μ h j)) A.fin (half_pos q)
  obtain ⟨w, K⟩ := c.leading_one A.fin (Θ i a₀) (Θ j b₀) (Θ j b₁) (smul_le_smul_of_nonneg_right l profile_θ.1) (lt_add_one _) (half_pos q)
  filter_upwards [g.wider_ge h v, g.wider_ge h w, g.wider_ge h (comass ψ + mass (b' • θ (g.z j) (h j)) + 1), g.wider_ge h (a * g.μ h i + mass ψ + R * g.μ h i)]
  rintro n V W W' W'' rfl
  have H := H (g.regular n) (g.twoLegs ne le_rfl le_rfl) (le_max_of_le_left (V i)) (Θ i a₀) (Θ j b₀) (by simp) (by simp)
  have K := K (C := g.x i R n) (g.regular n) (g.twoLegs ne le_rfl le_rfl) (W' j) (le_max_of_le_left (W i))
    ((g.point n).on alg (Factor.on_K' _ (g.disjoint n ne).subset_compl_right))
  grw [← le_integral (r := (R - (a + e)) * g.μ (g.h n) i) (continuous_excess₃ ((g.point n).continuous (fun _ => alg)
    ((continuous_K _ (Θ i a₀) A.profile).inf continuous_const)) continuous_const) l fun ξ m => by
      grw [g.x_eq p.le, ← (S m).mass_mul_le_width_mul_excess (g.regular n) (g.free n) (g.isLeg n i) p.le (by simpa [mass_add (Θ i a₀) (A.profile.shift ξ)] using W'' i) le_rfl]
      exact mul_le_mul_of_nonneg_right le_sup_left (g.μ_pos n i).le] at K
  simp only [Factor.T_width, inf_top_eq, ← g.x_eq a₀, ← g.x_eq b₀, ← g.x_eq b₁] at H K
  change _ * exc (g.D i j ψ n ⊓ _ ⊓ _) (g.E i j ψ a b n) ≤ _ at H
  change _ ≤ _ * exc (g.D i j ψ n ⊓ _ ⊓ _) _ at K
  have := (g.leg n i).width_pos; have := (g.leg n j).width_pos; have : g.x j R n ≤ g.x j b' n := g.x_anti j n l'
  rw [Finset.prod_pair ne, Finset.prod_pair ne, Finset.sup_insert, Finset.sup_singleton, sup_left_comm, sup_eq_left.2 this]
  linear_combination H + K + (g.leg n i).width * (g.leg n j).width * excess_triangle₄ (g.D i j ψ n ⊓ g.x i a n ⊓ g.x j b n) (g.E i j ψ a b n) (g.x i R n ⊔ g.x j b' n)

theorem leads : Leads R (fun a => Λ.lim (g.x i a)) (fun b => Λ.lim (g.x j b)) o fun a b => Λ.lim (g.E i j ψ a b) := by
  refine ⟨isSquare Λ p ne, A.nonneg, fun a₀ b₀ => ?_, fun a₀ b₀ a₁ b₁ l => ?_, law Λ p ne A, lead Λ p ne A⟩
  · have := g.E_le (i := i) (j := j) (ψ := ψ) a₀ b₀
    simp only [le_inf_iff, forall_and, E_zero] at this ⊢; exact ⟨⟨Λ.mono this.1.1, Λ.mono this.1.2⟩, Λ.mono this.2⟩
  rw [← Λ.lim_sup]
  refine Λ.le (((tendsto_pi_nhds.2 g.shrinks).eventually (eventually_short i j (A.exists_fits a₁ b₁ l))).mono fun n f => le_sup_of_le_left ?_)
  have d := g.disjoint n ne
  rw [g.x_eq (add_nonneg a₀ a₁), g.x_eq (add_nonneg b₀ b₁), add_smul, add_smul,
    ← (SmoothCurve.map_sup_iff (g.point n) alg alg).2 ((g.point n).map_inf_of_indep alg alg (g.leg n i).indep)]
  exact (g.point n).mono alg alg (Factor.triangle d A.fin.1 (profile_θ.smul a₁) (profile_θ.smul b₁) f (profile_θ.smul a₀) (profile_θ.smul b₀))

theorem three (kj : k ≠ j) (ik : i ≠ k) (A' : Admissible c ℓ (g.z k) (g.z j) o' ψ') (fP : c.square.Fin P) (fB : c.square.Fin B)
    (fits : Fits c.square.box ψ P (line.adj B)) (b₀ : 0 ≤ b) (l : b ≤ R) : max (R - o) 0 * max (R - o') 0 * b ≤
      R ^ 3 * exc (Λ.lim (g.D i j ψ) ⊓ Λ.lim (g.D k j ψ') ⊓ (Λ.lim (g.D i k P) ⊔ Λ.lim (g.D k j (ψ' + B)))) (Λ.lim (g.x j b)) := by
  refine le_of_tendsto ((Continuous.tendsto' (f := fun e => max (R - (o + e)) 0 * max (R - (o' + e)) 0 * b) (by fun_prop) 0 _ (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun e (lt : 0 < e) => ?_)
  let X n := g.D i j ψ n ⊓ g.D k j ψ' n ⊓ (g.D i k P n ⊔ g.D k j (ψ' + B) n)
  have m : i ∉ ({k, j} : Finset _) := by simp [ne, ik]
  refine .trans (b := R ^ Finset.card {i, k, j} * exc (Λ.lim X) (Λ.lim (g.x j b))) ?_ (by
    rw [Finset.card_insert_of_notMem m, Finset.card_pair kj, ← Λ.lim_sup]; gcongr
    refine le_inf (le_inf ?_ ?_) ?_ <;> refine Λ.mono fun n => ?_ <;> dsimp only [X] <;> order)
  refine le_pow_mul_excess_lim Λ p {i, k, j} (fun n => by dsimp only [X]; in_class <;> exact g.on_D (by simp) (by simp) n) (g.on_x (by simp) _) ?_
  filter_upwards [eventually_short i j (A.exists_small g.pos le_rfl (lt_add_of_pos_right o lt)),
    eventually_short k j (A'.exists_small g.pos le_rfl (lt_add_of_pos_right o' lt))] with h S S' ε q
  simp only [zero_add, zero_smul] at S S'
  have Θ {a : ℝ} (p : 0 ≤ a) : IsProfile (a • θ (g.z j) (h j)) := profile_θ.smul p
  obtain ⟨v, hv⟩ := exists_gt (max (mass P) (mass ψ + R * g.μ h i))
  obtain ⟨w₀, K⟩ := c.leading_two v (mass ψ' + R * g.μ h k) A.fin A'.fin (Θ le_rfl) (Θ b₀) (smul_le_smul_of_nonneg_right b₀ profile_θ.1) (half_pos q)
  obtain ⟨w, hw⟩ := exists_gt (max (mass (line.adj (ψ' + B))) w₀); rw [max_lt_iff] at hv hw
  have T := (((Cross.tendsto_gap fP hv.1).const_mul (w - mass (line.adj (ψ' + B)))).add
    ((Cross.tendsto_gap (Cross.fin_add A'.fin fB).adj hw.1).const_mul (v - mass P))).comp ((g.tendsto_width h k).atTop_div_const two_pos)
  filter_upwards [g.wider_ge h v, g.wider_ge h w, g.wider_ge h (mass ψ' + R * g.μ h k), T.eventually_le_const (u := ε / 2) (by linarith)]
  rintro n V W V' T' rfl
  have d₁ := g.disjoint n kj; have d₂ := g.disjoint n ne; have d₃ := g.disjoint n ik
  have T := (turn d₁ d₂ d₃ A'.fin fB A.fin fP fits hv.1 (V i) hw.1 (W j)).trans T'
  have O {S} {Y : L.Sub Unit} (a : c.square.Alg Y) (o : On S Y) : On S (g.point n Y) := (g.point n).on a o
  have K := K (C := g.x i R n ⊔ g.x k R n) (g.regular n) (g.twoLegs ne (V i) (W j)) (g.twoLegs kj (V' k) (W j)) d₃ hw.2.le
    (Class.sup _ (O (by member) (by member)) (O (by member) (by member)))
  have C (F : Rules.Factor c.square) {ψ} (p : IsProfile ψ) w : Continuous fun ξ => g.point n (F.K (line.shift ξ ψ) ⊓ F.T w) :=
    (g.point n).continuous (fun _ => alg) (by simpa using (continuous_K F .zero p).inf continuous_const)
  grw [← le_integral (r := max (R - (o + e)) 0 * g.μ (g.h n) i * (max (R - (o' + e)) 0 * g.μ (g.h n) k))
    (continuous_excess₃ ((C _ A.profile _).inf (C _ A'.profile _)) continuous_const) b₀ fun ξ m => by
      rw [g.x_eq p.le, g.x_eq p.le, Probe.Growth.excess_inf_sup_eq_mul₄ (S := (g.leg n i).sites) (O (by member) (by member)) (O (by member) (by member))
        (O (by member) (by member)) (O (by member) (by member)), mul_mul_mul_comm (g.leg n i).width]
      exact mul_le_mul ((S m).mass_mul_le_width_mul_excess (g.regular n) (g.free n) (g.isLeg n i) p.le (by simpa using hv.2.le) (V i))
        ((S' m).mass_mul_le_width_mul_excess (g.regular n) (g.free n) (g.isLeg n k) p.le (by simp) (V' k)) (mul_nonneg le_sup_right (g.μ_pos n k).le)
        (mul_nonneg (g.leg n i).width_pos.le (exc_nonneg ..))] at K
  rw [zero_smul, Factor.K_zero, PPoint.map_top, inf_top_eq, ← g.x_eq b₀] at K
  set Y := (g.leg n j).Γ ((g.leg n i).K ψ) ⊓ (g.leg n j).Γ ((g.leg n k).K ψ') ⊓ (g.leg n i).T v ⊓ (g.leg n k).T _ ⊓ (g.leg n j).T w with hY
  have a : c.square.Alg Y := by rw [hY]; member
  have := (g.leg n i).width_pos; have := (g.leg n j).width_pos; have := (g.leg n k).width_pos
  have T : (g.leg n i).width * (g.leg n k).width * (g.leg n j).width * exc (g.point n Y) (X n) ≤ ε / 2 := by
    have l : g.point n Y ≤ g.D i j ψ n ⊓ g.D k j ψ' n := le_inf ((g.point n).mono a alg (by order)) ((g.point n).mono a alg (by order))
    grw [← T]; gcongr _ * ?_; dsimp only [X]
    grw [excess_inf_le₂, excess_eq_zero₂.2 l, zero_add, D, D, ← (g.point n).map_sup ((g.leg n k).const_Γ _) ((g.leg n j).const_Γ _), (g.point n).exc_point_le₂ a alg]
    exact excess_mono₃ (by order) le_rfl
  have : g.x j R n ≤ g.x j b n := g.x_anti j n l
  rw [Finset.prod_insert m, Finset.prod_insert m, Finset.prod_pair kj, Finset.prod_pair kj,
    show g.x j b n ⊔ Finset.sup {i, k, j} (g.x · R n) = g.x i R n ⊔ g.x k R n ⊔ g.x j b n by simp only [Finset.sup_insert, Finset.sup_singleton]; order]
  linear_combination K + T + (g.leg n i).width * (g.leg n k).width * (g.leg n j).width * excess_triangle₄ (g.point n Y) (X n) (g.x i R n ⊔ g.x k R n ⊔ g.x j b n)

end Germs
end GaussianFoundations.Moduli.Germ
