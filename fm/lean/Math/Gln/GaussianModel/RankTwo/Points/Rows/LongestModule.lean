import Gln.GaussianModel.RankTwo.Points.Rows.Discs
import Gln.GaussianModel.RankTwo.Points.Rows.SheetTransfer
import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations Maass Planes Filter Finset Lin.Sub Lattices
open GaussianFoundations.Motives (Qbar on_redAt)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {α : Type} {ε θ k E : ℝ} {p : RayPrime} {z : Qbar}

theorem _root_.RankTwoForms.Points.OnRow.exists_powers (h : OnRow p z) : ∃ c, Powers (IntegralAtPrime W p) c ∧ z = intEmb p.gen * c :=
  let ⟨m, _, n, e⟩ := h; ⟨_, (powers_intEmb m).mul (powers_intEmb_inv n), e.trans (mul_div_assoc ..)⟩

theorem sum_iSup_le {ι : α → Type} [∀ a, Nonempty (ι a)] {s : Finset α} {f : ∀ a, ι a → ℝ} (h : ∀ x : ∀ a, ι a, ∑ a ∈ s, f a (x a) ≤ E) :
    ∑ a ∈ s, ⨆ i, f a i ≤ E := le_of_forall_pos_le_add fun η o => by
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt o #s
  choose x m using fun a => exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, f a i) o)
  have := (sum_le_sum fun a _ => (m a).le).trans (h x)
  simp at this; linarith

namespace Depth
variable [Sheaves L] [Places L] (D : Depth W) {Y Z : D.lin.Sub Unit}

theorem inDisc (h : OnRow D.p z) (o : 0 ≤ θ) (l : D.Θ ≤ θ * Q.scale) (j : ℕ) : InDisc (D.acts Φ) j θ (z + j) := by
  obtain ⟨c, k, rfl⟩ := h.exists_powers (W := W)
  exact ⟨((powers_intEmb _).mul k).add (.nat j), by simpa using D.kills_gen Φ o l k⟩

open Classical in
theorem spread_range : D.Spread (univ.image fun j : Fin D.p => (j.1 : Qbar)) := by
  refine ⟨by simp, ?_⟩
  simp only [coe_image]
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ n
  exact ⟨n, by simpa using powers_inv (W := W) (p := D.p) (u := a.1 - b.1) fun h => n (by simp [(Nat.modEq_iff_dvd.2 h).eq_of_lt_of_lt b.2 a.2])⟩

theorem spread_roots {U : Finset Qbar} {n : ℕ} (d : ¬(D.p : ℕ) ∣ n + 1) (h : ∀ z ∈ U, z ^ (n + 1) = 1) : D.Spread U := by
  have i (z) (m : z ∈ U) : IsIntegral ℤ z := .of_pow n.succ_pos (h z m ▸ isIntegral_one)
  refine ⟨fun z m => .of_isIntegral (i z m), fun a u b v ne => ⟨ne, ?_⟩⟩
  obtain ⟨x, e⟩ : ∃ x, x = a * b ^ n := ⟨_, rfl⟩
  have o : x ^ (n + 1) = 1 := by rw [e, mul_pow, pow_right_comm, h a u, h b v]; simp
  have l : x - 1 = (a - b) * b ^ n := by linear_combination e + h b v
  have s (m : ℕ) : (x - 1) * ∑ i ∈ range m, i * x ^ i = m * x ^ m - x * ∑ i ∈ range m, x ^ i := by
    induction m with
    | zero => simp
    | succ m k => rw [sum_range_succ, sum_range_succ]; push_cast; linear_combination k
  have s := s (n + 1)
  rw [geom_sum_eq fun k => ne (by linear_combination b * (k - e) - a * h b v), o, l] at s
  have := (Powers.of_isIntegral (((i b v).pow n).mul (IsIntegral.sum (s := range (n + 1)) (fun i : ℕ => i * x ^ i) fun j _ =>
    (isIntegral_natCast j).mul ((e ▸ (i a u).mul ((i b v).pow n)).pow j)))).mul (powers_inv (W := W) (p := D.p) (u := (n + 1 : ℕ)) (mod_cast d))
  convert this using 1
  exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← mul_assoc, s]; simp [Nat.cast_add_one_ne_zero])

variable (Φ) in
structure IsBound (A : G → Qbar → L.Sub Unit) (Y Z : D.lin.Sub Unit) (ε t : ℝ) (n : ℕ) (φ : Lattices.Lat × Lattices.Lat → ℝ) : Prop where
  measurable : Measurable φ
  mem (x) : φ x ∈ Set.Icc 0 t
  reduced (inv : Invariant A) (g : G) : φ (farLine D.p g, g) = t ∨ ∃ (N j : ℕ) (B γ γ' : _), n * ε + t ≤ Nat.card (Fin N) ∧ Moves W D.p A g B j γ γ' ∧
    ∀ S, #S ≤ n → exc (Y.pow (Fin N)) (Z.pow _ ⊔ D.ideal Φ _ ε t (A B) S j) ≤ φ (farLine D.p g, g)

variable {A : G → Qbar → L.Sub Unit} {n : ℕ} (a : ∀ B z, On Φ.sitesᶜ (A B z)) (y : On Φ.sitesᶜ Y) (hz : On Φ.sitesᶜ Z) (e : 0 ≤ ε) (o : 0 ≤ θ)
include a y hz e o

variable {D} in
theorem IsBound.zeros_le {φ} (h : D.IsBound Φ A Y Z ε (ε + θ) n φ) (inv : Invariant A) (deep : D.Θ ≤ θ * Q.scale) (g : G) (κ : Type) [Finite κ] {s : Finset α} {c}
    (l : ε + θ ≤ Nat.card κ) (card : #s ≤ n) (row : ∀ j, OnRow D.p (c j)) :
    exc (Y.pow κ) (Z.pow κ ⊔ zeros κ (D.acts Φ) ε s c fun j => D.red (onFar D.p A g (c j))) ≤ φ (farLine D.p g, g) := by
  classical
  have disc (j) (m : j ∈ s) : InDisc (D.acts Φ) 0 θ (c j) := by simpa using D.inDisc (Φ := Φ) (row j) o deep 0
  obtain k | ⟨N, j, B, γ, γ', big, moves, k⟩ := h.reduced inv g
  · rw [k]; exact excess_zeros_le .zero e o disc ..
  choose w r rel eq using fun j => moves.row _ (row j)
  refine (excess_zeros_moebius moves.powers moves.powers' moves.inv .zero (.nat j) e o l (le_of_add_le_of_nonneg_right big (by positivity))
    disc (fun i _ => D.inDisc (r i) o deep j) (fun i _ => (rel i).symm.trans (mul_comm ..)) (fun _ => D.stable Φ (on_redAt (a ..))) (D.stable Φ y)
    (D.stable Φ hz)).trans ((excess_mono₃ le_rfl (sup_le_sup_left ?_ _)).trans (k (s.image (w · + j)) (card_image_le.trans card)))
  refine sup_le (ker_rem_le (.nat j) e o fun i _ => D.inDisc (r i) o deep j)
    ((red_le_van (forall_mem_image.2 fun i _ => (D.inDisc (Φ := Φ) (r i) o deep j).1) subset_rfl).trans_eq ?_)
  simp only [van, zeros, inf_image, Function.comp_def, id, eq]

omit a y hz in
theorem exists_isBound {N : ℕ} (l : n * ε + (ε + θ) ≤ N) {f : Fin D.p → G → ℝ} (m : ∀ j, Measurable (f j)) (b : ∀ j B, f j B ∈ Set.Icc 0 (ε + θ))
    (h : ∀ (j : Fin D.p) B S, #S ≤ n → exc (Y.pow (Fin N)) (Z.pow _ ⊔ D.ideal Φ _ ε (ε + θ) (A B) S j.1) ≤ f j B) :
    ∃ φ, D.IsBound Φ A Y Z ε (ε + θ) n φ ∧ ∀ Λ j, φ (Λ, neighbourLattice₂ D.p Λ (some j)) = f j (basis Λ) := by
  classical
  let F (Λ) (j : Option (Fin D.p)) := j.elim (ε + θ) (f · (basis Λ))
  let φ (x : Lattices.Lat × Lattices.Lat) := ∑ j, if x.2 = neighbourLattice₂ D.p x.1 j then F x.1 j else 0
  have eq (Λ j) : φ (Λ, neighbourLattice₂ D.p Λ j) = F Λ j := by simp [φ, (neighbour_injective₂ D.p Λ).eq_iff, -Fintype.sum_option]
  refine ⟨φ, ⟨measurable_sum _ fun j _ => .ite (measurableSet_eq_fun measurable_snd (by fun_prop)) ?_ measurable_const, fun ⟨Λ, Λ'⟩ => ?_, ?_⟩,
    fun _ _ => eq ..⟩
  · cases j; exacts [measurable_const, (m _).comp (by fun_prop)]
  · by_cases! k : ∃ j, Λ' = neighbourLattice₂ D.p Λ j
    · obtain ⟨_ | j, rfl⟩ := k <;> rw [eq]; exacts [⟨add_nonneg e o, le_rfl⟩, b ..]
    · simpa [φ, k] using add_nonneg e o
  intro inv g
  obtain ⟨j, r⟩ := mem_range_neighbour_symm D.p ((mem_range_neighbour₂ D.p).2 ⟨g * fricke, mk_mul_fricke g, show _ = farLine D.p g from mk_fricke_heckeMatrix ..⟩)
  rw [← r, eq]
  obtain _ | j := j
  · exact .inl rfl
  obtain ⟨γ, γ', k⟩ := inv.exists_moves (W := W) (j := j) (mk_basis _) r
  exact .inr ⟨N, j, _, γ, γ', by simpa, k, h j _⟩

theorem exists_error {b q : ℕ} {u δ : ℝ} (c : ∀ z, Continuous (A · z)) (l : ε + θ ≤ q * ε) (l' : q * ε ≤ u + δ) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hk : 0 ≤ k)
    (kill : (D.scalar Φ k).image Y ≤ Z) (hE : 0 ≤ E) : ∃ φ, D.IsBound Φ A Y Z ε (ε + θ) n φ ∧ ∀ Λ, GoodLine Φ (A (basis Λ)) ε E b (D.p * (n + q)) →
      ∑ j, (slopes D.p fun i => (φ (Λ, neighbourLattice₂ D.p Λ j) - u * exc Y (Z ⊔ D.red (A (basis Λ) (gaussRoot D.p ^ i))))⁺) ≤
        k * Q.scale / D.Θ * E + (D.p : ℕ) * δ + (ε + θ) + (b + D.p * q : ℕ) / (D.p.1 ^ D.p.1 : ℕ) * ((D.p : ℕ) * (ε + θ)) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge (max (n * ε + (ε + θ)) ((D.p : ℕ) * q * ε))
  let X := {S : Finset Qbar // #S ≤ n}
  have : Nonempty X := ⟨∅, by simp⟩
  let f (j B) (S : X) := exc (Y.pow (Fin N)) (Z.pow _ ⊔ D.ideal Φ _ ε (ε + θ) (A B) S.1 j)
  have le (j : ℕ) (B S) : f j B S ≤ ε + θ := excess_le_of_ker_le (.nat j) (add_nonneg e o) (le_sup_of_le_right le_sup_left)
  have bdd (j : ℕ) (B) : BddAbove (.range (f j B)) := ⟨_, Set.forall_mem_range.2 (le j B)⟩
  obtain ⟨φ, h, eq⟩ := D.exists_isBound (Φ := Φ) (A := A) (Y := Y) (Z := Z) e o (le_of_max_le_left hN) (f := fun j B => ⨆ S, f j.1 B S)
    (fun j => (lowerSemicontinuous_ciSup (bdd j) fun S => (continuous_excess₃ continuous_const (continuous_const.sup (continuous_const.sup (D.red.continuous.comp
      (.finset_inf_apply fun z _ => (Lin.Map.continuous_preimage _).comp (by have := c z; fun_prop)))))).lowerSemicontinuous).measurable)
    (fun j B => ⟨Real.iSup_nonneg fun _ => exc_nonneg .., ciSup_le (le j B)⟩) fun j B S u => le_ciSup (bdd j B) ⟨S, u⟩
  refine ⟨φ, h, fun Λ good => ?_⟩
  have inj : Function.Injective fun j : Fin D.p => (j.1 : Qbar) := Nat.cast_injective.comp Fin.val_injective
  have card : #(univ.image fun j : Fin D.p => (j.1 : Qbar)) = D.p := by simp [card_image_of_injective _ inj]
  obtain ⟨T, t, main⟩ := exists_sum_le (κ := Fin N) (card ▸ good) D.spread_range
    (D.spread_roots (U := (range (D.p.1 ^ D.p.1)).image (gaussRoot D.p ^ ·)) (n := D.p.1 ^ D.p.1)
      (by rw [Nat.dvd_add_right (dvd_pow_self _ D.p.2.ne_zero)]; exact D.p.2.not_dvd_one)
      (forall_mem_image.2 fun i _ => by rw [pow_right_comm, (gaussRoot_spec _).1, one_pow])) e (add_nonneg e o) l y hz (a _) hk kill hE
    (by simpa [card] using le_of_max_le_right hN)
  have pos := D.pos; have := Q.scale_nonneg
  have triv (x) (X) : (φ x - u * exc Y X)⁺ ≤ ε + θ := sup_le (by nlinarith [(h.mem x).2, exc_nonneg Y X]) (by positivity)
  rw [← Weight.map_sum, slopes, Weight.map_apply]
  have : Nonempty (Fin (D.p.1 ^ D.p.1)) := ⟨0, pow_pos D.p.2.pos _⟩
  refine (Weight.le_add_prob _ {i : Fin _ | gaussRoot D.p ^ i.1 ∈ T} (g := fun _ => k * Q.scale / D.Θ * E + (D.p : ℕ) * δ + (ε + θ))
    (c := (D.p : ℕ) * (ε + θ)) (fun i m => ?_) (fun i _ => ?_) (.of_finite _)).trans ?_
  · rw [Fintype.sum_option, add_comm]
    refine add_le_add ?_ (triv ..)
    have main := main _ (mem_image_of_mem _ (mem_range.2 i.2)) m
    have one := (excess_le_rk₂ Y (Z ⊔ D.red (A (basis Λ) (gaussRoot D.p ^ i.1)))).trans ((rk_mono le_top).trans_eq (show _ = (1 : ℝ) by simp))
    have zero := exc_nonneg Y (Z ⊔ D.red (A (basis Λ) (gaussRoot D.p ^ i.1)))
    generalize exc Y (Z ⊔ _) = g at main one zero
    simp only [eq, posPart_eq_ite, ← sum_filter]
    generalize @Finset.filter (Fin D.p) _ (_) univ = s
    have := sum_iSup_le (f := (f · (basis Λ))) fun S => main _ (image_subset_image (subset_univ s)) (S · |>.1) (S · |>.2)
    rw [sum_image inj.injOn, card_image_of_injective _ inj] at this
    have c : (#s : ℝ) ≤ (D.p : ℕ) := by simpa using card_le_univ s
    have d : q * ε * g ≤ u * g + δ := by nlinarith
    grw [d] at this; grw [← c]; simp; linarith
  · grw [sum_le_card_nsmul _ _ _ fun _ _ => triv ..]
    have : 0 ≤ k * Q.scale / D.Θ * E + (D.p : ℕ) * δ := by positivity
    simp; linarith
  rw [Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.uniform, Weight.prob_ofFinset, sum_const, nsmul_eq_mul, Fintype.card_fin, ← div_eq_mul_inv]
  gcongr
  exact (card_le_card_of_injOn (gaussRoot D.p ^ ·.1) (fun _ m => (mem_filter.1 m).2) fun i _ j _ e =>
    Fin.ext ((gaussRoot_spec D.p).pow_inj (Nat.lt_succ_of_lt i.2) (Nat.lt_succ_of_lt j.2) e)).trans (card ▸ t)

end Depth
end RankTwoForms.Points.Rows
