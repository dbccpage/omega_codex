import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Marks
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Notation
import Gln.GaussianModel.Foundations.Motives.Boxes.Staircase

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory
variable {L : Lin} [World L] {ℓ m n s N A B : ℕ} {α ι G : Type} [Fintype ι]

namespace Stair
variable [Fact (1 < ℓ)] {J : Type} [Fintype J] (φ : J ↪ Digit) {F F' : State ℓ → J → Fin ℓ} {γ γ' : Gate Digit (Fin ℓ)} (R : Digits L ℓ)

theorem exists_chart (h : Reads F (Fintype.card J)) : ∃ γ : Gate Digit (Fin ℓ), ∀ x j, γ.1 x (φ j) = F x j := by
  have r : Reads (fun (x : State ℓ) j => x (φ j)) (Fintype.card J) := by
    simpa using Reads.of_digits (k := fun (x : State ℓ) j => x (φ j)) (T := .map φ .univ) (by simp [funext_iff, -Sum.forall, EqOn])
  obtain ⟨T, d⟩ := r.1.pair h.1
  obtain ⟨γ, -, e⟩ := exists_gate_of_law_eq (dependsOn_map d (·.1)) (dependsOn_map d (·.2)) fun a =>
    (r.law (by simp [Nat.card_fun]) a).trans (h.law (by simp [Nat.card_fun]) a).symm
  exact ⟨γ, fun x => congrFun (e x)⟩

omit [Fintype J]
variable {φ} (g : ∀ x j, γ.1 x (φ j) = F x j)
include g

theorem flag_eq {k : State ℓ → α} {T : Finset J} (e : ∀ x y, k x = k y ↔ EqOn (F x) (F y) T) :
    Reads k T.card ∧ R.flag k = R.gate γ⁻¹ • R.q ((ones T).embDomain φ) := by
  classical
  have q x y : k x = k y ↔ EqOn (γ.1 x) (γ.1 y) (T.map φ) := by simp [e, EqOn, -Sum.forall, g]
  refine ⟨by simpa using Reads.of_iff_gate_eqOn q, (R.flag_eq q).trans ?_⟩
  congr; ext i
  by_cases m : i ∈ range φ
  · obtain ⟨j, rfl⟩ := m; simp [ones_apply]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ m, ones_of_notMem (by grind)]

omit [Fact (1 < ℓ)] in
theorem chart_eq (g' : ∀ x j, γ'.1 x (φ j) = F' x j) {w : J →₀ ℝ} (p : ∀ j, 0 ≤ w j)
    (e : ∀ τ x y, EqOn (F x) (F y) {j | τ ≤ w j} ↔ EqOn (F' x) (F' y) {j | τ ≤ w j}) :
    R.gate γ⁻¹ • R.q (w.embDomain φ) = R.gate γ'⁻¹ • R.q (w.embDomain φ) := R.gate_inv_smul_q_eq_of_eqOn_iff fun τ x y => by
  have : {i | τ ≤ w.embDomain φ i} = if τ ≤ 0 then univ else φ '' {j | τ ≤ w j} := Set.ext fun i => by
    by_cases m : i ∈ range φ
    · obtain ⟨j, rfl⟩ := m; split_ifs with t <;> simp; exact t.trans (p j)
    · rw [mem_ofPred_eq, Finsupp.embDomain_of_notMem_range _ _ _ m]; grind
  rw [this]; split_ifs
  · simp
  · simpa [EqOn, -Sum.forall, g, g'] using e τ x y

end Stair

theorem Digits.exists_stair [Fact (1 < ℓ)] (R : Digits L ℓ) {k₀ : State ℓ → α} {k : Fin A → ι → State ℓ → G} (card : Nat.card G = ℓ ^ B)
    (r : Reads k₀ m) (h : Reads (fun x => (k₀ x, fun a i => k a i x)) (m + A * Fintype.card ι * B)) :
    ∃ ϱ, IsOrthogonalStaircase ϱ (fun i => (√(A * B : ℕ))⁻¹ • R.flag fun x a => k a i x) ∧ ∀ i (k' : Fin A → State ℓ → G),
      (∀ a x y, k₀ x = k₀ y → (∀ a' < a, ∀ j, k a' j x = k a' j y) → (k' a x = k' a y ↔ k a i x = k a i y)) →
        Reads (fun x a => k' a x) (A * B) ∧
          ϱ + (√(A * B : ℕ))⁻¹ • R.flag (fun x a => k' a x) = ϱ + (√(A * B : ℕ))⁻¹ • R.flag fun x a => k a i x := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ NeZero.ne _)
  obtain ⟨e⟩ : Nonempty (G ≃ (Fin B → Fin ℓ)) := Finite.card_eq.1 (by simp [card])
  obtain ⟨S, rfl⟩ := Infinite.exists_subset_card_eq Digit m
  obtain ⟨f, hf⟩ := r.exists_register_labelling
  let J := S ⊕ Fin A × ι × Fin B
  obtain ⟨φ⟩ : Nonempty (J ↪ Digit) := (nonempty_embedding_nat J).map (·.trans .inr)
  let F (k : Fin A → ι → State ℓ → G) x : J → Fin ℓ := Sum.elim (f x) fun p => e (k p.1 p.2.1 x) p.2.2
  have E u v : (∀ b, e u b = e v b) ↔ u = v := by simp [← funext_iff]
  have H : Reads (F k) (Fintype.card J) := by
    convert h.congr (k' := F k) (by simp [F, ← hf, funext_iff, J, E]); simp [J, mul_assoc]
  obtain ⟨γ, g⟩ := Stair.exists_chart φ H
  let T i : Finset J := .map .inr (.univ ×ˢ {i} ×ˢ .univ)
  have flag {k} {γ : Gate Digit (Fin ℓ)} (g : ∀ x j, γ.1 x (φ j) = F k x j) i :=
    Stair.flag_eq R g (k := fun x a => k a i x) (T := T i) (by simp [T, F, J, EqOn, funext_iff, ← E]; grind)
  let w (u : ι → ℝ) : J →₀ ℝ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => A) fun p => A - 1 - p.1 + u p.2.1)
  have lt (a : Fin A) : (a : ℝ) + 1 ≤ A := mod_cast a.2
  have pos {u} (p : ∀ i, 0 ≤ u i) : ∀ j, 0 ≤ w u j := by rintro (_ | ⟨a, i, _⟩) <;> simp [w]; linarith [lt a, p i]
  have t : 0 ≤ (√(A * B : ℕ))⁻¹ := by positivity
  have C := isFlatCone_chart R.toCharts (R.gate γ⁻¹)
  have mem {v : J →₀ ℝ} (p : 0 ≤ v) := C.smul t ⟨v.embDomain φ, by simpa [Finsupp.embDomain_eq_mapDomain] using Finsupp.mapDomain_nonneg p, rfl⟩
  refine ⟨_, ⟨⟨_, C, mem (pos (u := 0) (by simp)), fun i => (flag g i).2 ▸ mem fun j => by rw [ones_apply]; split <;> simp⟩, fun i => ?_,
    fun i j n => ?_⟩, fun i k' q => ?_⟩
  · rw [Flag.norm_smul _ t, R.norm_flag (flag g i).1, show (T i).card = A * B by simp [T]]; exact inv_mul_le_one
  · beta_reduce
    rw [pair_smul_left _ _ t, pair_smul_right _ _ t, (flag g i).2, (flag g j).2, pair_aut, R.pair_q, Finsupp.sum_embDomain, sum_ones]
    simp [T, ones_apply, n, n.symm]
  let K a j := if j = i then k' a else k a j
  have key (U : Fin A → ι → Prop) (low : ∀ a j, U a j → ∀ a' < a, ∀ j', U a' j') {x y} (z : ∀ a j, U a j → k₀ x = k₀ y) :
      (∀ a j, U a j → K a j x = K a j y) ↔ ∀ a j, U a j → k a j x = k a j y := by
    have step a j (u : U a j) (p : ∀ a' < a, ∀ j, U a' j → k a' j x = k a' j y) : K a j x = K a j y ↔ k a j x = k a j y := by
      simp only [K]; split_ifs with c; exacts [c ▸ q a x y (z a j u) fun a' l j' => p a' l j' (low a j u a' l j'), .rfl]
    refine ⟨fun p a => ?_, fun p a j u => (step a j u fun a' _ => p a').2 (p a j u)⟩
    induction a using WellFoundedLT.induction with | _ a ih => exact fun j u => (step a j u ih).1 (p a j u)
  obtain ⟨γ', g'⟩ := Stair.exists_chart φ (H.congr (k' := F K) fun x y => by
    have := fun z : k₀ x = k₀ y => key (fun _ _ => True) (by simp) fun _ _ _ => z
    simpa [F, ← hf, funext_iff, J, E] using this)
  have same {u : ι → ℝ} (p : ∀ i, u i ∈ Icc 0 1) := Stair.chart_eq R g' g (pos fun i => (p i).1) fun τ x y => by
    have o (k) : EqOn (F k x) (F k y) {j | τ ≤ w u j} ↔ (τ ≤ A → k₀ x = k₀ y) ∧ ∀ (a : Fin A) j, τ ≤ A - 1 - a + u j → k a j x = k a j y := by
      simp [EqOn, F, J, w, ← hf, ← E, funext_iff, -Subtype.forall]; grind
    rw [o, o]
    refine and_congr_right fun z => key _ (fun a j l a' b j' => ?_) fun a j l => z (by linarith [(p j).2, a.1.cast_nonneg (α := ℝ)])
    linarith [show (a' : ℝ) + 1 ≤ a from mod_cast b, (p j).2, (p j').1]
  have add : w 0 + ones (T i) = w (Pi.single i 1) := by ext (_ | ⟨a, j, b⟩) <;> simp [w, T, J, ones_apply, Pi.single_apply, eq_comm]
  obtain ⟨r', e'⟩ := flag g' i
  simp only [K, ↓reduceIte] at r' e'
  refine ⟨by simpa [T] using r', ?_⟩
  beta_reduce; nth_rw 1 [← same (u := 0) (by simp)]
  simp only [e', (flag g i).2, ← Flag.smul_add _ _ t, ← aut_add, ← R.q_add, ← Finsupp.embDomain_add, add]
  rw [same fun j => by rw [Pi.single_apply]; split <;> simp]

variable [Fact ℓ.Prime] {R : Digits L ℓ}

theorem Stair.exists_digits (ℓ N : ℕ) [Fact ℓ.Prime] : ∃ d : Fin N → ZMod (ℓ ^ N) → Fin ℓ,
    ∀ a ≤ N, ∀ u v, (∀ i : Fin N, i < a → d i u = d i v) ↔ (ℓ : ZMod (ℓ ^ N)) ^ a ∣ v - u := by
  choose d e using fun u : ZMod (ℓ ^ N) => Boxes.exists_numeral u.val_lt
  refine ⟨fun i u => d u i.rev, fun a l u v => .trans (.trans ?_ (Boxes.dvd_numeral_sub (d u) (d v) l).symm) ?_⟩
  · rw [Fin.rev_surjective.forall]; simp only [Fin.rev_rev]; simp only [Fin.forall_iff, Fin.val_rev]; grind
  rw [e, e]
  refine ⟨fun h => by simpa using Int.cast_dvd_cast (α := ZMod (ℓ ^ N)) _ _ h, fun h => ?_⟩
  have := map_dvd (ZMod.castHom (pow_dvd_pow ℓ l) (ZMod (ℓ ^ a))) h
  rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub] at this
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; simpa

theorem _root_.GaussianFoundations.Motives.Boxes.Register.exists_reads {I V W : Type} [AddCommGroup V] [AddCommGroup W] (K : Register I (Fin ℓ) V) (f : V →+ W) :
    ∃ m, Reads (fun x => f (K.read x)) m :=
  let ⟨m, _, e⟩ := (Nat.dvd_prime_pow Fact.out).1 (K.card_eq ▸ AddSubgroup.card_range_dvd f); ⟨m, K.reads_hom f e⟩

theorem Lead.exists_stair (c : Lead R) {b : ι → Fin s → ℤ_[ℓ]} (h : LinearIndependent ℤ_[ℓ] b) :
    ∃ a, ∀ N > 0, ∀ n ≥ N + a, ∀ K : Finset ℕ, ∃ (ϱ : L.SubspaceFlag) (y : ι → L.SubspaceFlag), IsOrthogonalStaircase ϱ y ∧ ∀ i (e : ι → ℤ_[ℓ]) δ, DependsOn δ K →
      d2 (ϱ + c.mark N n (b i + ∑ j, (ℓ * e j) • b j) δ) (ϱ + y i) ≤ c.C / √N := by
  classical
  obtain ⟨a, solve⟩ := exists_solve h
  refine ⟨a, fun N p n l K => ?_⟩
  obtain ⟨d, D⟩ := Stair.exists_digits ℓ N
  have inj u v : (∀ i, d i u = d i v) ↔ u = v := by
    simpa only [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero, eq_comm (a := v), Fin.is_lt, true_imp_iff] using D N le_rfl u v
  let k₀ (x : State ℓ) := (fun j => ℓ ^ N • coefficient 0 n (b j) x, K.restrict (x ∘ .inr))
  let k j x := lead (ℓ ^ N) (coefficient 0 n (b j) x)
  obtain ⟨m, r⟩ : ∃ m, Reads k₀ m := by
    obtain ⟨m, r⟩ := (register ℓ 0 s n).exists_reads (.mk' (fun v j => ℓ ^ N • (residue n (b j) ⬝ᵥ v).toAddCircle) (by simp [Pi.add_def (ι := ι)]))
    exact ⟨_, (r.pair (Reads.digits K).controls (dependsOn_map (register ℓ 0 s n).dependsOn _)
      ((dependsOn_inr _).mono (by simp [subset_def]))).congr (by simp [k₀, coefficient_eq_read])⟩
  have H := reads_of_gates (a := fun x j => k j x) (m := N * Fintype.card ι * 1) r
    ⟨block 0 s 0 n, fun x y e => by simp [k, dependsOn_coefficient _ _ _ e]⟩ (by simp [pow_mul]) fun w => by
      obtain ⟨t, rfl⟩ := exists_add_of_le l
      obtain ⟨v, e⟩ := solve fun j => ℓ ^ t * (w j).val
      have q j : fracPow (N + a + t) (b j ⬝ᵥ v) = (w j).toAddCircle := by
        rw [e, ← mul_assoc, ← pow_add, add_assoc, fracPow_pow_mul, fracPow_apply, map_natCast, ZMod.natCast_zmod_val]
      have z j : ℓ ^ N • (w j).toAddCircle = 0 := by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self]; simp
      refine ⟨(push 0 (N + a + t) fun _ => v)⁻¹, fun x => ?_⟩
      rw [← pull]; simp [k₀, k, coefficient_push (.const v), q, z, lead_add_toAddCircle, funext_iff]
  obtain ⟨ϱ, S, E⟩ := R.exists_stair (k := fun a j x => d a (k j x)) (B := 1) (by simp) r
    (H.congr fun x y => by simp only [Prod.mk.injEq, funext_iff, ← inj]; grind)
  refine ⟨ϱ, _, S, fun i e δ f => ?_⟩
  let X (x : State ℓ) := coefficient 0 n (b i + ∑ j, (ℓ * e j) • b j) x + δ (x ∘ .inr)
  have V : IsVariable N X := by
    have u : IsUnit (1 + ℓ * e i) := by
      simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (b := -e i) PadicInt.p_nonunit)
    obtain ⟨w, q⟩ := u.exists_right_inv
    obtain ⟨v, k⟩ := solve (Pi.single i w)
    refine (Ample.of_eq (v := v) ?_ p l).isVariable ⟨K, f⟩
    simp [sum_dotProduct, k, Pi.single_apply]; linear_combination (ℓ : ℤ_[ℓ]) ^ a * q
  let z j := (PadicInt.toZModPow n (e j)).val
  have lin x : X x = coefficient 0 n (b i) x + ∑ j, (ℓ * z j) • coefficient 0 n (b j) x + δ (x ∘ .inr) := by
    simp only [X, coefficient_eq, add_dotProduct, sum_dotProduct, map_add, map_sum, smul_dotProduct, ← map_nsmul]; simp [fracPow_apply, z]
  have diff {x y} (q : k₀ x = k₀ y) : lead (ℓ ^ N) (X y) - lead (ℓ ^ N) (X x) = k i y - k i x + ∑ j, (ℓ * z j) • (k j y - k j x) := by
    obtain ⟨q, u⟩ := Prod.mk.inj q
    have t j : coefficient 0 n (b j) y = coefficient 0 n (b j) x + (k j y - k j x).toAddCircle := by
      obtain ⟨t, -, e⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos (ℓ ^ N))).1 ((smul_sub ..).trans (sub_eq_zero.2 (congrFun q j).symm))
      rw [mul_one, ← ZMod.toAddCircle_natCast, eq_sub_iff_add_eq'] at e
      simp [k, ← e, lead_add_toAddCircle]
    rw [sub_eq_iff_eq_add', ← lead_add_toAddCircle]; congr 1
    simp only [lin, t, f (restrict_eq_iff_eqOn.1 u), map_add, map_sum, map_nsmul, smul_add, Finset.sum_add_distrib]; abel
  obtain ⟨-, E⟩ := E i (fun a x => d a (lead (ℓ ^ N) (X x))) fun a x y q u => by
    have t j := (D a a.2.le _ _).1 fun a' l => u a' l j
    have S : (ℓ : ZMod (ℓ ^ N)) ^ (a.1 + 1) ∣ ∑ j, (ℓ * z j) • (k j y - k j x) :=
      Finset.dvd_sum fun j _ => by rw [pow_succ', nsmul_eq_mul]; exact mul_dvd_mul (by simp) (t j)
    have next {u v} (h : (ℓ : ZMod (ℓ ^ N)) ^ a.1 ∣ v - u) : d a u = d a v ↔ (ℓ : ZMod (ℓ ^ N)) ^ (a.1 + 1) ∣ v - u := by
      rw [← D _ a.2]; rw [← D _ a.2.le] at h
      exact ⟨fun e i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (h i) (Fin.ext · ▸ e), fun h => h a (by simp)⟩
    rw [next (t i), next (diff q ▸ (t i).add ((pow_dvd_pow _ (by simp)).trans S)), diff q, dvd_add_left S]
  grw [← E, d2_add_add_le, R.flag_congr (k' := fun x => lead (ℓ ^ N) (X x)) (by simp only [funext_iff, inj, implies_true])]
  simpa [mark] using c.near V

end GaussianFoundations.SlidingFunctions
