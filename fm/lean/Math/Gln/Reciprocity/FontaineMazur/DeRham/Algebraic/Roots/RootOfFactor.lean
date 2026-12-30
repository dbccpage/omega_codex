import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.ResultantBounds

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Algebraic.Roots

theorem induction_on_differences {α : Type} {l k N : ℕ} [Fact l.Prime] {φ : α → ℤ_[l]} (inj : φ.Injective)
    (le : l ^ k ≤ N) (two : 2 ≤ N) {Q : ℕ → ℤ_[l] → Prop} (mono : ∀ {j c c'}, Q j c → c ∣ c' → Q j c')
    (step : ∀ {j u u'}, φ u - φ u' ≠ 0 → Q j (φ u - φ u') → Q (j + 1) ((φ u - φ u') * l ^ k))
    (n : ℕ) {U : Finset α} {j : ℕ} {c : ℤ_[l]} (card : N ^ n ≤ #U) (dvd : ∀ u ∈ U, ∀ u' ∈ U, c ∣ φ u - φ u')
    (h : Q j c) : Q (j + n) 0 := by
  induction n generalizing U j c with
  | zero => exact mono h (dvd_zero _)
  | succ n ih =>
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 ((Nat.one_lt_pow n.succ_ne_zero two).trans_le card)
    obtain ⟨u, hu, max⟩ := U.exists_max_image (fun u => ‖φ u - φ b‖) ⟨a, ha⟩
    have pos : 0 < ‖φ u - φ b‖ := (norm_pos_iff.2 (sub_ne_zero.2 (inj.ne ne))).trans_le (max a ha)
    have : ∀ v ∈ U, ∃ q, φ v - φ b = (φ u - φ b) * q := fun v hv =>
      ⟨⟨(φ v - φ b : ℤ_[l]) / (φ u - φ b : ℤ_[l]), by rw [norm_div]; exact (div_le_one pos).2 (max v hv)⟩,
        Subtype.ext (mul_div_cancel₀ _ (PadicInt.coe_ne_zero.2 (norm_pos_iff.1 pos))).symm⟩
    choose! q hq using this
    obtain ⟨r, -, many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := U) (n := N ^ n)
      (fun v _ => mem_univ (PadicInt.toZModPow k (q v))) univ_nonempty
      (by rw [card_univ, ZMod.card]; grw [le, ← card, pow_succ'])
    rw [add_comm n, ← add_assoc]
    refine ih many (fun v hv v' hv' => ?_) (step (norm_pos_iff.1 pos) (mono h (dvd u hu b hb)))
    rw [mem_filter] at hv hv'
    rw [← sub_sub_sub_cancel_right (φ v) _ (φ b), hq v hv.1, hq v' hv'.1, ← mul_sub]
    refine mul_dvd_mul_left _ ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hv.2, hv'.2, sub_self]

variable (Big : ℕ → ℤ → Prop) (D β Y : ℕ)

def IsStep (I J : Ideal ℤ[X]) : Prop :=
  ∃ g ∈ I, g ∈ polyBox D (8 * β) ∧ ∃ l y, l.Prime ∧ l ≤ Y ∧ Big l y ∧
    ∀ f, g * f ∈ J → (l : ℤ) ^ Nat.log l (2 ^ β) ∣ f.eval y

def HasChain (k : ℕ) (J : Ideal ℤ[X]) : Prop :=
  ∃ I : ℕ → Ideal ℤ[X], Antitone I ∧ J ≤ I k ∧ ∀ i < k, IsStep Big D β Y (I i) (I (i + 1))

def IsSeen (f : ℤ[X]) : Prop :=
  ∃ (l : ℕ) (_ : Fact l.Prime) (z : ℤ_[l]) (y : ℤ), l ≤ Y ∧ aeval z f = 0 ∧
    (l : ℤ_[l]) ^ Nat.log l (2 ^ β) ∣ z - y ∧ Big l y

variable {Big D β Y} {k : ℕ} {J J' : Ideal ℤ[X]} {a f y : ℤ[X]}

theorem hasChain_zero : HasChain Big D β Y 0 J := ⟨fun _ => J, antitone_const, le_rfl, by simp⟩

theorem HasChain.mono (h : HasChain Big D β Y k J) (le : J' ≤ J) : HasChain Big D β Y k J' :=
  h.imp fun _ h => ⟨h.1, le.trans h.2.1, h.2.2⟩

theorem HasChain.succ (h : HasChain Big D β Y k J) (le : J' ≤ J) (step : IsStep Big D β Y J J') :
    HasChain Big D β Y (k + 1) J' := by
  obtain ⟨I, anti, last, steps⟩ := h
  refine ⟨fun i => if i ≤ k then I i else J', fun i j hij => ?_, by simp, fun i hi => ?_⟩
  · dsimp only
    split_ifs with _ _ hi
    exacts [anti hij, by omega, le.trans (last.trans (anti hi)), le_rfl]
  obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
  · simpa [lt, lt.le] using steps i lt
  · simp only [le_rfl, if_true, Nat.not_succ_le_self, if_false]
    exact step.imp fun _ h => ⟨last h.1, h.2⟩

theorem HasChain.mul (h : HasChain Big D β Y k (.span {a})) (seen : IsSeen Big β Y f) (irreducible : Irreducible f)
    (pos : 0 < f.natDegree) (hy : y ∈ polyBox D β) (ne : y ≠ 0) (dvd : a * f ∣ y) (le : D ≤ β) :
    HasChain Big D β Y (k + f.natDegree) (.span {a * f}) := by
  obtain ⟨l, prime, z, x, hl, root, near, big⟩ := seen
  have ha : a ≠ 0 := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero ne dvd)
  have degree := (natDegree_le_of_dvd dvd ne).trans_lt hy.1
  rw [natDegree_mul ha irreducible.ne_zero] at degree
  let I (c : ℤ_[l]) : Ideal ℤ[X] := .span {a} * (Ideal.span {c}).comap (aeval z)
  have mem c g : a * g ∈ I c ↔ c ∣ aeval z g := by
    simp [I, Ideal.mem_span_singleton_mul, ha, Ideal.mem_span_singleton]
  have mono {c c'} (h : c ∣ c') : I c' ≤ I c :=
    Ideal.mul_mono_right (Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.2 h))
  let P (u : Fin f.natDegree → Fin (2 ^ β)) : ℤ[X] := ofFn _ fun i => ((u i : ℕ) : ℤ)
  have short u u' : (P u - P u').natDegree < f.natDegree := by rw [← map_sub]; exact ofFn_natDegree_lt pos _
  have small u u' : P u - P u' ∈ polyBox D β := by
    refine ⟨by have := short u u'; omega, fun i => ?_⟩
    rw [← map_sub]
    obtain lt | ge := lt_or_ge i f.natDegree
    · rw [ofFn_coeff_eq_val_of_lt _ lt, Pi.sub_apply]
      exact abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (mod_cast (u _).2.le) (Nat.cast_nonneg _) (mod_cast (u' _).2.le)
    · rw [ofFn_coeff_eq_zero_of_ge _ ge]; simp
  have inj : Function.Injective fun u => aeval z (P u) := fun u u' eq => by
    have : f ∣ P u - P u' := by_contra fun not => resultant_ne_zero irreducible pos not <|
      Int.cast_eq_zero.1 (cast_resultant_eq_zero pos root (by rwa [map_sub, sub_eq_zero]))
    have := injective_ofFn _ (sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt this (short u u')))
    ext i; exact_mod_cast congr_fun this i
  refine (induction_on_differences (Q := fun j c => HasChain Big D β Y j (I c)) inj
    (Nat.pow_log_le_self l (x := 2 ^ β) (by positivity)) (Nat.le_self_pow (by omega) 2) (fun h dvd => h.mono (mono dvd))
    (fun {j u u'} nonzero h => ?_) _ (U := univ) (c := 1) (by simp) (by simp) (by simpa [I] using h)).mono
    (by simp [mem, root])
  simp only [← map_sub (aeval (R := ℤ) z)] at nonzero h ⊢
  refine h.succ (mono (dvd_mul_right _ _)) ⟨a * (P u - P u'), (mem _ _).2 dvd_rfl, ?_, l, x, prime.1, hl, big,
    fun g hg => ?_⟩
  · exact polyBox_mono (mem_polyBox_of_dvd hy (small u u') (mul_ne_zero ne (ne_zero_of_map nonzero))
      (mul_dvd_mul_right (dvd_of_mul_right_dvd dvd) _) (natDegree_mul_le.trans_lt (by have := short u u'; omega)) le)
      (by omega)
  rw [mul_assoc, mem, map_mul, mul_dvd_mul_iff_left nonzero] at hg
  have := near.trans (sub_dvd_eval_sub z x (g.map (algebraMap ℤ _)))
  rw [eval_intCast_map, eval_map_algebraMap, dvd_sub_right hg] at this
  exact (PadicInt.pow_p_dvd_int_iff _ _).1 this

theorem exists_hasChain {Δ : ℤ[X]} (hy : y ∈ polyBox D β) (ne : y ≠ 0) (le : D ≤ β)
    (other : ∀ f, Irreducible f → 0 < f.natDegree → f ∣ y → ¬IsSeen Big β Y f → f ∣ Δ) (dvd : a ∣ y) :
    ∃ g, g ∣ a ∧ HasChain Big D β Y g.natDegree (.span {g}) ∧ a ∣ g * Δ ^ a.natDegree := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ne (zero_dvd_iff.1 dvd)).elim
  | unit u hu => exact ⟨1, one_dvd _, by simpa using hasChain_zero, hu.dvd⟩
  | mul a f ha hf ih =>
    obtain ⟨g, hg, chain, key⟩ := ih (dvd_of_mul_left_dvd dvd)
    rw [natDegree_mul hf.ne_zero ha]
    by_cases h : 0 < f.natDegree ∧ ¬IsSeen Big β Y f
    · exact ⟨g, hg.mul_left _, chain, (mul_dvd_mul ((other f hf h.1 (dvd_of_mul_right_dvd dvd) h.2).pow h.1.ne')
        key).trans (dvd_of_eq (by ring))⟩
    have part : g * f ∣ f * a := mul_comm f g ▸ mul_dvd_mul_left f hg
    refine ⟨g * f, part, ?_, (mul_dvd_mul_left f key).trans ⟨Δ ^ f.natDegree, by ring⟩⟩
    rw [natDegree_mul (ne_zero_of_dvd_ne_zero ha hg) hf.ne_zero]
    obtain zero | pos := f.natDegree.eq_zero_or_pos
    · rw [zero]; exact chain.mono (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right _ _))
    · exact chain.mul (by tauto) hf pos hy ne (part.trans dvd) le

theorem exists_generator (mem : y ∈ J) (ne : y ≠ 0) : ∃ (a : ℤ[X]) (c : ℤ), c ≠ 0 ∧ C c * a ∈ J ∧ ∀ f ∈ J, a ∣ f := by
  obtain ⟨m, ⟨mem, ne⟩, least⟩ := (InvImage.wf natDegree wellFounded_lt).has_min {f | f ∈ J ∧ f ≠ 0} ⟨y, mem, ne⟩
  refine ⟨m.primPart, m.content, content_eq_zero_iff.not.2 ne, m.eq_C_content_mul_primPart ▸ mem, fun f hf => ?_⟩
  obtain zero | pos := m.natDegree.eq_zero_or_pos
  · rw [eq_C_of_natDegree_eq_zero zero]; exact (isUnit_primPart_C _).dvd
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with | _ n ih
  obtain rfl | nonzero := eq_or_ne f 0
  · simp
  have le : m.natDegree ≤ f.natDegree := not_lt.1 (least f ⟨hf, nonzero⟩)
  have key := ih _ (hn ▸ natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (pos.trans_le le)) (m.cancelLeads f)
    (sub_mem (J.mul_mem_left _ hf) (J.mul_mem_left _ mem)) rfl
  rw [cancelLeads, dvd_sub_left (m.primPart_dvd.mul_left _), Nat.sub_eq_zero_of_le le, pow_zero, mul_one] at key
  refine m.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) ?_
  have := Polynomial.map_dvd (algebraMap ℤ ℚ) key
  rwa [Polynomial.map_mul, map_C, dvd_C_mul (by simpa using ne)] at this

end FontaineMazurTheory.DeRham.Algebraic.Roots
