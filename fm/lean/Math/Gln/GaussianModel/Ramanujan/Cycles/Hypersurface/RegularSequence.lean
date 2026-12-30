import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs

noncomputable section
namespace RamanujanBound.Hyper
open Variety MvPolynomial RingTheory.Sequence Function
variable {R S σ : Type} [CommRing R] [CommRing S] {T : Submonoid R} {I : Ideal R} {l l' : List R}

theorem regular_iff (q : Ideal R) [q.IsPrime] : IsWeaklyRegular (Localization.AtPrime q) l ↔ SeqAt q.primeCompl R ⊥ l :=
  isWeaklyRegular_iff_seqAt _ (Algebra.linearMap R _)

theorem regular_perm [IsNoetherianRing R] {q : Ideal R} [q.IsPrime] (h : IsWeaklyRegular (Localization.AtPrime q) l) (e : l.Perm l')
    (m : ∀ a ∈ l, a ∈ q) : IsWeaklyRegular (Localization.AtPrime q) l' := by
  rw [← isWeaklyRegular_map_algebraMap_iff (Localization.AtPrime q)] at h ⊢
  exact IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h (e.map _)
    (List.forall_mem_map.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q a).2 (m a ha))

theorem seqAt_snoc {a : R} : SeqAt T R ⊥ (l ++ [a]) ↔ SeqAt T R ⊥ l ∧ ∀ m, a * m ∈ Ideal.ofList l → ∃ b ∈ T, b * m ∈ Ideal.ofList l := by
  simp only [seqAt_append, SeqAt, regAt_ring, bot_sup_eq, and_true]

theorem seqAt_exchange {a a' b c : R} (h : SeqAt T R ⊥ (l ++ [a])) (hc : c ∈ T) (e : b * a' - c * a ∈ Ideal.ofList l) :
    SeqAt T R ⊥ (l ++ [a']) := seqAt_snoc.2 <| (seqAt_snoc.1 h).imp_right fun h m z => by
  obtain ⟨d, hd, z⟩ := h (c * m) (by convert sub_mem (Ideal.mul_mem_left _ b z) (Ideal.mul_mem_left _ m e) using 1; ring)
  exact ⟨d * c, mul_mem hd hc, by rwa [mul_assoc]⟩

theorem seqAt_map {φ : R →+* S} {U : Submonoid S} (s : Surjective φ) (k : RingHom.ker φ ≤ I) (m : ∀ b ∈ T, φ b ∈ U) (h : SeqAt T R I l) :
    SeqAt U S (I.map φ) (l.map φ) := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih =>
    refine ⟨regAt_ring.2 (s.forall.2 fun c z => ?_), by simpa [Ideal.map_sup, Ideal.map_span] using ih (le_sup_of_le_left k) h.2⟩
    obtain ⟨b, hb, z⟩ := regAt_ring.1 h.1 c (sup_le le_rfl k ((Ideal.comap_map_of_surjective _ s I).le (by simpa using z)))
    exact ⟨_, m b hb, by simpa using Ideal.mem_map_of_mem φ z⟩

theorem mem_span_X_sup {s : Set σ} {G : MvPolynomial σ R} : G ∈ Ideal.span (X '' s) ⊔ I.map C ↔ ∀ m, (∀ i ∈ s, m i = 0) → G.coeff m ∈ I := by
  have := Ideal.comap_map_of_surjective _ (map_surjective (σ := σ) _ (Ideal.Quotient.mk_surjective (I := I))) (.span (X '' s))
  rw [← RingHom.ker_eq_comap_bot, ker_map, Ideal.mk_ker] at this
  simp only [← this, Ideal.mem_comap, Ideal.map_span, Set.image_image, map_X, mem_ideal_span_X_image, mem_support_iff, coeff_map, ne_eq,
    Ideal.Quotient.eq_zero_iff_mem]
  exact forall_congr' fun m => by grind

variable {U : Submonoid (MvPolynomial σ R)}

theorem ofList_X (t : List σ) : Ideal.ofList (t.map (X (R := R))) = .span (X '' {i | i ∈ t}) := by simp [Ideal.ofList, Set.image]

theorem seqAt_X {t : List σ} (n : t.Nodup) : SeqAt U (MvPolynomial σ R) ⊥ (t.map X) := by
  induction t using List.reverseRecOn with
  | nil => trivial
  | append_singleton t i ih =>
    rw [List.map_append, List.map_singleton, seqAt_snoc, ofList_X, ← sup_bot_eq (Ideal.span _), ← Ideal.map_bot (f := C (σ := σ) (R := R))]
    refine ⟨by simpa using ih n.of_append_left, fun G h => ⟨1, one_mem _, mem_span_X_sup.2 fun m z => ?_⟩⟩
    simpa using mem_span_X_sup.1 h (.single i 1 + m) fun j hj => by simp [z j hj, show i ≠ j by grind]

theorem seqAt_C (s : Set σ) (m : ∀ b ∈ T, C b ∈ U) (h : SeqAt T R I l) : SeqAt U (MvPolynomial σ R) (.span (X '' s) ⊔ I.map C) (l.map C) := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih =>
    refine ⟨regAt_ring.2 fun G z => ?_, by simpa [Ideal.map_sup, Ideal.map_span, sup_assoc] using ih h.2⟩
    have (d : σ →₀ ℕ) : ∃ b ∈ T, (∀ i ∈ s, d i = 0) → b * G.coeff d ∈ I := by
      by_cases e : ∀ i ∈ s, d i = 0
      · exact (regAt_ring.1 h.1 _ (by simpa using mem_span_X_sup.1 z d e)).imp fun _ => And.imp_right fun h _ => h
      · exact ⟨1, one_mem _, (e · |>.elim)⟩
    choose b hb z using this
    refine ⟨_, m _ (prod_mem (t := G.support) fun d _ => hb d), mem_span_X_sup.2 fun d e => ?_⟩
    rw [coeff_C_mul]
    by_cases n : d ∈ G.support
    · exact I.mem_of_dvd (mul_dvd_mul_right (Finset.dvd_prod_of_mem b n) _) (z d e)
    · simp [notMem_support_iff.1 n]

end RamanujanBound.Hyper

namespace RamanujanBound.Variety.Point.Equations
open Hyper
variable {k : Type} [CommRing k] {X : Variety k} [IsNoetherianRing X.A] {y : X.Point} {J : Ideal X.A} {l l' L : List X.Form}

theorem reorder (h : y.Equations J l) (le : J ≤ y.ideal) (e : l.Perm l') : y.Equations J l' :=
  ⟨fun s m => h.mem s (e.mem_iff.2 m), regular_perm h.regular (e.map _) (List.forall_mem_map.2 fun s m => le (h.mem s m)),
    by simpa only [Ideal.ofList, (e.map Form.val).mem_iff] using h.span⟩

theorem next (h : y.Equations J (L ++ l)) (le : J ≤ y.ideal) {w : X.Form} (hw : w.val ∈ J)
    (n : ∀ b ∉ y.ideal, b * w.val ∉ Ideal.ofList (L.map Form.val) ⊔ y.ideal * J) : ∃ l', y.Equations J (L ++ w :: l') := by
  classical
  obtain ⟨b, hb, m⟩ := h.span _ hw
  have key (l : List X.Form) (mem : ∀ s ∈ l, s.val ∈ J) : ∀ a ∈ Ideal.ofList (l.map Form.val), a ∉ y.ideal * J →
      ∃ s l', l.Perm (s :: l') ∧ ∃ c ∉ y.ideal, a - c * s.val ∈ Ideal.ofList (l'.map Form.val) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.forall_mem_cons] at mem
      simp only [List.map_cons, Ideal.ofList_cons, Ideal.mem_span_singleton_sup]
      rintro _ ⟨c, a, m, rfl⟩ n
      by_cases hc : c ∈ y.ideal
      · obtain ⟨t, l', e, d, hd, m⟩ := ih mem.2 a m fun z => n (add_mem (Ideal.mul_mem_mul hc mem.1) z)
        exact ⟨t, s :: l', (e.cons s).trans (.swap ..), d, hd, by
          rw [List.map_cons, Ideal.ofList_cons]; exact Ideal.mem_span_singleton_sup.2 ⟨c, _, m, by ring⟩⟩
      · exact ⟨s, l, .refl _, c, hc, by simpa⟩
  rw [List.map_append, Ideal.ofList_append] at m
  obtain ⟨u, hu, a, ha, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨s, l', p, c, hc, m⟩ := key l (fun s m => h.mem s (by simp [m])) a ha fun z => n b hb (e ▸ Submodule.add_mem_sup hu z)
  have perm (s : X.Form) : (L ++ l' ++ [s]).Perm (L ++ s :: l') := (List.perm_append_singleton ..).trans List.perm_middle.symm
  replace h := h.reorder le ((p.append_left L).trans (perm s).symm)
  replace m : b * w.val - c * s.val ∈ Ideal.ofList ((L ++ l').map Form.val) := by
    rw [← e, add_sub_assoc, List.map_append, Ideal.ofList_append]; exact Submodule.add_mem_sup hu m
  refine ⟨l', .reorder ?_ le (perm w)⟩
  generalize L ++ l' = L at h m
  obtain ⟨mem, reg, span⟩ := h
  constructor <;> simp only [List.map_append, List.map_singleton, regular_iff, Ideal.ofList_append, Ideal.ofList_singleton,
    sup_comm (Ideal.ofList _), Ideal.mem_span_singleton_sup] at reg span ⊢
  · grind
  · exact seqAt_exchange reg hc m
  intro a ha
  obtain ⟨d, hd, r, v, hv, e⟩ := span a ha
  exact ⟨c * d, y.isPrime.mul_notMem hc hd, r * b, _, sub_mem (Ideal.mul_mem_left _ c hv) (Ideal.mul_mem_left _ r m), by linear_combination c * e⟩

end RamanujanBound.Variety.Point.Equations
