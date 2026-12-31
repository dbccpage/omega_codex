import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.FormalSmoothness

noncomputable section
namespace RamanujanBound.Blowing
open Function Algebra MvPolynomial
variable {k A R ι : Type} [CommRing k] [CommRing A] [CommRing R] [Algebra k A] {I : ι → Ideal A} {π : A →+* R} {f : ι → R} {y : Ideal A} [y.IsPrime]

structure IsRees (I : ι → Ideal A) (π : A →+* R) (f : ι → R) : Prop where
  regular (i) : IsRegular (f i)
  dvd {i a} : a ∈ I i → f i ∣ π a
  induction {P : R → Prop} (base : ∀ a, P (π a)) (add : ∀ r s, P r → P s → P (r + s)) (form : ∀ i r, P r → P (f i * r))
    (frac : ∀ i, ∀ a ∈ I i, ∀ t, π a = f i * t → ∀ r, P r → P (t * r)) (r) : P r
  lift {B : Type} [CommRing B] (g : A →+* B) (s : ι → B) : (∀ i, IsRegular (s i)) → (∀ i, ∀ a ∈ I i, s i ∣ g a) →
    ∃ φ : R →+* B, (∀ a, φ (π a) = g a) ∧ ∀ i, φ (f i) = s i

variable (k I y) in
structure Equations where
  (σ : Type)
  [fintype : Fintype σ]
  b : σ → ι
  s : σ → A
  smooth : IsSmoothAt k y
  independent : Smoothness.Independent k y s
  mem (j) : s j ∈ I (b j)
  span (i) : I i ≤ y → ∀ a ∈ I i, ∃ c ∉ y, c * a ∈ Ideal.span (s '' (b ⁻¹' {i}))

attribute [instance] Equations.fintype

namespace IsRees
variable (H : IsRees I π f) (E : Equations k I y) {C : Type} [CommRing C] {w : Ideal R}

def t (j : E.σ) : R := (H.dvd (E.mem j)).choose

theorem eq (j : E.σ) : π (E.s j) = f (E.b j) * H.t E j := (H.dvd (E.mem j)).choose_spec

theorem exists_mul_mem (S : AddSubmonoid R) {i : ι} {a : A} {t : R} (hS : ∀ a, ∀ r ∈ S, π a * r ∈ S) (ht : ∀ j, E.b j = i → H.t E j ∈ S) (le : I i ≤ y)
    (ha : a ∈ I i) (e : π a = f i * t) : ∃ c ∉ y, π c * t ∈ S := by
  have key {x} (hx : x ∈ Ideal.span (E.s '' (E.b ⁻¹' {i}))) : ∃ r ∈ S, π x = f i * r := by
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨j, rfl, rfl⟩ := h; exact ⟨_, ht j rfl, H.eq E j⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ p q => obtain ⟨_, a, e⟩ := p; obtain ⟨_, b, e'⟩ := q; exact ⟨_, add_mem a b, by simp [e, e', mul_add]⟩
    | smul c _ _ p => obtain ⟨_, a, e⟩ := p; exact ⟨_, hS c _ a, by simp [e, mul_left_comm]⟩
  obtain ⟨c, n, hc⟩ := E.span i le a ha
  obtain ⟨s, hs, e'⟩ := key hc
  exact ⟨c, n, by rwa [(H.regular i).left (show f i * (π c * t) = f i * s by rw [← e', map_mul, e, mul_left_comm])]⟩

theorem generate (S : Subring R) (M : Submonoid R) (hπ : ∀ a, π a ∈ S) (hf : ∀ i, f i ∈ S) (hM : ∀ c ∉ y, π c ∈ M)
    (ht : ∀ i, f i ∉ M → I i ≤ y ∧ ∀ j, E.b j = i → H.t E j ∈ S) (r : R) : ∃ m ∈ M, m ∈ S ∧ m * r ∈ S := by
  have mul {t r : R} : (∃ m ∈ M, m ∈ S ∧ m * t ∈ S) → (∃ m ∈ M, m ∈ S ∧ m * r ∈ S) → ∃ m ∈ M, m ∈ S ∧ m * (t * r) ∈ S :=
    fun ⟨m, a, b, c⟩ ⟨n, a', b', c'⟩ => ⟨m * n, mul_mem a a', mul_mem b b', mul_mul_mul_comm m t n r ▸ mul_mem c c'⟩
  induction r using H.induction with
  | base a => exact ⟨1, by simp [hπ]⟩
  | add r s hr hs =>
    obtain ⟨m, a, b, c⟩ := hr
    obtain ⟨n, a', b', c'⟩ := hs
    exact ⟨m * n, mul_mem a a', mul_mem b b', by convert add_mem (mul_mem b' c) (mul_mem b c') using 1; ring⟩
  | form i r h => exact mul ⟨1, by simp [hf]⟩ h
  | frac i a ha t e r h =>
    refine mul ?_ h
    by_cases m : f i ∈ M
    · exact ⟨_, m, hf i, e ▸ hπ a⟩
    obtain ⟨c, n, h⟩ := H.exists_mul_mem E S.toAddSubmonoid (fun a _ => S.mul_mem (hπ a)) (ht i m).2 (ht i m).1 ha e
    exact ⟨_, hM c n, hπ c, h⟩

include H in
omit [y.IsPrime] in
theorem isUnit (φ : R →+* C) (u : ∀ c ∉ y, IsUnit (φ (π c))) {i : ι} (n : ¬ I i ≤ y) : IsUnit (φ (f i)) :=
  have ⟨c, m, n⟩ := Set.not_subset.1 n
  isUnit_of_dvd_unit (map_dvd φ (H.dvd m)) (u c n)

theorem ext (ψ φ : R →+* C) (u : ∀ c ∉ y, IsUnit (φ (π c))) (hπ : ∀ a, ψ (π a) = φ (π a)) (hf : ∀ i, ψ (f i) = φ (f i))
    (ht : ∀ j, ψ (H.t E j) = φ (H.t E j)) (r : R) : ψ r = φ r := by
  obtain ⟨m, u : IsUnit (φ m), e : ψ _ = φ _, e' : ψ _ = φ _⟩ := H.generate E (ψ.eqLocus φ) ((IsUnit.submonoid C).comap φ) hπ hf u
    (fun i n => ⟨not_not.1 (mt (H.isUnit φ u) n), fun j _ => ht j⟩) r
  exact u.mul_left_cancel (by simpa [e] using e')

variable [FinitePresentation k A]

theorem exists_hom (g : A →+* C) (hg : ∀ c ∉ y, IsUnit (g c)) (u : ι → C) (hu : ∀ i, ¬ I i ≤ y → IsUnit (u i)) (v : E.σ → C)
    (e : ∀ j, g (E.s j) = u (E.b j) * v j) : ∃ φ : R →+* C, (∀ a, φ (π a) = g a) ∧ (∀ i, φ (f i) = u i) ∧ (∀ j, φ (H.t E j) = v j) ∧
      ∀ i l r, i ≠ l → f i ∣ f l * r → u i ∣ φ r := by
  have fin : (aeval (R := k) E.s).toRingHom.FinitePresentation := .of_comp_finiteType (algebraMap k _)
    (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, RingHom.finitePresentation_algebraMap]) (RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨D, _, g', h, θ, flat, sq, θg, θh, unit⟩ := exists_square ((liftsAt_polynomial E.independent E.smooth).flat fin)
    (eval₂Hom (S₁ := MvPolynomial (ι ⊕ E.σ) k) MvPolynomial.C fun j => X (.inl (E.b j)) * X (.inr j))
    (IsLocalization.lift (M := y.primeCompl) fun c => hg c c.2) (eval₂Hom (g.comp (algebraMap k A)) (Sum.elim u v))
    (ringHom_ext (by simp [-RingHom.coe_comp, RingHom.comp_apply]) (by simp [e]))
  replace sq (j) : g' (algebraMap A _ (E.s j)) = h (X (.inl (E.b j))) * h (X (.inr j)) := by simpa using sq (X j)
  have reg (i) : IsRegular (h (X (.inl i))) := regular_of_flat flat isRegular_X
  obtain ⟨φ, hπ, hf⟩ := H.lift (g'.comp (algebraMap A _)) _ reg fun i a ha => by
    by_cases l : I i ≤ y
    · obtain ⟨c, n, m⟩ := E.span i l a ha
      have : c * a ∈ (Ideal.span {h (X (.inl i))}).comap (g'.comp (algebraMap A _)) :=
        Ideal.span_le.2 (by rintro _ ⟨j, rfl, rfl⟩; exact Ideal.mem_span_singleton.2 ⟨_, sq j⟩) m
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul] at this
      exact ((IsLocalization.map_units (M := y.primeCompl) _ ⟨c, n⟩).map g').dvd_mul_left.1 this
    · exact (unit _ (by simpa using hu i l)).dvd
  have ht (j) : φ (H.t E j) = h (X (.inr j)) := (reg (E.b j)).left (by simpa [hπ, hf, sq] using congrArg φ (H.eq E j).symm)
  refine ⟨θ.comp φ, by simp [hπ, θg], by simp [hf, θh], by simp [ht, θh], fun i l r n d => ?_⟩
  simpa [θh] using map_dvd θ (dvd_of_flat flat (Sum.inl_injective.ne n) (a := φ r) (by simpa [hf] using map_dvd φ d))

include H E

theorem exists_lift {N : Ideal C} (hN : N ^ 2 = ⊥) (φ : R →+* C ⧸ N) (unit : ∀ c ∉ y, IsUnit (φ (π c))) (g : A →+* C) (u : ι → C) (v : E.σ → C)
    (hg : ∀ a, Ideal.Quotient.mk N (g a) = φ (π a)) (hu : ∀ i, Ideal.Quotient.mk N (u i) = φ (f i))
    (hv : ∀ j, Ideal.Quotient.mk N (v j) = φ (H.t E j)) (e : ∀ j, g (E.s j) = u (E.b j) * v j) :
    ∃ ψ : R →+* C, (∀ a, ψ (π a) = g a) ∧ (∀ r, Ideal.Quotient.mk N (ψ r) = φ r) ∧ ∀ i, ψ (f i) = u i := by
  obtain ⟨ψ, a, b, c, -⟩ := H.exists_hom E g (fun c n => Smoothness.isUnit_of_mk hN (hg c ▸ unit c n)) u
    (fun i n => Smoothness.isUnit_of_mk hN (hu i ▸ H.isUnit φ unit n)) v e
  exact ⟨ψ, a, H.ext E ((Ideal.Quotient.mk N).comp ψ) φ unit (by simpa [a]) (by simpa [b]) (by simpa [c]), b⟩

theorem exists_lift_zero {N : Ideal C} (hN : N ^ 2 = ⊥) (h : k →+* C) (φ : R →+* C ⧸ N)
    (lin : ∀ x, Ideal.Quotient.mk N (h x) = φ (π (algebraMap k A x))) (unit : ∀ c ∉ y, IsUnit (φ (π c))) :
    ∃ ψ : R →+* C, (∀ x, ψ (π (algebraMap k A x)) = h x) ∧ (∀ r, Ideal.Quotient.mk N (ψ r) = φ r) ∧ ∀ i, φ (f i) = 0 → ψ (f i) = 0 := by
  have (x : C ⧸ N) : ∃ c, Ideal.Quotient.mk N c = x ∧ (x = 0 → c = 0) := by
    obtain rfl | n := eq_or_ne x 0
    · exact ⟨0, rfl, fun _ => rfl⟩
    · simpa [n] using Ideal.Quotient.mk_surjective x
  choose up hup zero using this
  obtain ⟨g, e, hg⟩ := liftsAt_polynomial E.independent E.smooth C N hN (eval₂Hom h fun j => up (φ (f (E.b j))) * up (φ (H.t E j))) (φ.comp π)
    (fun p => by
      simp only [← RingHom.comp_apply]
      exact DFunLike.congr_fun (ringHom_ext (by simp [lin]) (by simp [hup, H.eq E])) p) unit
  obtain ⟨ψ, a, b, c⟩ := H.exists_lift E hN φ unit g _ _ hg (fun _ => hup _) (fun _ => hup _) fun j => by simpa using e (X j)
  exact ⟨ψ, fun x => by simpa [a] using e (.C x), b, fun i z => (c i).trans (zero _ z)⟩

theorem smooth (l : w.comap π ≤ y) : LiftsAt (π.comp (algebraMap k A)) w := fun _ _ _ hN h φ e u =>
  (H.exists_lift_zero E hN h φ e fun _ n => u _ fun m => n (l m)).imp fun _ h => ⟨h.1, h.2.1⟩

theorem smooth_cut {i : ι} {w : Ideal (R ⧸ Ideal.span {f i})} (l : w.comap ((Ideal.Quotient.mk _).comp π) ≤ y) :
    LiftsAt ((Ideal.Quotient.mk _).comp (π.comp (algebraMap k A))) w := fun _ _ _ hN h φ e u => by
  obtain ⟨ψ, a, b, c⟩ := H.exists_lift_zero E hN h (φ.comp (Ideal.Quotient.mk _)) e fun _ n => u _ fun m => n (l m)
  exact ⟨Ideal.Quotient.lift _ ψ ((Ideal.span_singleton_le_iff_mem (RingHom.ker ψ)).2 (c i (by simp))), a, Ideal.Quotient.mk_surjective.forall.2 b⟩

theorem smooth_centre [Subsingleton ι] {i : ι} {w : Ideal (R ⧸ Ideal.span {f i})} (l : w.comap ((Ideal.Quotient.mk _).comp π) ≤ y) :
    LiftsAt (Ideal.quotientMap (I := I i) (.span {f i}) π fun _ m => Ideal.mem_span_singleton.2 (H.dvd m)) w := fun _ _ N hN h φ e u => by
  choose up hup using Ideal.Quotient.mk_surjective (I := N)
  obtain ⟨ψ, a, b, c⟩ := H.exists_lift E hN (φ.comp (Ideal.Quotient.mk _)) (fun _ n => u _ fun m => n (l m)) (h.comp (Ideal.Quotient.mk _)) 0 _
    (fun _ => e _) (fun j => by simp [Subsingleton.elim j i]) (fun _ => hup _) fun j => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 (Subsingleton.elim (E.b j) i ▸ E.mem j)]
  exact ⟨Ideal.Quotient.lift _ ψ ((Ideal.span_singleton_le_iff_mem (RingHom.ker ψ)).2 (c i)), Ideal.Quotient.mk_surjective.forall.2 a,
    Ideal.Quotient.mk_surjective.forall.2 b⟩

omit E in
theorem smooth_away (n : ∀ i, f i ∉ w) : LiftsAt π w := fun _ _ N hN h φ e u => by
  choose s hs using fun i => Ideal.Quotient.mk_surjective (φ (f i))
  have unit (i) := Smoothness.isUnit_of_mk hN (hs i ▸ u _ (n i))
  obtain ⟨ψ, hπ, hf⟩ := H.lift h s (fun i => (unit i).isRegular) fun i _ _ => (unit i).dvd
  refine ⟨ψ, hπ, H.induction (by simpa [hπ]) (by simp +contextual) (by simp +contextual [hf, hs]) fun i a _ t eq r hr => ?_⟩
  have : Ideal.Quotient.mk N (ψ t) = φ t := (u _ (n i)).mul_left_cancel (by simpa [← hπ, eq, hf, hs] using e a)
  simp [this, hr]

theorem dvd_cancel [hw : w.IsPrime] (le : w.comap π ≤ y) {i l : ι} (n : i ≠ l) {r : R} (d : f i ∣ f l * r) : ∃ b ∉ w, f i ∣ b * r := by
  let ψ := algebraMap R (Localization.AtPrime w)
  have u (c) (n : c ∉ y) : IsUnit (ψ (π c)) := IsLocalization.map_units (M := w.primeCompl) _ ⟨_, fun m => n (le m)⟩
  obtain ⟨φ, a, b, c, h⟩ := H.exists_hom E (ψ.comp π) u (ψ ∘ f) (fun _ => H.isUnit ψ u) (ψ ∘ H.t E) (by simp [H.eq E])
  simpa [Ideal.mem_span_singleton] using (IsLocalization.algebraMap_mem_map_algebraMap_iff w.primeCompl (Localization.AtPrime w) (.span {f i}) r).1 <| by
    simpa [Ideal.map_span, Ideal.mem_span_singleton, H.ext E φ ψ u a b c] using h i l r n d

theorem exists_generic {i : ι} [(I i).IsPrime] (le : I i ≤ y) : ∃ P : Ideal R, P.IsPrime ∧ (∀ l, f l ∈ P ↔ l = i) ∧ (∀ a, π a ∈ P ↔ a ∈ I i) ∧
    ∀ M : Submonoid R, (∀ c ∉ y, π c ∈ M) → (∀ l ≠ i, f l ∈ M) → ∀ r ∈ P, ∃ m ∈ M, f i ∣ m * r := by
  classical
  obtain ⟨K, _, e, inj⟩ : ∃ (K : Type) (_ : Field K) (e : MvPolynomial (ι ⊕ E.σ) (A ⧸ I i) →+* K), ∀ p, e p = 0 ↔ p = 0 :=
    ⟨FractionRing _, inferInstance, algebraMap _ (FractionRing (MvPolynomial (ι ⊕ E.σ) (A ⧸ I i))), fun _ => IsFractionRing.to_map_eq_zero_iff⟩
  let g := e.comp (MvPolynomial.C.comp (Ideal.Quotient.mk (I i)))
  have zero (a) : g a = 0 ↔ a ∈ I i := by simp [g, inj, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨φ, hπ, hf, ht, -⟩ := H.exists_hom E g (fun c n => by simpa [zero] using mt (@le c) n) (fun l => if l = i then 0 else e (X (.inl l)))
    (fun l n => by simp [inj, show l ≠ i from fun e => n (e ▸ le)]) (fun j => if E.b j = i then e (X (.inr j)) else g (E.s j) / e (X (.inl (E.b j)))) fun j => by
      split_ifs with h
      · simpa [zero, h] using E.mem j
      · rw [mul_div_cancel₀]; simp [inj]
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, by simp [hf, inj], by simp [hπ, zero], fun M hM fM r (hr : φ r = 0) => ?_⟩
  let q := Ideal.Quotient.mk (Ideal.span {f i})
  let α := eval₂Hom (Ideal.quotientMap (I := I i) (.span {f i}) π fun _ m => Ideal.mem_span_singleton.2 (H.dvd m)) (q ∘ Sum.elim f (H.t E))
  obtain ⟨m, hm, -, p, h⟩ := H.generate E ((e.prod α).range.comap (φ.prod q)) M (fun a => ⟨.C (Ideal.Quotient.mk _ a), Prod.ext (hπ a).symm (eval₂Hom_C ..)⟩)
    (fun l => ⟨if l = i then 0 else X (.inl l), by split_ifs with h <;> simp [hf, h, α, q]⟩) hM
    (fun l n => by obtain rfl := not_not.1 (mt (fM l) n); exact ⟨le, fun j h => ⟨X (.inr j), by simp [ht, h, α]⟩⟩) r
  obtain rfl := (inj p).1 (by simpa [hr] using congrArg Prod.fst h)
  exact ⟨m, hm, (Ideal.Quotient.eq_zero_iff_dvd ..).1 ((congrArg Prod.snd h).symm.trans (map_zero α))⟩

theorem dvd_of_generic {i : ι} [(I i).IsPrime] {P : Ideal R} [w.IsPrime] (le : w.comap π ≤ y) (hw : f i ∈ w)
    (hP : ∀ M : Submonoid R, (∀ c ∉ I i, π c ∈ M) → (∀ l ≠ i, f l ∈ M) → ∀ r ∈ P, ∃ m ∈ M, f i ∣ m * r) {r : R} (hr : r ∈ P) : ∃ b ∉ w, f i ∣ b * r := by
  obtain ⟨Q, prime, hf, hπ, hQ⟩ := H.exists_generic E (i := i) fun a m => le (w.mem_of_dvd (H.dvd m) hw)
  obtain ⟨m, n, d⟩ := hP Q.primeCompl (fun c => (hπ c).not.2) (fun l => (hf l).not.2) r hr
  let M : Submonoid R :=
    { carrier := {m | ∀ r, f i ∣ m * r → ∃ b ∉ w, f i ∣ b * r}
      one_mem' r d := ⟨1, w.one_notMem, d⟩
      mul_mem' {m n} hm hn r d := by
        obtain ⟨b, hb, d⟩ := hm (n * r) (mul_assoc m n r ▸ d)
        obtain ⟨c, hc, d⟩ := hn (b * r) (mul_left_comm b n r ▸ d)
        exact ⟨c * b, w.primeCompl.mul_mem hc hb, mul_assoc c b r ▸ d⟩ }
  obtain ⟨m, hm, d⟩ := hQ M (fun c n r d => ⟨_, fun m => n (le m), d⟩) (fun l n r => H.dvd_cancel E le n.symm) r
    ((prime.mem_or_mem (Q.mem_of_dvd d ((hf i).2 rfl))).resolve_left n)
  exact hm r d

end IsRees
end RamanujanBound.Blowing
