import Gln.GaussianModel.RankTwo.Planes.Polynomials.AdmissibleRing
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations Maass Planes Filter Polynomial Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {I : Type} [Countable I]

variable (τ) in
@[reducible] def along (𝒰 : Ultrafilter I) (q : I → ℕ+) : Scale where
  I := I × τ
  𝒰 := uiter 𝒰 fun _ => τ.𝒰
  N i := q i.1 * τ.N i.2
  tendsto_N := tendsto_atTop.2 fun n => eventually_uiter.2 <| .of_forall fun i =>
    (τ.tendsto_N.eventually_ge_atTop n).mono fun _ h => h.trans (Nat.le_mul_of_pos_left _ (q i).2)
  base i := q i.1 * τ.N i.2
  base_pos i := Nat.mul_pos (q i.1).2 (τ.N_pos _)
  base_le _ := le_rfl
  le_base := ⟨1, .of_forall fun _ => (pow_one _).ge⟩

variable {𝒰 : Ultrafilter I} {q : I → ℕ+} {R : I → (τ → Qbar) → Prop}

theorem eventually_along {p : along τ 𝒰 q → Prop} : (∀ᶠ x in (along τ 𝒰 q).𝒰, p x) ↔ ∀ᶠ i in 𝒰, ∀ᶠ n in τ.𝒰, p (i, n) := .rfl

omit [Countable I] in
theorem eventually_forall_of_choice {T : I → Type*} [∀ i, Nonempty (T i)] {H P : ∀ i, T i → Prop}
    (h : ∀ x : ∀ i, T i, (∀ᶠ i in 𝒰, H i (x i)) → ∀ᶠ i in 𝒰, P i (x i)) : ∀ᶠ i in 𝒰, ∀ x, H i x → P i x := by
  by_contra n
  have k (i) : ∃ x, (¬∀ x, H i x → P i x) → H i x ∧ ¬P i x := by
    by_cases e : ∀ x, H i x → P i x
    · exact ⟨Classical.arbitrary _, fun n => (n e).elim⟩
    · obtain ⟨x, a, b⟩ := not_forall₂.1 e; exact ⟨x, fun _ => ⟨a, b⟩⟩
  choose x k using k
  have m := (𝒰.eventually_not.2 n).mono k
  obtain ⟨i, a, b⟩ := (m.and (h x (m.mono fun _ h => h.1))).exists
  exact a.2 b

theorem poly_at {d : along τ 𝒰 q → ℕ} : (along τ 𝒰 q).Poly d → ∀ᶠ i in 𝒰, τ.Poly fun n => d (i, n)
  | ⟨j, h⟩ => (eventually_along.1 h).mono fun i h => (((Scale.Poly.const (q i)).mul .N).pow j).mono h

theorem short_at {d : along τ 𝒰 q → ℕ} : Short d → ∀ᶠ i in 𝒰, Short fun n => d (i, n)
  | ⟨c, h⟩ => (eventually_along.1 h).mono fun i h => ⟨c * q i, h.mono fun _ h => h.trans_eq (mul_assoc ..).symm⟩

variable (𝒰 q R) in
def Along (x : along τ 𝒰 q → Qbar) : Prop := ∀ᶠ i in 𝒰, R i fun n => x (i, n)

theorem entries_along {ι ι' : along τ 𝒰 q → Type} {a : ∀ i, Matrix (ι' i) (ι i) Qbar} :
    Entries (Along 𝒰 q R) a ↔ ∀ᶠ i in 𝒰, Entries (R i) fun n => a (i, n) :=
  ⟨fun h => (eventually_forall_of_choice (T := fun _ => τ → Qbar) (H := fun i x => ∀ᶠ n in τ.𝒰, ∃ u v, a (i, n) u v = x n) (P := R)
    fun x m => @h (fun i => x i.1 i.2) m).mono fun _ h x => h x, fun h _ m => (h.and (eventually_along.1 m)).mono fun _ h => h.1 h.2⟩

instance [∀ i, SumClosed (R i)] : SumClosed (Along 𝒰 q R) where
  congr h e := (h.and (eventually_along.1 e)).mono fun _ h => SumClosed.congr h.1 h.2
  neg h := h.mono fun _ => SumClosed.neg
  long_sum {_ s f} p h := ((poly_at p).and (eventually_forall_of_choice (T := fun _ => τ → Qbar)
    (H := fun i x => ∀ᶠ n in τ.𝒰, ∃ u ∈ s (i, n), f (i, n) u = x n) (P := R) fun x m => h (fun i => x i.1 i.2) m)).mono fun _ h => SumClosed.long_sum h.1 h.2

instance [∀ i, RingClosed (R i)] : RingClosed (Along 𝒰 q R) where
  one := .of_forall fun _ => RingClosed.one
  mul h k := (h.and k).mono fun _ h => RingClosed.mul h.1 h.2

instance [∀ i, PolyClosed (R i)] : PolyClosed (Along 𝒰 q R) := ⟨fun s _ => (short_at s).mono fun _ s => PolyClosed.choose s _⟩

variable (𝒰 q) in
def widthAlong (Q : I → Width τ) (h : (along τ 𝒰 q).Poly fun i => Q i.1 i.2) : Width (along τ 𝒰 q) :=
  ⟨fun i => Q i.1 i.2, fun _ => Width.pos .., h, tendsto_atTop.2 fun n => eventually_along.2 <| .of_forall fun i => (Q i).tendsto.eventually_ge_atTop n⟩

variable {Q : I → Width τ} {hQ : (along τ 𝒰 q).Poly fun i => Q i.1 i.2}

theorem widthAlong_val (i) : widthAlong 𝒰 q Q hQ i = Q i.1 i.2 := rfl

theorem widthAlong_len (t i) : (widthAlong 𝒰 q Q hQ).len t i = (Q i.1).len t i.2 := rfl

theorem ratio_along {d : along τ 𝒰 q → ℕ} {t : I → ℝ} {c} (h : ∀ᶠ i in 𝒰, (Q i).Ratio (fun n => d (i, n)) (t i)) (l : Tendsto t 𝒰 (𝓝 c)) :
    (widthAlong 𝒰 q Q hQ).Ratio d c :=
  tendsto_nhds.2 fun _ o m => eventually_along.2 <| (h.and (l.eventually (o.mem_nhds m))).mono fun _ h => h.1 (o.mem_nhds h.2)

variable {f g : along τ 𝒰 q → Qbar[X]} {T : along τ 𝒰 q → Qbar[X] → Qbar[X]}

theorem coeffs_along : Coeffs (Along 𝒰 q R) f ↔ ∀ᶠ i in 𝒰, Coeffs (R i) fun n => f (i, n) :=
  ⟨fun h => (eventually_forall_of_choice (T := fun _ => τ → ℕ) (H := fun _ _ => True) (P := fun i k => R i fun n => (f (i, n)).coeff (k n))
    fun k _ => h fun i => k i.1 i.2).mono fun _ h k => h k trivial, fun h _ => h.mono fun _ h => h _⟩

theorem isPoly_at (h : IsPoly (Along 𝒰 q R) f) : ∀ᶠ i in 𝒰, IsPoly (R i) fun n => f (i, n) :=
  ((short_at h.short).and (coeffs_along.1 h.coeffs)).mono fun _ h => ⟨h.1, h.2⟩

theorem isPoly_along (h : ∀ᶠ i in 𝒰, IsPoly (R i) fun n => f (i, n)) (s : Short fun i => (f i).natDegree) : IsPoly (Along 𝒰 q R) f :=
  ⟨s, coeffs_along.2 (h.mono fun _ h => h.coeffs)⟩

theorem isOper_along (l : ∀ i, IsLinearMap Qbar (T i)) (h : ∀ᶠ i in 𝒰, IsOper (R i) fun n => T (i, n))
    (s : ∀ f : along τ 𝒰 q → Qbar[X], (Short fun i => (f i).natDegree) → Short fun i => (T i (f i)).natDegree) : IsOper (Along 𝒰 q R) T :=
  ⟨l, fun p => isPoly_along ((h.and (isPoly_at p)).mono fun _ h => h.1.poly h.2) (s _ p.short)⟩

theorem isOper_along_of_le (l : ∀ i, IsLinearMap Qbar (T i)) (h : ∀ᶠ i in 𝒰, IsOper (R i) fun n => T (i, n)) (s : ∀ i p, (T i p).degree ≤ p.degree) :
    IsOper (Along 𝒰 q R) T := isOper_along l h fun _ k => k.mono (.of_forall fun _ => natDegree_le_natDegree (s ..))

theorem isOper_along_of_add {d : along τ 𝒰 q → ℕ} (l : ∀ i, IsLinearMap Qbar (T i)) (h : ∀ᶠ i in 𝒰, IsOper (R i) fun n => T (i, n)) (b : Short d)
    (s : ∀ i p, (T i p).natDegree ≤ p.natDegree + d i) : IsOper (Along 𝒰 q R) T := isOper_along l h fun _ k => (k.add b).mono (.of_forall fun _ => s ..)

theorem isMonic_along [(widthAlong 𝒰 q Q hQ).Linear] {t : I → ℝ} {c} (m : ∀ i, (f i).Monic)
    (h : ∀ᶠ i in 𝒰, IsMonic (R i) (Q i) (fun n => f (i, n)) (t i)) (l : Tendsto t 𝒰 (𝓝 c)) : IsMonic (Along 𝒰 q R) (widthAlong 𝒰 q Q hQ) f c :=
  have r : (widthAlong 𝒰 q Q hQ).Ratio (fun i => (f i).natDegree) c := ratio_along (h.mono fun _ h => h.ratio) l
  ⟨m, isPoly_along (h.mono fun _ h => h.poly) (Width.short_of_ratio _ r),
    isOper_along_of_le (fun i => divByMonic_linear (m i)) (h.mono fun _ h => h.quo) fun _ _ => degree_divByMonic_le .., r⟩

theorem bezout_along [∀ i, PolyClosed (R i)] {Q' : Width (along τ 𝒰 q)} {t : I → ℝ} {c} (m : IsMonic (Along 𝒰 q R) Q' f c) (p : IsPoly (Along 𝒰 q R) g)
    (k : ∀ᶠ i in 𝒰, IsMonic (R i) (Q i) (fun n => f (i, n)) (t i)) (h : ∀ᶠ i in 𝒰, Bezout (R i) (fun n => f (i, n)) fun n => g (i, n))
    (co : ∀ i, IsCoprime (f i) (g i)) : Bezout (Along 𝒰 q R) f g := by
  have w (i : I) : ∃ v : τ → Qbar[X], (∀ n, f (i, n) ∣ 1 - v n * g (i, n)) ∧ ((Bezout (R i) (fun n => f (i, n)) fun n => g (i, n)) → IsPoly (R i) v) := by
    by_cases b : Bezout (R i) (fun n => f (i, n)) fun n => g (i, n)
    · obtain ⟨u, v, -, b, e⟩ := b; exact ⟨v, fun n => ⟨u n, by linear_combination -e n⟩, fun _ => b⟩
    · choose u v e using fun n => co (i, n)
      exact ⟨v, fun n => ⟨u n, by linear_combination -e n⟩, fun k => (b k).elim⟩
  choose v d b using w
  have a : IsPoly (Along 𝒰 q R) fun i => v i.1 i.2 %ₘ f i := isPoly_along ((k.and h).mono fun i h => h.1.rem.poly (b i h.2))
    (m.poly.short.mono (.of_forall fun i => natDegree_modByMonic_le _ (m.monic i)))
  refine ⟨_, _, m.quo.poly (IsPoly.one.sub (a.mul p)), a, fun i => ?_⟩
  have e : f i ∣ 1 - v i.1 i.2 %ₘ f i * g i := by
    convert dvd_sub (d i.1 i.2) ((dvd_modByMonic_sub (v i.1 i.2) (f i)).mul_right (g i)) using 1; ring
  have := modByMonic_add_div (1 - v i.1 i.2 %ₘ f i * g i) (f i)
  rw [(modByMonic_eq_zero_iff_dvd (m.monic i)).2 e] at this
  linear_combination this

end RankTwoForms.Integers.Orbits
