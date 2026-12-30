import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.CongruentGenerators
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.CornerTerms

namespace SteinbergForms.Cover.Monomials
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac
open Filling.Divisor (poles deg)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P : Type} [Group Γ] (T : Y.Toric Γ) {m D : Filling.Divisor n} {q Q x : Frac Y 𝒰} {β : Frac Y 𝒰 × Frac Y 𝒰} {s : ℝ}
  {α : Type*} [MulAction Laurent.Sym α] [Nominal α]

structure IsMono (D m : Filling.Divisor n) (x : Frac Y 𝒰) : Prop where
  mem : x ∈ S Y 𝒰 D
  scalar : IsScalar T (D - m) x
  near : ∃ z ∈ S Y 𝒰 (D - m), Tiny (x - z)

structure IsTerm (q : Frac Y 𝒰) (D m : Filling.Divisor n) (β : Frac Y 𝒰 × Frac Y 𝒰) : Prop where
  narrow : β.2 ∈ S Y 𝒰 0
  unit : IsUnit β.1 ∧ IsUnit β.2
  mono : IsMono T D m (q * (β.1 * β.2))
  apart : q * (β.1 * β.2) ⫫ β.2

def Generates (s : ℝ) (q : Frac Y 𝒰) (D : Filling.Divisor n) (𝔉 : Finset (Frac Y 𝒰 × Frac Y 𝒰)) : Prop :=
  ∀ ⦃p x⦄, q * x ∈ S Y 𝒰 D → Above p (q * x) → InSpan s p 𝔉 x

variable {T}

theorem IsMono.smul (h : IsMono T D m x) (g : Laurent.Sym) : IsMono T D m (g • x) :=
  have ⟨_, a, t⟩ := h.near
  ⟨smul_S g h.mem, fun b => move_smul T _ g x ▸ (h.scalar b).smul g, _, smul_S g a, smul_sub g x _ ▸ t.smul g⟩

theorem IsMono.gauss (h : IsMono T D m x) (d : Y.gauss.height D = 0) (e : Y.gauss.height m = 0) : IsGauss x := h.scalar.hasVal.of_eq (by simp [d, e])

theorem IsTerm.smul (h : IsTerm T q D m β) (g : Laurent.Sym) : IsTerm T (g • q) D m (g • β) :=
  ⟨smul_S g h.narrow, by simpa using h.unit, by simpa using h.mono.smul g, by simpa using h.apart.smul g⟩

variable [n.AtLeastTwo]

open Classical in
theorem IsNet.generates {𝓜} (net : IsNet Y s (deg D) 𝓜) {β : 𝓜 → _} (h : ∀ m : 𝓜, IsTerm T q D m (β m)) (u : IsUnit q) (d : Y.gauss.height D = 0) :
    Generates s q D (Finset.univ.image β) := fun p x mx int E nn le => by
  choose z mz t using fun m => (h m).mono.near
  have g (m : 𝓜) := (t m).symm.hasVal ((h m).mono.gauss d (net.height m m.2))
  have mi (m : 𝓜) := inv_S (mz m) (g m).unit (by simp [net.deg_eq])
  obtain ⟨b, k, e⟩ := net.exists_sum (G := fun m => q * ((β m).1 * (β m).2) * (z m)⁻¹) (D := D + E) (fun m => mul_S (h m).mono.mem (mi m))
    (fun m => mul_inv (g m).unit ▸ (t m).right (g m).above_inv) (by rwa [map_add, add_comm, add_le_add_iff_left]) (S_mono mx (by simpa)) int
  refine ⟨fun γ => ∑ m with β m = γ, (z m)⁻¹ * b m, fun γ => ⟨sum_mem fun m _ => mul_S (mi m) (k m).1,
    above_iff.2 (sum_mem fun m _ => above_iff.1 ((g m).above_inv.mul (k m).2))⟩, u.mul_left_cancel ?_⟩
  rw [Finset.sum_image' (fun m => (β m).1 * (β m).2 * ((z m)⁻¹ * b m)) fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (by simp +contextual)]
  simp only [e, Finset.mul_sum, mul_assoc]

variable {G : DimGroup} [MulAction G P] {V : Variety K G P} [V.Generating] {v : V.Var} {φ : Mapped T v} {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m}
  {h : v.IsForms 𝒰 𝒜} (ρ : φ.Hodge h) {L M : 𝒜.Line}

theorem exists_line (w : Width) (z : α) : ∃ L q, ρ.Iso L (poles n (ρ.map w)) q ∧ (φ.data h).width L = w ∧ (L, q) ⫫ z := by
  obtain ⟨L, l, rfl⟩ := (φ.data h).exists_line' w
  obtain ⟨q, a⟩ := ρ.exists_iso l
  obtain ⟨g, d⟩ := exists_apart_copy (L, q) z
  exact ⟨_, _, a.smul g, (φ.data h).width_smul g L, d⟩

def Holds (M : 𝒜.Line) (Q : Frac Y 𝒰) (D m : Filling.Divisor n) : Prop :=
  ∀ ⦃L q⦄, ρ.Iso L D q → (L, q) ⫫ (M, Q) → ∃ β, β.1 ∈ φ.Hom 1 (L * M) ∧ IsTerm T (q * Q) D m β

variable {ρ}

theorem Holds.of_fresh (z : α) (k : ∀ L q, ρ.Iso L D q → (L, q) ⫫ z → ∃ β, β.1 ∈ φ.Hom 1 (L * M) ∧ IsTerm T (q * Q) D m β) : Holds ρ M Q D m := fun L q a d => by
  obtain ⟨g, fix, ap⟩ := d.symm.exists_copy z
  obtain ⟨β, hom, t⟩ := k _ _ (a.smul g⁻¹) (by simpa using ap.symm.smul g⁻¹)
  rw [Prod.smul_mk, Prod.mk.injEq] at fix
  exact ⟨g • β, by simpa [fix] using (φ.data h).smul_hom g hom, by simpa [fix] using t.smul g⟩

theorem Holds.mul (k : Holds ρ M Q D m) (a : ρ.Iso L 0 q) (d : (L, q) ⫫ (M, Q)) : Holds ρ (L * M) (q * Q) D m := .of_fresh (L, q, M, Q) fun N r b e => by
  split_apart
  have c := b.mul a (by separate)
  rw [add_zero] at c
  rw [← mul_assoc N, ← mul_assoc r]; exact k c (by separate)

variable (o : ρ.Onto)
include o

theorem holds_mul {t} (a : ρ.Iso L D q) (b : ρ.Iso M (-D) Q) (hom : t ∈ φ.Hom 1 L) (k : IsMono T D m (q * t)) (d : (M, Q) ⫫ (L, q, t)) :
    Holds ρ (M * L) (Q * q) D m := .of_fresh (M, Q, L, q, t) fun N r c e => by
  split_apart
  have i := c.mul b (by separate)
  obtain ⟨γ, mγ, u, ap⟩ := o.exists_unit i (by simp) (z := (L, q, t)) (by separate)
  split_apart
  replace w := i.unit.mul u
  have e : r * (Q * q) * (t * γ * (r * Q * γ)⁻¹) = q * t := by
    rw [← mul_assoc r, mul_assoc t, mul_assoc (r * Q), ← mul_assoc q, left_comm (r * Q) (q * t), ← mul_assoc (r * Q), mul_inv w, mul_one]
  exact ⟨(t * γ, (r * Q * γ)⁻¹), (φ.data h).comp ((φ.data h).twist hom i.isLine (by separate) (one_mul _).symm (by ac_rfl)) mγ,
    by simpa using inv_S (i.mult γ mγ) w (by simp), ⟨(a.unit.mul_left_iff.1 k.scalar.hasVal.unit).mul u, isUnit_inv w⟩, by rwa [e], by rw [e]; dsimp only; separate⟩

variable (F : T.Flags)
include F

theorem exists_holds (nn : 0 ≤ m) (e : deg m = deg D) (z : α) : ∃ M Q, ρ.Iso M 0 Q ∧ (M, Q) ⫫ z ∧ Holds ρ M Q D m := by
  obtain ⟨L, q, t, a, d⟩ := o.exists_section F nn z
  obtain ⟨u, mu, su, du⟩ := exists_scalar 𝒰 T (E := D - m) (by simp [e]) z
  obtain ⟨M, Q, b, -, dM⟩ := exists_line ρ (-(φ.data h).width L) (z, L, q, t, u)
  rw [map_neg, ← a.iso.deg_eq, e, map_neg] at b
  obtain ⟨w, mw, uw, dw⟩ := exists_unit_apart Y 𝒰 (D := poles n (deg D) - D) (by simp) (z, L, q, t, u)
  split_apart
  have a' : ρ.Iso L D (u * q) := a.iso.left mu su.hasVal.unit (by simp [e])
  have b' : ρ.Iso M (-D) (w * Q) := b.left mw uw (by simp)
  have f := a.iso.mult t a.hom
  refine ⟨_, _, neg_add_cancel D ▸ b'.mul a' (by separate), ⟨by separate, by separate⟩, holds_mul o a' b' a.hom ?_ (by separate)⟩
  rw [mul_assoc]
  refine ⟨mul_S mu f, fun g => ?_, u, mu, by simpa using a.tiny.left su.hasVal.above⟩
  rw [map_mul]
  exact (su g).mul (Tiny.hasVal (by simpa using a.tiny.move T (sub_mem f (exact_le (exact_mono one_exact nn))) (1, g)) .one)

theorem exists_holds_all (s : Finset (Filling.Divisor n × Filling.Divisor n)) (z : α) :
    ∃ M Q, ρ.Iso M 0 Q ∧ (M, Q) ⫫ z ∧ ∀ x ∈ s, 0 ≤ x.2 → deg x.2 = deg x.1 → Holds ρ M Q x.1 x.2 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 1, ρ.iso_one, by separate, by simp⟩
  | cons x s _ ih =>
    obtain ⟨M, Q, a, d, k⟩ := ih
    simp only [Finset.forall_mem_cons]
    by_cases! p : 0 ≤ x.2 ∧ deg x.2 = deg x.1; swap
    · exact ⟨M, Q, a, d, fun a b => (p a b).elim, k⟩
    obtain ⟨N, r, b, e, l⟩ := exists_holds o F p.1 p.2 (z, M, Q)
    split_apart
    exact ⟨_, _, add_zero (0 : Filling.Divisor n) ▸ a.mul b (by separate), ⟨by separate, by separate⟩, fun _ _ => l.mul a (by separate),
      fun y m p q => by rw [mul_comm M, comm Q r]; exact (k y m p q).mul b (by separate)⟩

end SteinbergForms.Cover.Monomials
