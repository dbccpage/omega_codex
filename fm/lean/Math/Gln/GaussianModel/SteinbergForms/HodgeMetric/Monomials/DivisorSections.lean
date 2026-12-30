import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.TateLimitMonomial

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac Matrix
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ}

namespace Monomials

noncomputable abbrev ofInt : SL(n, ℤ) →* SL(n, ℚ_[ℓ]) := Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem exists_mat (k) (M : Matrix (Fin n) (Fin n) ℤ) (d : M.det = 1) : ∃ w : SL(n, ℤ), ∀ i j : Fin n, (ofInt w • Wall.coord k i).form j = M j i := by
  obtain ⟨M, rfl⟩ : ∃ N : SL(n, ℤ), N.1 = M := ⟨⟨M, d⟩, rfl⟩
  suffices ∃ w : SL(n, ℤ), Wall.mat k (ofInt w) = (ofInt M).1 from this.imp fun w e i j => by
    change (Wall.mat k _ *ᵥ Pi.single i 1) j = _
    rw [e, mulVec_single_one]; rfl
  fin_cases k
  exacts [⟨M, rfl⟩, ⟨M.transpose⁻¹, show ((ofInt M.transpose⁻¹)⁻¹).1ᵀ = _ by rw [_root_.map_inv, inv_inv]; rfl⟩]

theorem exists_weyl [NeZero n] (k i) : ∃ w : SL(n, ℤ), ofInt w • Wall.pole n k = .coord k i := by
  obtain rfl | ne := eq_or_ne i (pole n k)
  · exact ⟨1, by simp⟩
  obtain ⟨w, e⟩ := exists_mat k (transvection (pole n k) i (-1) * transvection i (pole n k) 1) (by simp [ne, ne.symm])
  refine ⟨w, Wall.ext rfl (funext fun j => ?_)⟩
  rw [e, mul_transvection_apply_same]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Wall.coord_form, Pi.single_apply, and_true]
  split_ifs <;> first | omega | simp

@[simp] theorem poles_single [NeZero n] (k r) : poles n (Pi.single k r) = .single (.pole n k) r := by fin_cases k <;> simp [Divisor.poles_apply]

theorem flag_induction [n.AtLeastTwo] {C : Filling.Divisor n → Prop} (add : ∀ D E, C D → C E → C (D + E))
    (flag : ∀ (b : SL(n, ℚ_[ℓ])), ∀ Ψ ≥ 0, C ((poles n Ψ).mapDomain (b • ·))) {m} (p : 0 ≤ m) : C m := by
  rw [← m.sum_single]
  refine Finset.sum_induction _ C add (by simpa using flag 1 0 le_rfl) fun l _ => ?_
  obtain ⟨b, k, i, e⟩ := l.exists_eq
  obtain ⟨w, f⟩ := exists_weyl k i
  simpa [mul_smul, f, e] using flag (b * ofInt w) (Pi.single k (m l)) (Pi.single_nonneg.2 (p l))

end Monomials

namespace Mapped.Hodge
open Monomials
variable [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} [V.Generating] {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v}
  {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} (ρ : φ.Hodge h) {L L' : 𝒜.Line} {m D D' : Filling.Divisor n} {p q t e : Frac Y 𝒰}
  {α : Type*} [MulAction Laurent.Sym α] [Nominal α]

def Onto : Prop := ∀ Ψ ≥ 0, ∃ w ≥ 0, ρ.map w = Ψ

structure Section (L : 𝒜.Line) (m : Filling.Divisor n) (q t : Frac Y 𝒰) : Prop where
  iso : ρ.Iso L m q
  hom : t ∈ φ.Hom 1 L
  tiny : Tiny (q * t - 1)

structure Cosection (L : 𝒜.Line) (m : Filling.Divisor n) (p e : Frac Y 𝒰) : Prop where
  iso : ρ.Iso L (-m) p
  hom : e ∈ φ.Hom L 1
  tiny : Tiny (e * p⁻¹ - 1)

variable {ρ}

theorem Section.unit (a : ρ.Section L m q t) : IsUnit t := a.iso.unit.mul_left_iff.1 (a.tiny.hasVal .one).unit

theorem Cosection.unit (a : ρ.Cosection L m p e) : IsUnit e := (isUnit_inv a.iso.unit).mul_right_iff.1 (a.tiny.hasVal .one).unit

theorem Section.smul (a : ρ.Section L m q t) (g : Laurent.Sym) : ρ.Section (g • L) m (g • q) (g • t) :=
  ⟨a.iso.smul g, by simpa using (φ.data h).smul_hom g a.hom, by simpa [smul_sub] using a.tiny.smul g⟩

theorem Cosection.smul (a : ρ.Cosection L m p e) (g : Laurent.Sym) : ρ.Cosection (g • L) m (g • p) (g • e) :=
  ⟨a.iso.smul g, by simpa using (φ.data h).smul_hom g a.hom, by simpa [smul_sub, perm_inv] using a.tiny.smul g⟩

theorem Section.mul (a : ρ.Section L D q t) (b : ρ.Section L' D' p e) (d : (L, q, t) ⫫ (L', p, e)) : ρ.Section (L * L') (D + D') (q * p) (t * e) := by
  split_apart
  exact ⟨a.iso.mul b.iso (by separate), (φ.data h).comp ((φ.data h).twist a.hom b.iso.isLine (by separate) (one_mul _).symm rfl) b.hom,
    by simpa only [mul_assoc, left_comm p t] using a.tiny.mul_one b.tiny⟩

theorem Cosection.mul (a : ρ.Cosection L D q t) (b : ρ.Cosection L' D' p e) (d : (L, q, t) ⫫ (L', p, e)) : ρ.Cosection (L * L') (D + D') (q * p) (e * t) := by
  split_apart
  exact ⟨neg_add D D' ▸ a.iso.mul b.iso (by separate), (φ.data h).comp b.hom ((φ.data h).twist a.hom b.iso.isLine (by separate) rfl (one_mul _).symm),
    by simpa only [inv_mul_rev a.iso.unit b.iso.unit, mul_assoc, left_comm t p⁻¹] using b.tiny.mul_one a.tiny⟩

namespace Onto
variable (o : ρ.Onto)
include o

theorem injective : Function.Injective ρ.map := (LinearMap.injective_iff_surjective (f := ρ.map.toLinearMap)).2 fun Ψ =>
  have ⟨⟨a, _, p⟩, b, _, q⟩ := And.intro (o _ (posPart_nonneg Ψ)) (o _ (negPart_nonneg Ψ))
  ⟨a - b, by simp [p, q]⟩

theorem exists_unit (a : ρ.Iso L D q) (d : deg D = 0) {z : α} (ap : L ⫫ z) : ∃ γ ∈ φ.Hom 1 L, IsUnit γ ∧ γ ⫫ z :=
  (φ.data h).exists_unit 𝒜.isLine_one a.isLine (o.injective (by rw [← a.deg_eq, d, Data.width_one, map_zero])).le z

theorem exists_section (F : T.Flags) (nn : 0 ≤ m) (z : α) : ∃ L q t, ρ.Section L m q t ∧ (L, q, t) ⫫ z := by
  suffices ∃ L q t, ρ.Section L m q t from have ⟨L, q, t, a⟩ := this; have ⟨g, d⟩ := exists_apart_copy (L, q, t) z; ⟨_, _, _, a.smul g, d⟩
  refine flag_induction (C := fun m => ∃ L q t, ρ.Section L m q t)
    (fun _ _ ⟨L, q, t, a⟩ ⟨L', p, e, b⟩ => have ⟨g, d⟩ := exists_apart_copy (L, q, t) (L', p, e); ⟨_, _, _, (a.smul g).mul b d⟩) (fun b Ψ nef => ?_) nn
  obtain ⟨w, p, rfl⟩ := o Ψ nef
  obtain ⟨L, l, rfl⟩ := (φ.data h).exists_line' w
  obtain ⟨q, a⟩ := ρ.exists_iso l
  obtain ⟨t, m, u⟩ := (φ.data h).exists_unit' 𝒜.isLine_one l ((φ.data h).width_one.trans_le p)
  obtain ⟨g, k, z, mz, uz, tiny, -⟩ := exists_tate F (a.mult t m) (a.unit.mul u) b
  exact ⟨_, z⁻¹ * move T g q, move T g t, (a.move (d := Finsupp.lmapDomain ℝ ℝ (b • ·) ∘ₗ poles n) g k (by simp) rfl).left (inv_S mz uz (by simp)) (isUnit_inv uz) (by simp) (by simp),
    by simpa using φ.move_hom h g m, by simpa [mul_assoc] using tiny⟩

theorem exists_cosection (F : T.Flags) (nn : 0 ≤ m) (z : α) : ∃ L p e, ρ.Cosection L m p e ∧ (L, p, e) ⫫ z := by
  suffices ∃ L q t, ρ.Cosection L m q t from have ⟨L, q, t, a⟩ := this; have ⟨g, d⟩ := exists_apart_copy (L, q, t) z; ⟨_, _, _, a.smul g, d⟩
  refine flag_induction (C := fun m => ∃ L q t, ρ.Cosection L m q t)
    (fun _ _ ⟨L, q, t, a⟩ ⟨L', p, e, b⟩ => have ⟨g, d⟩ := exists_apart_copy (L, q, t) (L', p, e); ⟨_, _, _, (a.smul g).mul b d⟩) (fun b Ψ nef => ?_) nn
  obtain ⟨w, p, rfl⟩ := o Ψ nef
  obtain ⟨L, l, e⟩ := (φ.data h).exists_line' (-w)
  obtain ⟨q, a⟩ := ρ.exists_iso l
  rw [e] at a
  obtain ⟨t, m, u⟩ := (φ.data h).exists_unit' l 𝒜.isLine_one (by rw [e, Data.width_one]; exact neg_nonpos.2 p)
  obtain ⟨g, k, z, mz, uz, -, tiny⟩ := exists_tate (w := ρ.map w) F (by simpa using a.mul_inv_mem_of_iso_of_mem_hom m) (u.mul (isUnit_inv a.unit)) b
  exact ⟨_, z * move T g q, move T g t, (a.move (d := Finsupp.lmapDomain ℝ ℝ (b • ·) ∘ₗ poles n) g k (by simp) rfl).left mz uz (by simp) (by simp only [map_neg, zero_add]; rfl),
    by simpa using φ.move_hom h g m, by simpa [mul_assoc, inv_mul_rev uz (a.unit.map _), map_inv_of _ a.unit] using tiny⟩

end Onto
end Mapped.Hodge
end SteinbergForms.Cover
