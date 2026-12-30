import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
variable {p n : ℕ} [Fact p.Prime]

def BrauerNesbittIrreducible : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (H : Type) [Group H] (ρ₁ ρ₂ : H →* GL (Fin n) K),
  (∀ h, (ρ₁ h).val.trace = (ρ₂ h).val.trace) →
  (∀ V : Submodule K (Fin n → K), (∀ h, ∀ v ∈ V, (ρ₁ h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  ∃ X : GL (Fin n) K, ∀ h, ρ₂ h = X * ρ₁ h * X⁻¹
def BrauerNesbittSemisimple : Prop := ∀ (E H : Type) [Field E] [IsAlgClosed E] [CharZero E] [Group H] (n : ℕ)
  (ρ ρ' : H →* Matrix (Fin n) (Fin n) E),
  (∀ U : Submodule E (Fin n → E), (∀ g, ∀ v ∈ U, ρ g *ᵥ v ∈ U) → ∃ W, (∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W) ∧ IsCompl U W) →
  (∀ U : Submodule E (Fin n → E), (∀ g, ∀ v ∈ U, ρ' g *ᵥ v ∈ U) → ∃ W, (∀ g, ∀ v ∈ W, ρ' g *ᵥ v ∈ W) ∧ IsCompl U W) →
  (∀ g, (ρ g).trace = (ρ' g).trace) → ∃ X : GL (Fin n) E, ∀ g, X.val * ρ g = ρ' g * X.val

lemma rep_one {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) : ρ 1 = 1 := by
  have := h.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact (mul_eq_left.1 this.symm)

def hm {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) : ↥(Gal k) →* GL (Fin n) (Ql p) where
  toFun g := ρ g
  map_one' := rep_one h
  map_mul' a b := h.1 a a.2 b b.2

def mh {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) : ↥(Gal k) →* Matrix (Fin n) (Fin n) (Ql p) :=
  (Units.coeHom _).comp (hm h)

@[simp] lemma repMonoidHom_apply {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) (g : ↥(Gal k)) : hm h g = ρ g := rfl
@[simp] lemma repMatrixHom_apply {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) (g : ↥(Gal k)) : mh h g = (ρ g).val := rfl

lemma semisimple_iff₂ {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) : IsSemisimpleOver k ρ ↔
    ∀ U : Submodule (Ql p) (Fin n → Ql p), (∀ g, ∀ v ∈ U, mh h g *ᵥ v ∈ U) →
      ∃ W, (∀ g, ∀ v ∈ W, mh h g *ᵥ v ∈ W) ∧ IsCompl U W := by
  have st : ∀ U, Stab k ρ U ↔ ∀ g, ∀ v ∈ U, mh h g *ᵥ v ∈ U := fun U =>
    ⟨fun hU g v hv => hU g g.2 v hv, fun hU g hg v hv => hU ⟨g, hg⟩ v hv⟩
  simp only [IsSemisimpleOver, st]

theorem bn1 (B : BrauerNesbittSemisimple) (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (ρ' : Rep p n) (hρ' : IsRep k ρ')
    (h : IsSemisimpleOver k ρ) (h' : IsSemisimpleOver k ρ') (e : ∀ g ∈ Gal k, trc ρ g = trc ρ' g) : Iso k ρ ρ' := by
  obtain ⟨X, hX⟩ := B (Ql p) (↥(Gal k)) n (mh hρ) (mh hρ') ((semisimple_iff₂ hρ).1 h) ((semisimple_iff₂ hρ').1 h')
    (fun g => e g g.2)
  refine ⟨X, fun g hg => ?_⟩
  have := hX ⟨g, hg⟩
  simp only [repMatrixHom_apply] at this
  ext1
  simp only [Units.val_mul]
  rw [this, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem bn2 (B : BrauerNesbittIrreducible) (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (ρ' : Rep p n) (hρ' : IsRep k ρ')
    (h : Irr k ρ) (e : ∀ g ∈ Gal k, trc ρ g = trc ρ' g) : Iso k ρ ρ' := by
  obtain ⟨X, hX⟩ := B (Ql p) n (↥(Gal k)) (hm hρ) (hm hρ') (fun g => e g g.2)
    (fun V hV => h V fun g hg v hv => hV ⟨g, hg⟩ v hv)
  exact ⟨X, fun g hg => hX ⟨g, hg⟩⟩

def CliffP : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k K : Fld) (ρ : Rep l n), IsFiniteOverRat K → k ≤ K →
  (∀ a ∈ Gal k, ∀ b ∈ Gal k, ρ (a * b) = ρ a * ρ b) → IsSemisimpleOver k ρ → IsSemisimpleOver K ρ

theorem bn3 (C : CliffP) (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (K : Fld) (hK : IsFiniteOverRat K)
    (kK : k ≤ K) (h : IsSemisimpleOver k ρ) : IsSemisimpleOver K ρ := C n p k K ρ hK kK hρ.1 h

end DirectSumDecomposition₂
end RegularReciprocity
end
end
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂

def IrT (E H : Type) [Field E] [Group H] : Set (H → E) :=
  {θ | ∃ (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) E),
    (0 < n ∧ ∀ V : Submodule E (Fin n → E), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) ∧
    θ = fun g => (ρ g).trace}
def IrreducibleCharactersIndependent : Prop := ∀ (E H : Type) [Field E] [CharZero E] [Group H] (M M' : Multiset (H → E)),
  (∀ a ∈ M, a ∈ IrT E H) → (∀ a ∈ M', a ∈ IrT E H) → M.sum = M'.sum → M = M'
def TraceCompositionSeries : Prop := ∀ (E H : Type) [Field E] [Group H] (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) E),
  ∃ M : Multiset (H → E), (∀ a ∈ M, a ∈ IrT E H) ∧ M.sum = (fun g => (ρ g).trace) ∧ (0 < n → M ≠ 0)

lemma sum_one {ι : Type} [Fintype ι] (c : ι → ℕ) (h1 : ∀ i, 1 ≤ c i) (h : ∑ i, c i ≤ Fintype.card ι) (i : ι) :
    c i = 1 := by
  have e : ∑ i, c i = ∑ _i : ι, 1 := le_antisymm (by simpa using h) (Finset.sum_le_sum fun i _ => h1 i)
  have := (Finset.sum_eq_sum_iff_of_le (fun i _ => h1 i)).1 e.symm i (Finset.mem_univ _)
  omega

theorem jh (Dc : TraceCompositionSeries) (Mi : IrreducibleCharactersIndependent) : AJh := by
  intro p _ k I X _ _ d e r σ _ hr hσ he
  choose M hM1 hM2 hM3 using fun i => Dc (Ql p) (↥(Gal k)) (d i) (mh (hr i).2)
  let T : X → (↥(Gal k) → Ql p) := fun x g => trc (σ x) g
  have irrσ : ∀ x, T x ∈ IrT (Ql p) ↥(Gal k) := fun x => ⟨e x, mh (hσ x).2.1,
    ⟨(hσ x).1, fun V hV => ((hσ x).2.2 V fun g hg v hv => hV ⟨g, hg⟩ v hv)⟩, rfl⟩
  have eq : (∑ i, M i) = Finset.univ.val.map T := by
    refine Mi _ _ _ _ (fun a ha => ?_) (fun a ha => ?_) ?_
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
      exact hM1 i a hi
    · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
      exact irrσ x
    · rw [Multiset.sum_sum, Finset.sum_map_val]
      funext g
      simp only [Finset.sum_apply, hM2, repMatrixHom_apply, T]
      exact he g g.2
  have cd : ∑ i, Multiset.card (M i) = Fintype.card X := by
    rw [← Multiset.card_sum, eq, Multiset.card_map]; rfl
  have c1 : ∀ i, 1 ≤ Multiset.card (M i) := fun i =>
    Nat.one_le_iff_ne_zero.2 fun h => hM3 i (hr i).1 (Multiset.card_eq_zero.1 h)
  refine ⟨?_, fun hXI x => ?_⟩
  · rw [← cd]
    calc Fintype.card I = ∑ _i : I, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => c1 i
  · have one := sum_one _ c1 (cd ▸ hXI)
    have hx : T x ∈ ∑ i, M i := eq ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ x)
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    obtain ⟨θ, hθ⟩ := Multiset.card_eq_one.1 (one i)
    have ti : T x = fun g => (mh (hr i).2 g).trace := by
      rw [← hM2 i, hθ, Multiset.sum_singleton]
      rw [hθ, Multiset.mem_singleton] at hi
      exact hi
    have tr : ∀ g ∈ Gal k, trc (r i) g = trc (σ x) g := fun g hg =>
      (congrFun ti ⟨g, hg⟩).symm
    refine ⟨i, ?_, tr⟩
    have t1 := tr 1 (one_mem _)
    simp only [trc, rep_one (hr i).2, rep_one (hσ x).2.1, Units.val_one, Matrix.trace_one,
      Fintype.card_fin] at t1
    exact_mod_cast t1

end DirectSumDecomposition₂
end RegularReciprocity
end
end
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
variable {p n : ℕ} [Fact p.Prime]

def SchurP : Prop := ∀ (E H : Type) [Field E] [IsAlgClosed E] [Group H] (n : ℕ) (ρ : H →* Matrix (Fin n) (Fin n) E),
  (0 < n ∧ ∀ V : Submodule E (Fin n → E), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  ∀ A : Matrix (Fin n) (Fin n) E, (∀ g, ρ g * A = A * ρ g) → ∃ c : E, A = c • (1 : Matrix (Fin n) (Fin n) E)

lemma rep_mul {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) {a b : AbsGaloisRat} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    ρ (a * b) = ρ a * ρ b := h.1 a ha b hb

lemma rep_inv {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) {a : AbsGaloisRat} (ha : a ∈ Gal k) : ρ a⁻¹ = (ρ a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rep_mul h (inv_mem ha) ha, inv_mul_cancel, rep_one h]

lemma rep_res {k L : Fld} {ρ : Rep p n} (h : IsRep k ρ) (le : Gal L ≤ Gal k) : IsRep L ρ :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

lemma gal_le {k L : Fld} (kL : k ≤ L) : Gal L ≤ Gal k := fun g hg => by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (kL hx)

lemma conj_mem {k L : Fld} (st : Stable (Gal k) L) {s g : AbsGaloisRat} (hs : s ∈ Gal k) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have h1 : s⁻¹ x ∈ L := st s⁻¹ (inv_mem hs) x hx
  simp only [AlgEquiv.mul_apply, hg _ h1]
  exact AlgEquiv.apply_symm_apply s x

lemma scal_comm (c : (Ql p)ˣ) (A : GL (Fin n) (Ql p)) :
    Matrix.GeneralLinearGroup.scalar (Fin n) c * A = A * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  ext1
  simp [Matrix.GeneralLinearGroup.scalar]
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

lemma scal_inj (hn : 0 < n) {c c' : (Ql p)ˣ}
    (h : Matrix.GeneralLinearGroup.scalar (Fin n) c = Matrix.GeneralLinearGroup.scalar (Fin n) c') : c = c' := by
  have := congrArg (fun A : GL (Fin n) (Ql p) => A.val ⟨0, hn⟩ ⟨0, hn⟩) h
  simp [Matrix.GeneralLinearGroup.scalar] at this
  exact Units.ext this


lemma ex_c (S : SchurP) {k L : Fld} {ρ ρ' : Rep p n} (hρ : IsRep k ρ) (hρ' : IsRep k ρ') (st : Stable (Gal k) L)
    (le : Gal L ≤ Gal k) (hn : 0 < n) (irr : Irr L ρ) (X : GL (Fin n) (Ql p)) (hX : ∀ g ∈ Gal L, ρ' g = X * ρ g * X⁻¹)
    {s : AbsGaloisRat} (hs : s ∈ Gal k) :
    ∃ c : (Ql p)ˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c * ρ' s = X * ρ s * X⁻¹ := by
  set N := (ρ s)⁻¹ * (X⁻¹ * ρ' s * X) with hN
  have com : ∀ h ∈ Gal L, ρ h * N = N * ρ h := fun h hh => by
    have hh' := conj_mem st hs hh
    have e1 : ρ (s * h * s⁻¹) = X⁻¹ * ρ' (s * h * s⁻¹) * X := by rw [hX _ hh']; group
    have e2 : ρ h = X⁻¹ * ρ' h * X := by rw [hX _ hh]; group
    have m : ∀ {r : Rep p n}, IsRep k r → r (s * h * s⁻¹) * r s = r s * r h := fun {r} hr => by
      rw [← rep_mul hr (le hh') hs, ← rep_mul hr hs (le hh)]; group
    have e3 : ρ h * (ρ s)⁻¹ = (ρ s)⁻¹ * ρ (s * h * s⁻¹) := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← m hρ, mul_inv_cancel_right]
    have e4 := m hρ'
    calc ρ h * N = (ρ h * (ρ s)⁻¹) * (X⁻¹ * ρ' s * X) := by rw [hN]; simp only [mul_assoc]
      _ = (ρ s)⁻¹ * (X⁻¹ * (ρ' (s * h * s⁻¹) * ρ' s * X)) := by rw [e3, e1]; group
      _ = (ρ s)⁻¹ * (X⁻¹ * (ρ' s * ρ' h * X)) := by rw [e4]
      _ = N * ρ h := by rw [hN, e2]; group
  obtain ⟨c, hc⟩ := S (Ql p) (↥(Gal L)) n (mh (rep_res hρ le)) ⟨hn, fun V hV => irr V fun g hg v hv => hV ⟨g, hg⟩ v hv⟩
    N.val fun g => by simp only [repMatrixHom_apply, ← Units.val_mul, com g g.2]
  have c0 : c ≠ 0 := fun h0 => by
    have : N.val = 0 := by rw [hc, h0, zero_smul]
    have h1 := N.inv_mul
    rw [this, Matrix.mul_zero] at h1
    have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  refine ⟨(Units.mk0 c c0)⁻¹, ?_⟩
  have hNc : N = Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0) := by
    ext1; rw [hc]; ext i j; simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal, Matrix.one_apply]
  have e5 : ρ' s = X * ρ s * N * X⁻¹ := by rw [hN]; group
  rw [e5, hNc]
  have := scal_comm (Units.mk0 c c0)⁻¹ (X * ρ s)
  calc Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0)⁻¹ *
        (X * ρ s * Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0) * X⁻¹)
      = (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0)⁻¹ * (X * ρ s)) *
        Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0) * X⁻¹ := by simp only [mul_assoc]
    _ = X * ρ s * (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0)⁻¹ *
        Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 c c0)) * X⁻¹ := by rw [this]; simp only [mul_assoc]
    _ = X * ρ s * X⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]

theorem tw1 (B : BrauerNesbittIrreducible) (S : SchurP) (k : Fld) (ρ ρ' : Rep p n) (hρ : IsRep k ρ) (hρ' : IsRep k ρ') (L : Fld)
    (kL : k ≤ L) (st : Stable (Gal k) L) (irr : Irr L ρ) (e : ∀ g ∈ Gal L, trc ρ g = trc ρ' g) :
    ∃ η : AbsGaloisRat → (Ql p)ˣ, (∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) ∧ (∀ g ∈ Gal L, η g = 1) ∧
      Iso k ρ (twRep η ρ') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 1, fun _ _ _ _ => by simp, fun _ _ => rfl, 1, fun g _ => Units.ext (Subsingleton.elim _ _)⟩
  have le := gal_le kL
  obtain ⟨X, hX⟩ := bn2 B L ρ (rep_res hρ le) ρ' (rep_res hρ' le) irr e
  have ex := fun s (hs : s ∈ Gal k) => ex_c S hρ hρ' st le hn irr X hX hs
  let η : AbsGaloisRat → (Ql p)ˣ := fun s => if hs : s ∈ Gal k then Classical.choose (ex s hs) else 1
  have hη : ∀ s (hs : s ∈ Gal k), Matrix.GeneralLinearGroup.scalar (Fin n) (η s) * ρ' s = X * ρ s * X⁻¹ :=
    fun s hs => by simp only [η, dif_pos hs]; exact Classical.choose_spec (ex s hs)
  have uq : ∀ s (c c' : (Ql p)ˣ), Matrix.GeneralLinearGroup.scalar (Fin n) c * ρ' s =
      Matrix.GeneralLinearGroup.scalar (Fin n) c' * ρ' s → c = c' := fun s c c' h =>
    scal_inj hn (mul_right_cancel h)
  refine ⟨η, fun a ha b hb => ?_, fun g hg => ?_, X, fun g hg => ?_⟩
  · refine uq (a * b) _ _ ?_
    rw [hη _ (mul_mem ha hb), map_mul, rep_mul hρ' ha hb, rep_mul hρ ha hb]
    calc X * (ρ a * ρ b) * X⁻¹ = (X * ρ a * X⁻¹) * (X * ρ b * X⁻¹) := by group
      _ = _ := by
        rw [← hη a ha, ← hη b hb, mul_assoc, ← mul_assoc (ρ' a), ← scal_comm (η b) (ρ' a)]
        simp only [mul_assoc]
  · refine uq g _ _ ?_
    rw [hη g (le hg), hX g hg, map_one, one_mul]
  · exact hη g hg

end DirectSumDecomposition₂
end RegularReciprocity
end
end
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
variable {p n : ℕ} [Fact p.Prime]

def BurnsideSpan : Prop := ∀ (m : ℕ) (A : Type) [Field A] [IsAlgClosed A] (H : Subgroup AbsGaloisRat) (r : AbsGaloisRat → GL (Fin m) A),
  0 < m → (∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b) →
  (∀ V : Submodule A (Fin m → A), (∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  Submodule.span A ((fun g => (r g).val) '' (H : Set AbsGaloisRat)) = ⊤

theorem tw2 (Bu : BurnsideSpan) (k : Fld) (fk : IsFiniteOverRat k) (ρ ρ' : Rep p n) (hρ : IsRep k ρ) (hρ' : IsRep k ρ')
    (a : ℕ) (A : Rep p a) (ha : 0 < a) (hA : IsRep k A) (sA : StrIrr k A)
    (e : ∀ g ∈ Gal k, trc ρ g * trc A g = trc ρ' g * trc A g) :
    ∀ g ∈ Gal k, trc ρ g = trc ρ' g := by
  intro g0 hg0
  by_contra hne
  have cf : ContinuousOn (fun g => trc ρ g - trc ρ' g) (Gal k) :=
    ((continuous_id.matrix_trace).comp_continuousOn hρ.2).sub
      ((continuous_id.matrix_trace).comp_continuousOn hρ'.2)
  have hne' : trc ρ g0 - trc ρ' g0 ≠ 0 := sub_ne_zero.2 hne
  have hN := (cf g0 hg0).preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hne')
  obtain ⟨u, uo, gu, us⟩ := mem_nhdsWithin.1 hN
  have h1 : (fun h => g0 * h) ⁻¹' u ∈ nhds (1 : AbsGaloisRat) :=
    (uo.preimage (continuous_const_mul g0)).mem_nhds (by simpa using gu)
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h1
  set L : Fld := E ⊔ k
  have fL : IsFiniteOverRat L := by have := fE; have := fk; exact IntermediateField.finiteDimensional_sup E k
  have leL : Gal L ≤ Gal k := gal_le le_sup_right
  have leE : ∀ h ∈ Gal L, h ∈ E.fixingSubgroup := fun h hh => gal_le le_sup_left hh
  have z : ∀ h ∈ Gal L, ((A g0).val * (A h).val).trace = 0 := fun h hh => by
    have m1 : g0 * h ∈ Gal k := mul_mem hg0 (leL hh)
    have m2 : trc ρ (g0 * h) - trc ρ' (g0 * h) ≠ 0 := us ⟨hE (leE h hh), m1⟩
    have e1 := e _ m1
    have : trc A (g0 * h) = 0 := by
      rw [← sub_eq_zero, ← sub_mul] at e1
      exact (mul_eq_zero.1 e1).resolve_left m2
    rw [← Units.val_mul, ← rep_mul hA hg0 (leL hh)]
    exact this
  have sp := Bu a (Ql p) (Gal L) A ha (rep_res hA leL).1 (sA L le_sup_right fL)
  let φ : Matrix (Fin a) (Fin a) (Ql p) →ₗ[Ql p] Ql p :=
    { toFun := fun M => ((A g0).val * M).trace
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M => by simp [Matrix.trace_smul] }
  have hle : Submodule.span (Ql p) ((fun g => (A g).val) '' (Gal L : Set AbsGaloisRat)) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨h, hh, rfl⟩; exact z h hh)
  rw [sp] at hle
  have := hle (Submodule.mem_top (x := ((A g0)⁻¹).val))
  rw [LinearMap.mem_ker] at this
  change ((A g0).val * ((A g0)⁻¹).val).trace = 0 at this
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.trace_one, Fintype.card_fin] at this
  exact (Nat.cast_ne_zero.2 ha.ne') this

end DirectSumDecomposition₂
end RegularReciprocity
end
end
section
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
variable {p n : ℕ} [Fact p.Prime]

def IsRelativelySemisimple₂ (k : Fld) (ρ : Rep p n) (Z : Submodule (Ql p) (Fin n → Ql p)) : Prop :=
  ∀ U ≤ Z, Stab k ρ U → ∃ W ≤ Z, Stab k ρ W ∧ U ⊓ W = ⊥ ∧ U ⊔ W = Z

lemma stab_inf {k : Fld} {ρ : Rep p n} {U V : Submodule (Ql p) (Fin n → Ql p)} (hU : Stab k ρ U)
    (hV : Stab k ρ V) : Stab k ρ (U ⊓ V) := fun g hg v hv =>
  Submodule.mem_inf.2 ⟨hU g hg v (Submodule.mem_inf.1 hv).1, hV g hg v (Submodule.mem_inf.1 hv).2⟩

lemma stab_sup {k : Fld} {ρ : Rep p n} {U V : Submodule (Ql p) (Fin n → Ql p)} (hU : Stab k ρ U)
    (hV : Stab k ρ V) : Stab k ρ (U ⊔ V) := fun g hg v hv => by
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (hU g hg u hu) (hV g hg w hw)

lemma isRelativelySemisimple_sup {k : Fld} {ρ : Rep p n} {X Y : Submodule (Ql p) (Fin n → Ql p)} (hX : Stab k ρ X)
    (hY : Stab k ρ Y) (sx : IsRelativelySemisimple₂ k ρ X) (sy : IsRelativelySemisimple₂ k ρ Y) : IsRelativelySemisimple₂ k ρ (X ⊔ Y) := by
  intro U hU sU
  obtain ⟨C, hC, sC, c1, c2⟩ := sx (U ⊓ X) inf_le_right (stab_inf sU hX)
  obtain ⟨D, hD, sD, d1, d2⟩ := sy ((U ⊔ X) ⊓ Y) inf_le_right (stab_inf (stab_sup sU hX) hY)
  refine ⟨C ⊔ D, sup_le (hC.trans le_sup_left) (hD.trans le_sup_right), stab_sup sC sD, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro u hu
    obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.1 hu
    obtain ⟨c, hc, d', hd', rfl⟩ := Submodule.mem_sup.1 hu2
    have m1 : d' ∈ (U ⊔ X) ⊓ Y := by
      refine Submodule.mem_inf.2 ⟨?_, hD hd'⟩
      have : d' = (c + d') - c := by abel
      rw [this]
      exact sub_mem (Submodule.mem_sup_left hu1) (Submodule.mem_sup_right (hC hc))
    have d0 : d' = 0 := by
      have := Submodule.mem_inf.2 ⟨m1, hd'⟩
      rwa [d1, Submodule.mem_bot] at this
    subst d0
    rw [add_zero] at hu1 ⊢
    have := Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hu1, hC hc⟩, hc⟩
    rwa [c1] at this
  · refine le_antisymm (sup_le (hU) (sup_le (hC.trans le_sup_left) (hD.trans le_sup_right))) ?_
    have hX' : X ≤ U ⊔ C := by
      rw [← c2]; exact sup_le_sup_right inf_le_left _
    have hUX : U ⊔ X ≤ U ⊔ C := sup_le le_sup_left hX'
    have hY' : Y ≤ U ⊔ C ⊔ D := by
      rw [← d2]; exact sup_le_sup (inf_le_left.trans hUX) le_rfl
    rw [← sup_assoc]
    exact sup_le (hX'.trans le_sup_left) hY'

section sum
variable {k : Fld} {ρ : Rep p n} {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)}
  (e : (Fin n → Ql p) ≃ₗ[Ql p] ∀ i, Fin (d i) → Ql p)
  (he : ∀ g ∈ Gal k, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i)
include he

omit [Fintype I] in
lemma kJ (j : I) {g : AbsGaloisRat} (hg : g ∈ Gal k) (w : Fin (d j) → Ql p) :
    (ρ g).val *ᵥ e.symm (Pi.single j w) = e.symm (Pi.single j ((σ j g).val *ᵥ w)) := by
  apply e.injective
  funext i
  rw [he g hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype I] in
lemma relSemisimple_summand (j : I) (hs : IsSemisimpleOver k (σ j)) :
    IsRelativelySemisimple₂ k ρ (LinearMap.range (e.symm.toLinearMap ∘ₗ LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) j)) := by
  set J := e.symm.toLinearMap ∘ₗ LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) j with hJ
  have Jw : ∀ w, J w = e.symm (Pi.single j w) := fun w => rfl
  have Ji : Function.Injective J := fun a b h => by
    have := congrArg (fun v => e v j) h
    simpa [Jw] using this
  intro U hU sU
  have sU' : Stab k (σ j) (U.comap J) := fun g hg w hw => by
    rw [Submodule.mem_comap, Jw, ← kJ e he j hg]
    exact sU g hg _ hw
  obtain ⟨W', sW', cW'⟩ := hs _ sU'
  have eU : U = (U.comap J).map J := (Submodule.map_comap_eq_self hU).symm
  refine ⟨W'.map J, LinearMap.map_le_range, fun g hg v hv => ?_, ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hv
    rw [Jw, kJ e he j hg]
    exact ⟨_, sW' g hg w hw, rfl⟩
  · rw [eU, ← Submodule.map_inf J Ji, cW'.inf_eq_bot, Submodule.map_bot]
  · rw [eU, ← Submodule.map_sup, cW'.sup_eq_top, Submodule.map_top]

def SupportedSubmodule (s : Finset I) : Submodule (Ql p) (Fin n → Ql p) where
  carrier := {v | ∀ i ∉ s, e v i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun i _ => by simp
  smul_mem' := fun c v hv i hi => by simp [hv i hi]

omit he [Fintype I] in
lemma Zs_insert (j : I) (s : Finset I) :
    SupportedSubmodule e (insert j s) = LinearMap.range (e.symm.toLinearMap ∘ₗ LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) j) ⊔ SupportedSubmodule e s := by
  refine le_antisymm (fun v hv => ?_) (sup_le ?_ ?_)
  · have : v = e.symm (Pi.single j (e v j)) + (v - e.symm (Pi.single j (e v j))) := by abel
    rw [this]
    refine Submodule.add_mem_sup ⟨e v j, rfl⟩ fun i hi => ?_
    rw [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, hv i (by simp [h, hi]), sub_zero]
  · rintro _ ⟨w, rfl⟩ i hi
    have h : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    show e (e.symm (Pi.single j w)) i = 0
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne h]
  · exact fun v hv i hi => hv i fun h => hi (Finset.mem_insert_of_mem h)

lemma sum_ss' (hss : ∀ i, IsSemisimpleOver k (σ i)) : IsSemisimpleOver k ρ := by
  have st : ∀ s, Stab k ρ (SupportedSubmodule e s) := fun s g hg v hv i hi => by
    show e _ i = 0
    rw [he g hg, hv i hi, Matrix.mulVec_zero]
  have hZ : ∀ s, IsRelativelySemisimple₂ k ρ (SupportedSubmodule e s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hb : SupportedSubmodule e (∅ : Finset I) = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        have : e v = 0 := funext fun i => hv i (Finset.notMem_empty i)
        simpa using this
      rw [hb]
      intro U hU _
      exact ⟨⊥, bot_le, fun g _ v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, Matrix.mulVec_zero],
        inf_bot_eq _, by rw [sup_bot_eq]; exact le_antisymm hU bot_le⟩
    | insert j s _ ih =>
      rw [Zs_insert]
      refine isRelativelySemisimple_sup ?_ (st s) (relSemisimple_summand e he j (hss j)) ih
      rintro g hg _ ⟨w, rfl⟩
      exact ⟨_, (kJ e he j hg w).symm⟩
  have ht : SupportedSubmodule e (Finset.univ : Finset I) = ⊤ := eq_top_iff.2 fun v _ i hi => absurd (Finset.mem_univ i) hi
  intro V hV
  obtain ⟨W, -, sW, h1, h2⟩ := hZ Finset.univ V (ht ▸ le_top) hV
  exact ⟨W, sW, disjoint_iff.2 h1, codisjoint_iff.2 (h2.trans ht)⟩
end sum

end DirectSumDecomposition₂
end RegularReciprocity
end
end
