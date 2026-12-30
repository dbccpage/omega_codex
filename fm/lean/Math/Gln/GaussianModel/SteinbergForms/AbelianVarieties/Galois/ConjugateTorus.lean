import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.ConjugateTheta

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable [Λ.IsLattice ℚ] {B : Torus W ι} {Λ' : Submodule ℤ W} [Λ'.IsLattice ℚ] {K : Matrix ι ι ℂ}

theorem finite_torsion (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] {k : ℕ} (p : 0 < k) : {a : V ⧸ Λ | k • a = 0}.Finite := by
  obtain ⟨L, _, l⟩ := exists_lattice_smul Λ (q := k) (by positivity)
  have e (a) : k • Λ.mkQ a = 0 ↔ a ∈ L := by rw [← map_nsmul, l, Nat.cast_smul_eq_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have : Finite (L.map Λ.mkQ) := finite_of_fg_torsion _ fun ⟨_, a, m, h⟩ =>
    ⟨⟨k, mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, Subtype.ext (by simpa [← h] using (e a).2 m)⟩
  exact (Set.toFinite (L.map Λ.mkQ : Set (V ⧸ Λ))).subset (Λ.mkQ_surjective.forall.2 fun a h => ⟨a, (e a).1 h, rfl⟩)

theorem surjective_of_injective (A : Torus V ι) (B : Torus W ι) {ρ : V ⧸ Λ →+ W ⧸ Λ'} (i : Function.Injective ρ) : Function.Surjective ρ := by
  obtain ⟨n, b, e, -⟩ := A.exists_basis Λ
  obtain ⟨m, c, f, -⟩ := B.exists_basis Λ'
  let j := (B.realBasis c).indexEquiv (A.realBasis b)
  let u := Submodule.Quotient.equiv Λ' Λ ((c.equiv b j).restrictScalars ℤ) <| by
    rw [e, f, Submodule.map_span, ← Set.range_comp, ← j.surjective.range_comp b]; congr 2; ext1; simp
  intro y
  obtain ⟨a, rfl⟩ := Λ'.mkQ_surjective y
  obtain ⟨k, p, l⟩ := exists_nsmul_mem Λ' a
  obtain ⟨x, -, e⟩ := (((finite_torsion Λ' p).injOn_iff_bijOn_of_mapsTo (f := ρ ∘ u) fun x (h : _ = _) => by simpa using congr(ρ (u $h))).1
    (i.comp u.injective).injOn).surjOn (show k • Λ'.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).2 l)
  exact ⟨_, e⟩

variable [A.HasCM]

variable (σ A Λ B Λ') in
def Twin : Prop := B.lattice Λ' = periodLattice σ A Λ

variable (σ A Λ) in
theorem exists_twin : ∃ B : Torus V ι, Twin σ A Λ B Λ := by
  obtain ⟨n, b, e, -⟩ := A.exists_basis Λ
  let c := (finBasisOfFinrankEq ℤ _ ((ZLattice.rank ℝ (periodLattice σ A Λ)).trans ((finrank_eq_card_basis (A.realBasis b)).trans (Fintype.card_fin n)))).ofZLatticeBasis ℝ
  refine ⟨⟨b.constr ℚ c, A.finite, A.finrank_eq, top_unique (c.span_eq ▸ Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨b i, b.constr_basis ..⟩))⟩,
    (congrArg _ e).trans (Eq.trans ?_ (show .span ℤ (Set.range c) = _ from Basis.ofZLatticeBasis_span ..))⟩
  rw [lattice, Submodule.map_span, ← Set.range_comp]; congr 2; ext1; exact b.constr_basis ℚ ..

theorem twin_of_image (a : A.Ample Λ H) (b : B.Ample Λ' K) (e : twist (ι := ι) σ '' A.theta Λ H = B.theta Λ' K) : Twin σ A Λ B Λ' := Submodule.ext fun z => by
  rw [periodLattice_iff a]
  refine ⟨?_, fun h => b.mem_lattice ?_⟩
  · rintro ⟨y, l, rfl⟩ f m g n x
    rw [← congrFun ((e.le ⟨f, m, rfl⟩).2 y l) x, ← congrFun ((e.le ⟨g, n, rfl⟩).2 y l) x]; simp; ring
  · simpa only [← SetLike.mem_coe (p := B.theta Λ' K), ← e, Set.forall_mem_image] using! h

namespace Twin
variable (t : Twin σ A Λ B Λ')
include t

theorem mem_iff {b} : b ∈ Λ' ↔ (0, B.emb b) ∈ periods σ A Λ := by rw [← B.emb_mem_lattice, t]; rfl

theorem exists_level (L : Submodule ℤ V) [L.IsLattice ℚ] : ∃ L' : Submodule ℤ W, L'.IsLattice ℚ ∧ Twin σ A L B L' := by
  obtain ⟨k, p, l⟩ := exists_nsmul_le Λ L
  have e : Twin σ A L B ((periodLattice σ A L).comap (B.emb.restrictScalars ℤ)) := Submodule.map_comap_eq_self fun z m => by
    obtain ⟨b, -, e : B.emb b = k • z⟩ := t.ge (mem_periodLattice.2 (smul_zero (A := V) k ▸ periods_nsmul l m))
    exact ⟨(k : ℚ)⁻¹ • b, by rw [LinearMap.restrictScalars_apply, map_smul, e, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]⟩
  obtain ⟨k, p, l⟩ := exists_nsmul_le L Λ
  refine ⟨_, isLattice_of_nsmul _ (Submodule.fg_of_fg_map_injective (B.emb.restrictScalars ℤ) B.emb_injective ?_) fun b => ?_, e⟩
  · rw [← lattice, e]; exact Module.Finite.iff_fg.1 inferInstance
  · obtain ⟨j, q, m⟩ := exists_nsmul_mem Λ' b
    exact ⟨k * j, by positivity, mem_periodLattice.2 (by simpa [mul_assoc] using periods_nsmul l (t.mem_iff.1 m))⟩

theorem twist_mem (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) : twist σ f ∈ B.theta Λ' (cls σ A H) :=
  ⟨(conj_theta σ a m).right, fun _ n => shift_twist a m (t.mem_iff.1 n)⟩

theorem cls_eq (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (n : f ≠ 0) (k : twist σ f ∈ B.theta Λ' K) : cls σ A H = K :=
  Galois.cls_eq a m ((conj_theta σ a m).ne_zero n) (conj_theta σ a m) (t ▸ Set.forall_mem_image.2 k.2)

theorem ample (a : A.Ample Λ H) : B.Ample Λ' (cls σ A H) := by
  have p := (cls_spec σ a).1
  obtain ⟨P, l⟩ := exists_principal (a.1.smul (by positivity)) (a.2.div (k := 24) (d := 1) (by decide))
  have h (H : Matrix ι ι ℂ) : (2 * 12) • ((24 : ℕ) : ℝ)⁻¹ • H = H := by module
  have c := conj_principal σ P
  have q := p.1.smul (.all ((24 : ℕ) : ℝ)⁻¹)
  have k (x) (m : x ∈ Λ') := principal_sign (σ := σ) (z := B.emb x) (c := 1) P (k := 2 * 12) (by decide) q <| by
    rw [h, one_smul, ← (c.pow _).eq]
    exact shift_twist a ⟨c.left.pow _, fun x m => by simpa only [h] using principal_pow P (l m) 12⟩ (t.mem_iff.1 m)
  refine ⟨p, fun x m y n => ?_⟩
  obtain ⟨⟨r, -, u⟩, s, -, v⟩ := And.intro (k x m) (k y n)
  have e := shift_comm q (B.emb y) (B.emb x) (twist σ P.θ)
  conv_lhs at e => rw [u, map_smul, v, smul_comm, ← u, ← map_smul, ← v]
  obtain ⟨j, e⟩ := cis_two_mul_eq_one_iff.1 (smul_left_injective ℂ (by simpa using c.ne_zero P.ne_zero) (e.symm.trans (one_smul ..).symm))
  exact ⟨j, by rw [← e, ← form, real_form]; simp⟩

theorem exists_addr : ∃ ρ : (V ⧸ Λ) ≃+ W ⧸ Λ', ∀ a b, ρ (Λ.mkQ a) = Λ'.mkQ b ↔ (a, -B.emb b) ∈ periods σ A Λ := by
  have k (a) : ∃ b, (a, -B.emb b) ∈ periods σ A Λ := by
    obtain ⟨z, p⟩ := exists_period (A := A) (Λ := Λ) σ a
    obtain ⟨k, q, m⟩ := exists_nsmul_mem Λ a
    obtain ⟨b, -, e : B.emb b = k • z⟩ := t.ge (mem_periodLattice (z := k • z).2 (by simpa using sub_mem (periods_zero.2 m) (nsmul_mem p k)))
    exact ⟨(k : ℚ)⁻¹ • b, by rwa [map_smul, e, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]⟩
  choose u p using k
  have k (a b) : Λ'.mkQ (u a) = Λ'.mkQ b ↔ (a, -B.emb b) ∈ periods σ A Λ := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, t.mem_iff, ← add_mem_cancel_left (p a)]; simp [sub_eq_add_neg]
  let r := (AddMonoidHom.mk' (fun a => Λ'.mkQ (u a)) fun a b => (k _ (u a + u b)).2 (by simpa [add_comm] using add_mem (p a) (p b))).toIntLinearMap
  have e : r.ker = Λ := Submodule.ext fun a => (k a 0).trans (by simp [periods_zero])
  have i := LinearMap.ker_eq_bot.1 (Λ.ker_liftQ_eq_bot r e.ge e.le)
  exact ⟨.ofBijective (Λ.liftQ r e.ge).toAddMonoidHom ⟨i, surjective_of_injective A B i⟩, k⟩

theorem image (a : A.Ample Λ H) : twist (ι := ι) σ '' A.theta Λ H = B.theta Λ' (cls σ A H) := by
  let S : Submodule ℂ ((ι → ℂ) → ℂ) :=
    { carrier := twist σ '' A.theta Λ H
      zero_mem' := ⟨0, zero_mem _, Conj.zero.eq⟩
      add_mem' := fun ⟨f, m, u⟩ ⟨g, n, v⟩ => ⟨f + g, add_mem m n, u ▸ v ▸ ((conj_theta σ a m).add (conj_theta σ a n)).eq⟩
      smul_mem' := fun c _ ⟨f, m, u⟩ => ⟨σ.symm c • f, Submodule.smul_mem _ _ m, by simp [((conj_theta σ a m).smul _).eq, u]⟩ }
  have l : S ≤ B.theta Λ' (cls σ A H) := Set.forall_mem_image.2 fun _ => t.twist_mem a
  have b := t.ample a
  obtain ⟨f, m, n⟩ := exists_ne_zero a
  refine Set.Subset.antisymm l (theta_irreducible b.1 (b.2.of_dvd (one_dvd _)) l (S.ne_bot_iff.2 ⟨_, ⟨f, m, rfl⟩, (conj_theta σ a m).ne_zero n⟩) ?_)
  rintro y i _ ⟨f, m, rfl⟩
  obtain ⟨ρ, r⟩ := t.exists_addr
  obtain ⟨x, e⟩ := (ρ.surjective.comp Λ.mkQ_surjective) (Λ'.mkQ y)
  obtain ⟨c, e⟩ := exists_const a ((r x y).1 e)
  obtain ⟨L, l, _, k⟩ := Galois.exists_level a.rational Λ x
  obtain ⟨g, k, e⟩ : ∃ g ∈ A.theta L H, twist σ g = shift (cls σ A H) (B.emb y) (twist σ f) :=
    ⟨σ.symm c • _, Submodule.smul_mem _ _ (k f m), by rw [((conj_ev a m x).smul _).eq, e f m]; simp [ev]⟩
  refine ⟨g, ⟨k.1, fun x n => ?_⟩, e⟩
  obtain ⟨z, p⟩ := exists_period (A := A) (Λ := L) σ x
  obtain ⟨c, u⟩ := exists_const (a.mono l) p
  obtain rfl := const_eq_one (a.mono l) (fun w m => a.even x n w (l m)) fun f m e => (u f m).trans (by rw [e])
  obtain ⟨w, s, rfl⟩ := t.ge (mem_periodLattice (z := z).2 (by simpa using sub_mem (periods_zero.2 n) (periods_mono l p)))
  exact ((conj_ev (a.mono l) k x).inj (conj_theta σ (a.mono l) k)).1 (((u g k).trans (one_smul ..)).symm.trans (e ▸ (shift_mem_theta b.1.1 (t.twist_mem a m) i).2 w s))

theorem mem_range {V₂ W₂ : Type} [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup W₂] [Module ℚ W₂] {A₂ : Torus V₂ κ} [A₂.HasCM] {B₂ : Torus W₂ κ}
    {L : Submodule ℤ V₂} [L.IsLattice ℚ] {L'} (s : Twin σ A₂ L B₂ L') {M : Matrix κ ι ℂ} (h : ∀ a, M *ᵥ A.emb a ∈ A₂.emb.range) (b) :
    M.map σ *ᵥ B.emb b ∈ B₂.emb.range := by
  obtain ⟨u, e⟩ := exists_map h
  have := isLattice_inf_comap Λ L u
  obtain ⟨N, _, t⟩ := t.exists_level (Λ ⊓ L.comap (u.restrictScalars ℤ))
  obtain ⟨k, p, m⟩ := exists_nsmul_mem N b
  have q := periods_map (L := L) e (by exact fun _ m => m.2) (t.mem_iff.1 m)
  rw [map_zero, ← mem_periodLattice, ← s, ← Nat.cast_smul_eq_nsmul ℚ, map_smul, mulVec_smul] at q
  exact (Submodule.smul_mem_iff _ (s := (k : ℚ)) (by positivity)).1 (q.imp fun _ => And.right)

theorem hasComplexMultiplication : B.HasCM where
  exists_end := by
    classical
    obtain ⟨χ, m, i⟩ := exists_cm A
    obtain ⟨u, e⟩ := exists_map (t.mem_range t m)
    exact ⟨u, _, by simp [e, mulVec_diagonal], injective_conj σ m i⟩
  exists_class := by
    obtain ⟨H, d, p, r⟩ := HasCM.exists_class (A := A)
    obtain ⟨L, -, _, a⟩ := r.exists_lattice p Λ
    obtain ⟨L', _, t⟩ := t.exists_level L
    exact ⟨_, (cls_spec σ a).2.1 d, (t.ample a).1, (t.ample a).rational⟩

theorem symm : Twin σ.symm B Λ' A Λ := by
  have := t.hasComplexMultiplication
  obtain ⟨H, a⟩ := A.exists_ample Λ
  refine twin_of_image (t.ample a) a ?_
  rw [← t.image a]; exact Set.LeftInvOn.image_image fun f m => (conj_theta σ a m).symm.eq

theorem cls_cls (a : A.Ample Λ H) : cls σ.symm B (cls σ A H) = H :=
  have := t.hasComplexMultiplication
  let ⟨_, m, n⟩ := exists_ne_zero a
  t.symm.cls_eq (t.ample a) (t.twist_mem a m) ((conj_theta σ a m).ne_zero n) ((conj_theta σ a m).symm.eq.symm ▸ m)

theorem exists_equiv : ∃ T : Matrix ι ι ℂ ≃ₗ[ℝ] Matrix ι ι ℂ, ∀ H, A.Ample Λ H → T H = cls σ A H := by
  have := t.hasComplexMultiplication
  obtain ⟨T, u⟩ := exists_linear (A := A) (Λ := Λ) (cls σ A) fun _ _ => cls_add
  obtain ⟨S, v⟩ := exists_linear (A := B) (Λ := Λ') (cls σ.symm B) fun _ _ => cls_add
  have i : Set.LeftInvOn S T (Submodule.span ℝ {H | A.Ample Λ H}) :=
    LinearMap.eqOn_span' (f := S ∘ₗ T) (g := .id) fun H a => by simp [u H a, v _ (t.ample a), t.cls_cls a]
  obtain ⟨E, e⟩ := Submodule.exists_linearEquiv_restrict_eq (.ofInjective (T.domRestrict _) i.injOn.injective)
  exact ⟨E, fun H a => (e ⟨H, Submodule.subset_span a⟩).symm.trans (u H a)⟩

end Twin
end Galois
end SteinbergForms.Abelian
