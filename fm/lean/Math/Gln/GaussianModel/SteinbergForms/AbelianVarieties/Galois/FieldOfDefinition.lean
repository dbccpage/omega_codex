import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Conjugate
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.JetField
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Place

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module Filter
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable [Λ.IsLattice ℚ] [A.Algebraic]

theorem eventually_twist (a : A.Ample Λ H) : ∃ s : Finset ((ι → ℂ) → ℂ), .span ℂ s = A.theta Λ H ∧ ∀ b, ∀ᶠ K : Finset Qbar in atTop,
    ∀ f ∈ s, ∀ σ τ : ℂ ≃+* ℂ, (∀ x ∈ K, σ (toC x) = τ (toC x)) → twist σ (shift H (A.emb b) f) = twist τ (shift H (A.emb b) f) := by
  have e := (Algebraic.span_jet Λ a).antisymm (Submodule.span_le.2 fun _ => And.left)
  obtain ⟨s, l, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (e ▸ fg_theta a)
  refine ⟨s, (e.trans h).symm, fun b => (eventually_all_finset s).2 fun f m => ?_⟩
  obtain ⟨m, F, j⟩ := l m
  obtain ⟨K, h⟩ := overNumberField a ((j.hasJet m.1).mem m) b
  filter_upwards [eventually_ge_atTop K] with L l σ τ e
  ext z; simp only [twist, (j.hasJet m.1 b).taylor_eq]; congr! 3 with d
  exact RingHom.eqOn_field_closure (f := σ.toRingHom.comp toC) (g := τ.toRingHom.comp toC) (fun x m => e x (l m)) (h d)

theorem conj_refl (d : Differentiable ℂ f) : Conj (.refl ℂ) f f := ⟨_, hasTaylor_taylor d, hasTaylor_taylor d⟩

variable (A Λ)

theorem eventually_twin : ∀ᶠ K : Finset Qbar in atTop, ∀ σ τ : ℂ ≃+* ℂ, (∀ x ∈ K, σ (toC x) = τ (toC x)) →
    ∀ B, Twin τ A Λ B Λ → Twin σ A Λ B Λ ∧ ∀ H, A.Ample Λ H → cls τ A H = cls σ A H := by
  have k {H} (a : A.Ample Λ H) : ∀ᶠ K : Finset Qbar in atTop, ∀ σ τ : ℂ ≃+* ℂ, (∀ x ∈ K, σ (toC x) = τ (toC x)) →
      twist (ι := ι) σ '' A.theta Λ H ⊆ twist τ '' A.theta Λ H := by
    obtain ⟨s, e, h⟩ := eventually_twist a
    filter_upwards [h 0] with K h σ τ k
    rintro _ ⟨f, m, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_finset'.1 (e.ge m)
    have l (f : s) := e.le (Submodule.subset_span f.2)
    refine ⟨∑ f : s, τ.symm (σ (c f)) • f.1, Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (l f), ?_⟩
    simp only [(Conj.sum _ fun f => (conj_theta _ a (l f)).smul _).eq, τ.apply_symm_apply]
    congr! 2 with f; simpa using (h f f.2 σ τ k).symm
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨s, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) {H | A.Ample Λ H}).1 (IsNoetherian.noetherian _)
  filter_upwards [k a, (eventually_all_finset s).2 fun H m => k (l m)] with K u v σ τ h B t
  have w := twin_of_image a (t.ample a) (((u σ τ h).antisymm (u τ σ fun x m => (h x m).symm)).trans (t.image a))
  obtain ⟨⟨T, x⟩, S, y⟩ := And.intro t.exists_equiv w.exists_equiv
  refine ⟨w, fun H a => x H a ▸ y H a ▸ LinearMap.eqOn_span (f := T.toLinearMap) (g := S.toLinearMap) (fun H m => ?_) (e.le (Submodule.subset_span a))⟩
  obtain ⟨f, k, n⟩ := exists_ne_zero (l m)
  exact (x H (l m)).trans ((y H (l m)).trans (w.cls_eq (l m) k n ((t.image (l m)).le (v H m σ τ h ⟨f, k, rfl⟩)))).symm

theorem eventually_self : ∀ᶠ K : Finset Qbar in atTop, ∀ σ : Qbar →+* Qbar, (∀ x ∈ K, σ x = x) → ∃ c : A.Conjugate Λ σ A Λ, c.cls = .id := by
  filter_upwards [eventually_twin A Λ] with K h σ k
  obtain ⟨H, a⟩ := A.exists_ample Λ
  have r := twin_of_image (σ := .refl ℂ) a a (Set.EqOn.image_eq_self fun f m => (conj_refl m.1).eq)
  obtain ⟨τ, e⟩ := exists_extension σ
  obtain ⟨t, c⟩ := h τ _ (fun x m => by rw [e, k x m]; rfl) A r
  exact t.exists_conjugate e Function.bijective_id fun H a =>
    let ⟨f, m, n⟩ := exists_ne_zero a; (r.cls_eq a m n (by rwa [(conj_refl m.1).eq])).symm.trans (c H a)

theorem eventually_fixed (x : V ⧸ Λ) : ∀ᶠ K : Finset Qbar in atTop, ∀ σ : Qbar →+* Qbar, (∀ x ∈ K, σ x = x) → ∀ c : A.Conjugate Λ σ A Λ, c.addr x = x := by
  obtain ⟨b, rfl⟩ := Λ.mkQ_surjective x
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨s, l, h⟩ := eventually_twist a
  filter_upwards [h 0, h b] with K u v σ k c
  obtain ⟨τ, e⟩ := exists_extension σ
  have k (x) (m : x ∈ K) : τ (toC x) = RingEquiv.refl ℂ (toC x) := by rw [e, k x m]; rfl
  refine (c.rel_iff e b b).2 ?_
  simpa using (same_iff (σ := τ) (P := (b, 0)) (Q := (0, A.emb b)) a).1 <| same_of_span a l (weight H (A.emb b)) fun f m => by
    have d := (l.le (Submodule.subset_span m)).1
    simp only [ev, u f m _ _ k, v f m _ _ k, (conj_refl (differentiable_shift d _)).eq, shift_apply_zero a.1.1]; simp [mul_comm]

theorem eventually_comm : ∀ᶠ K : Finset Qbar in atTop, ∀ σ τ : Qbar →+* Qbar, (∀ x ∈ K, σ x = x) → (∀ x ∈ K, τ x = x) →
    ∀ (c : A.Conjugate Λ σ A Λ) (d : A.Conjugate Λ τ A Λ) a, c.addr (d.addr a) = d.addr (c.addr a) := by
  classical
  obtain ⟨χ, m, i⟩ := exists_cm A
  obtain ⟨w, -, g⟩ := exists_generator m i
  choose q v using fun i => mem_range_of_countable (z := χ i) (Set.countable_range (Sum.elim χ (star χ))) fun τ _ => by simpa [exists_or, eq_comm] using exists_eigen τ m i
  choose D n e using fun a => (g _).1 ⟨a, rfl⟩
  choose u h using fun a => exists_map (P := diagonal (D a)) ((Algebra.adjoin_singleton_le (S := (ends A).comap (diagonalAlgHom ℚ)) m) (n a))
  have h' (a b) : A.emb (u a b) = D a * D b * A.emb w := by rw [h, mul_assoc, e]; exact funext (mulVec_diagonal _ _)
  have comm (a b) : u a b = u b a := A.emb_injective (by rw [h', h', mul_comm (D a)])
  have left (a b c) : u a (u b c) = u b (u a c) := A.emb_injective (by simp [h, mul_comm])
  have one (a) : u a w = a := A.emb_injective (by rw [h', mul_assoc, e, e])
  have stable (L : Submodule ℤ V) [L.IsLattice ℚ] : ∃ N : Submodule ℤ V, N.IsLattice ℚ ∧ N ≤ L ∧ ∀ a ∈ L, ∀ b ∈ N, u a b ∈ Λ := by
    have := A.finite
    suffices ∀ S : Submodule ℤ V, S.FG → ∃ N : Submodule ℤ V, N.IsLattice ℚ ∧ N ≤ L ∧ ∀ a ∈ S, ∀ b ∈ N, u a b ∈ Λ from this L Submodule.IsLattice.fg
    refine Submodule.fg_induction (fun a => ⟨_, isLattice_inf_comap L Λ (u a), inf_le_left, fun x m b n => ?_⟩)
      fun S T _ _ ⟨N, _, l, s⟩ ⟨N', _, _, t⟩ => ⟨N ⊓ N', inferInstance, inf_le_left.trans l, fun x m b n => ?_⟩
    · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 m; rw [comm, map_zsmul, comm]; exact Λ.smul_mem k n.2
    · obtain ⟨x, p, y, q, rfl⟩ := Submodule.mem_sup.1 m; rw [comm, map_add, comm, comm b]; exact add_mem (s x p b n.1) (t y q b n.2)
  filter_upwards [eventually_ge_atTop (Finset.univ.image q)] with K l σ τ s t c d x
  have key {σ : Qbar →+* Qbar} (s : ∀ x ∈ K, σ x = x) (c : A.Conjugate Λ σ A Λ) :
      ∃ (S : Submodule ℤ V) (_ : S.IsLattice ℚ), ∀ (N : Submodule ℤ V) [N.IsLattice ℚ], ∃ b ∈ S, ∀ a ∈ N, c.Rel a (u a b) := by
    have := A.finite
    obtain ⟨τ, e⟩ := exists_extension σ
    have := isLattice_insert Λ w
    obtain ⟨S, f, _, -⟩ := c.exists_level (Λ ⊔ .span ℤ {w})
    refine ⟨S, ‹_›, fun N _ => ?_⟩
    obtain ⟨R, _, -, r⟩ := stable N
    obtain ⟨R', d, _, -⟩ := c.exists_level (R ⊓ Λ)
    obtain ⟨b, p⟩ := R'.mkQ_surjective (d.addr (Submodule.mkQ _ w))
    refine ⟨b, ?_, fun a m => (c.rel_iff e ..).2 ?_⟩
    · have := (d.compat f (inf_le_right.trans le_sup_left)).2.1 w b p.symm
      rwa [Conjugate.Rel, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)), map_zero, eq_comm,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    have k : (τ.toRingHom.toRatAlgHom.compLeft ι) (D a) = D a := (Algebra.adjoin_singleton_le (S := AlgHom.equalizer _ (.id ℚ _))
      (funext fun i => show τ (χ i) = χ i by rw [← v, e, s _ (l (by simp))])) (n a)
    have := periods_map (L := Λ) (h a) (by exact fun x n => r a m x n.1) ((d.rel_iff e w b).1 p.symm)
    rwa [one, show (diagonal (D a)).map τ = diagonal (D a) from (diagonal_map (map_zero τ)).trans (congrArg _ k), mulVec_neg, ← h] at this
  obtain ⟨a, rfl⟩ := Λ.mkQ_surjective x
  obtain ⟨⟨S, _, p⟩, T, _, q⟩ := And.intro (key s c) (key t d)
  have := isLattice_insert Λ a
  have := Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ (M := Λ ⊔ .span ℤ {a}) le_sup_left
    ((Submodule.IsLattice.fg (M := Λ ⊔ .span ℤ {a})).sup ((Submodule.IsLattice.fg (M := S ⊔ T)).map ((u a).restrictScalars ℤ)))
  obtain ⟨⟨b, m, p⟩, b', n, q⟩ := And.intro (@p _ this) (@q _ this)
  have k {N : Submodule ℤ V} : a ∈ Λ ⊔ .span ℤ {a} ⊔ N := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
  rw [p a k, q a k, p (u a b') (Submodule.mem_sup_right ⟨_, Submodule.mem_sup_right n, rfl⟩), q (u a b) (Submodule.mem_sup_right ⟨_, Submodule.mem_sup_left m, rfl⟩),
    comm _ b, comm (u a b), left, left b', comm b]

end Galois

namespace Torus
open Galois

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]

theorem exists_conjugate_self (A : Torus V ι) [A.Algebraic] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] :
    ∃ K : Finset Qbar, ∀ σ : Qbar →+* Qbar, (∀ x ∈ K, σ x = x) → ∃ c : A.Conjugate Λ σ A Λ, ∀ H, A.Rational H → c.cls H = H :=
  (eventually_self A Λ).exists.imp fun _ h σ k => (h σ k).imp fun _ e H _ => LinearMap.congr_fun e H

theorem exists_finite_conjugates (A : Torus V ι) [A.Algebraic] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] :
    ∃ s : Finset (Torus V ι × Submodule ℤ V × (Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)), (∀ x ∈ s, x.1.Algebraic ∧ x.2.1.IsLattice ℚ) ∧
      ∀ σ, ∃ x ∈ s, ∃ c : A.Conjugate Λ σ x.1 x.2.1, c.cls = x.2.2 := by
  classical
  obtain ⟨K, h⟩ := (eventually_twin A Λ).exists
  obtain ⟨N, l, n⟩ := QPlace.exists_normal K
  let r (σ : Qbar →+* Qbar) (x : K) : N := ⟨σ x, n σ x (l x.2)⟩
  choose τ e using exists_extension
  choose B t using fun σ => exists_twin (τ σ) A Λ
  choose T c using fun σ => (t σ).exists_equiv
  refine ⟨Finset.univ.image fun x => (B (r.invFun x), Λ, T (r.invFun x)), Finset.forall_mem_image.2 fun x _ => ⟨(t _).algebraic (e _), ‹_›⟩,
    fun σ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (r σ)), ?_⟩⟩
  obtain ⟨u, v⟩ := h (τ σ) _ (fun x m => by rw [e, e]; exact congr(toC ($(Function.invFun_eq (f := r) ⟨σ, rfl⟩) ⟨x, m⟩).1).symm) _ (t (r.invFun (r σ)))
  exact u.exists_conjugate (e σ) (T _).bijective fun H a => (c _ H a).trans (v H a)

theorem exists_addr_comm (A : Torus V ι) [A.Algebraic] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] :
    ∃ K : Finset Qbar, ∀ σ τ : Qbar →+* Qbar, (∀ x ∈ K, σ x = x) → (∀ x ∈ K, τ x = x) →
      ∀ (c : A.Conjugate Λ σ A Λ) (d : A.Conjugate Λ τ A Λ) a, c.addr (d.addr a) = d.addr (c.addr a) := (eventually_comm A Λ).exists

end Torus
end SteinbergForms.Abelian
