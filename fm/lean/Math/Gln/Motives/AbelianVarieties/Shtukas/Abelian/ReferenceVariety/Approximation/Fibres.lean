import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Fibres
open Filter MvPolynomial Finset

variable {m e : ℕ} {I : Ideal (MvPolynomial (Fin m) ℚ)} {h : Fin e → MvPolynomial (Fin m) ℚ}

theorem map_aeval_rat {K L σ : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L] (j : K →+* L) (x : σ → K)
    (f : MvPolynomial σ ℚ) : aeval (j ∘ x) f = j (aeval x f) := (comp_aeval_apply x j.toRatAlgHom f).symm

theorem through_map {K L : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L] (j : K →+* L) (M x) :
    through h (j ∘ M) (j ∘ x) = j ∘ through h M x := by
  ext (i | i) <;> simp [through, map_aeval_rat, -map_aeval]

variable (I h) in
abbrev Over (t : Par e m → ℤ) (x : Fin m → Qbar) : Prop := Fibre I h (fun i => (t i : Qbar)) x

variable {t : Par e m → ℤ} {x y : Fin m → Qbar}

theorem over_gal (H : Over I h t x) (σ : GalQ) : Over I h t (σ ∘ x) := by
  let j : Qbar →+* Qbar := σ
  refine ⟨fun f m => (map_aeval_rat j x f).trans (by rw [H.1 f m, map_zero]), ?_⟩
  simpa [Function.comp_def, j] using (through_map j _ _).trans (congrArg (j ∘ ·) H.2)

theorem index_le (H : Integral I h) : ∃ C : ℕ, ∀ t x, Over I h t x → (MulAction.stabilizer GalQ x).index ≤ C := by
  classical
  choose P monic root using H
  refine ⟨∏ k, (P k).natDegree, fun t x o => ?_⟩
  let s := Fintype.piFinset fun k => ((P k).map (aeval fun i => (t i : Qbar)).toRingHom).roots.toFinset
  rw [MulAction.index_stabilizer]
  refine (Set.ncard_le_ncard (t := s) ?_).trans ?_
  · rintro _ ⟨σ, rfl⟩
    refine Fintype.mem_piFinset.2 fun k => ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((monic k).map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
    exact root k _ _ _ (over_gal o σ)
  · rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    gcongr with k
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)

theorem transitive_of {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [Algebra Qbar A] (hil : Hilbert) (ξ : Fin m → A)
    (on : IsCommonZero I ξ) (hom : ∀ y, IsCommonZero I y → ∃ φ : A →ₐ[Qbar] Qbar, ∀ k, φ (ξ k) = y k) (H : Integral I h) {N : Subgroup GalQ}
    (o : IsOpen (N : Set GalQ)) : ∀ᶠ t in classes _, ∀ x y, Over I h t x → Over I h t y → ∃ τ ∈ N, τ ∘ x = y := by
  let g : Fin m → MvPolynomial (Fin e × Fin m) A := C ∘ ξ
  replace on : IsCommonZero I g := fun f z => by rw [map_aeval_rat, on f z, map_zero]
  replace hom {t x} (o : Over I h t x) : ∃ φ : MvPolynomial (Fin e × Fin m) A →ₐ[Qbar] Qbar,
      (∀ i, φ (through h X g i) = t i) ∧ φ ∘ g = x := by
    obtain ⟨χ, hχ⟩ := hom x o.1
    obtain ⟨φ, a, b⟩ : ∃ φ : MvPolynomial (Fin e × Fin m) A →ₐ[Qbar] Qbar, φ ∘ X = (fun i => (t i : Qbar)) ∘ .inr ∧ φ ∘ g = x :=
      ⟨aevalTower χ _, _root_.funext fun i => aevalTower_X .., _root_.funext fun k => (aevalTower_C ..).trans (hχ k)⟩
    have c : through h (φ ∘ X) (φ ∘ g) = φ ∘ through h X g := through_map φ.toRingHom X g
    rw [a, b, o.2] at c
    exact ⟨φ, fun i => (congrFun c i).symm, b⟩
  refine (hil _ _ _ (through h X g) g (fun k => ?_) N o).mono fun t k x y a b => ?_
  · obtain ⟨P, monic, root⟩ := H k
    refine ⟨P.map (MvPolynomial.map (algebraMap ℚ Qbar)), monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← root _ (through h X g) g ⟨on, rfl⟩]
    exact congrArg (P.eval₂ · _) (ringHom_ext' (Subsingleton.elim _ _) fun k => by simp)
  · obtain ⟨φ, a', rfl⟩ := hom a
    obtain ⟨ψ, b', rfl⟩ := hom b
    obtain ⟨τ, n, c⟩ := k φ ψ a' b'
    exact ⟨τ, n, _root_.funext c⟩

theorem transitive (hil : Hilbert) (prime : (I.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime) (H : Integral I h)
    {N : Subgroup GalQ} (o : IsOpen (N : Set GalQ)) : ∀ᶠ t in classes _, ∀ x y, Over I h t x → Over I h t y → ∃ τ ∈ N, τ ∘ x = y := by
  let J := I.map (MvPolynomial.map (algebraMap ℚ Qbar))
  refine transitive_of hil (Ideal.Quotient.mkₐ Qbar J ∘ X) (fun f z => ?_) (fun y o => ?_) H o
  · rw [← aeval_map_algebraMap Qbar, ← aeval_unique]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ z)
  · have : J ≤ RingHom.ker (aeval y) := Ideal.map_le_iff_le_comap.2 fun f z => (aeval_map_algebraMap _ _ _).trans (o f z)
    exact ⟨Ideal.Quotient.liftₐ J (aeval y) this, aeval_X y⟩

variable {v : AlgebraicPrime} {D : Finset (MvPolynomial (Par e m) ℤ)}

theorem near_modEq {σ : Type} (p : v.p.Prime) {a b : σ → ℤ} (H : ∀ i, b i ≡ a i [ZMOD v.p]) :
    Near v.abs (fun i => (a i : Qbar)) fun i => b i := fun i =>
  ⟨AlgebraicPrime.abs_intCast_le p _, by simpa using (AlgebraicPrime.abs_intCast_lt_iff p _).2 (H i).dvd⟩

theorem near_frob {σ : GalQ} (f : v.IsFrob σ) {n : Fin m → ℤ} (H : Near v.abs x fun k => n k) : Near v.abs (σ ∘ x) x := by
  have u := AlgebraicPrime.isNonarchimedean f.1
  refine .trans u (fun k => ?_) (H.symm u)
  simpa [← f.abs_apply (x k), ← f.abs_apply (x k - _)] using H k

theorem exists_int (p : v.p.Prime) {q : ℚ} (H : v.abs q ≤ 1) : ∃ n : ℤ, v.abs (q - n) < 1 := by
  have := Fact.mk p
  have e (q : ℚ) : v.abs q = ‖(q : ℚ_[v.p])‖ := by rw [AlgebraicPrime.abs_ratCast p, Padic.eq_padicNorm]
  let z : ℤ_[v.p] := ⟨q, e q ▸ H⟩
  obtain ⟨n, d⟩ := PadicInt.denseRange_intCast.exists_dist_lt z one_pos
  have := e (q - n)
  push_cast at this
  exact ⟨n, this.trans_lt (by rwa [dist_eq_norm] at d)⟩

variable (I h) in
def Lifts (v : AlgebraicPrime) : Prop := ∀ (t : Par e m → ℤ) (y : Fin m → Qbar), IsCommonZero I y → (∀ k, v.abs (y k) ≤ 1) →
  Near v.abs (through h (fun i => (t (.inr i) : Qbar)) y) (fun i => (t i : Qbar)) → ∃ x, Over I h t x ∧ Near v.abs x y

theorem exists_class (H : ∀ᶠ v in large, Discriminants I h D v) (L : ∀ᶠ v in large, Lifts I h v) :
    ∀ᶠ v in large, ∀ y, Rational I v y → ∃ a : Par e m → ℤ, ∀ t : Par e m → ℤ, (∀ i, t i ≡ a i [ZMOD v.p]) →
      (∃ Δ ∈ D, ¬ (v.p : ℤ) ∣ eval t Δ) ∧ ∃ x, Over I h t x ∧ Near v.abs x y := by
  let F := through (K := MvPolynomial (Fin e × Fin m ⊕ Fin m) ℚ) h (X ∘ .inl) (X ∘ .inr)
  have hF (M y i) : aeval (Sum.elim M y) (F i) = through (K := Qbar) h M y i := by
    simpa [Function.comp_def, F] using (congrFun (through_map (h := h) (aeval (R := ℚ) (Sum.elim M y)).toRingHom (X ∘ .inl) (X ∘ .inr)) i).symm
  filter_upwards [H, L, eventually_all.2 fun i => large_aeval (F i), (eventually_all_finset D).2 fun Δ _ => large_aeval Δ]
    with v H L red red' y ⟨p, on, n, near⟩
  have u := AlgebraicPrime.isNonarchimedean p
  have cong {M M' y y'} (a : Near v.abs M M') (b : Near v.abs y y') : Near v.abs (through h M y) (through h M' y') := fun i => by
    simpa only [hF] using red i (Sum.elim M y) (Sum.elim M' y') (Sum.rec a b)
  obtain ⟨M, Δ, mem, unit⟩ := H.cover on near.left
  have c := cong (near_modEq p fun i => .refl (M i)) near
  have rat (i) : through h (fun i => (M i : Qbar)) (fun k => n k) i = (through h (fun i => (M i : ℚ)) (fun k => n k) i : ℚ) := by
    simpa [Function.comp_def] using congrFun (through_map (h := h) (Rat.castHom Qbar) (fun i => M i) fun k => n k) i
  choose a ha using fun i => exists_int p (rat i ▸ (c.symm u).left i)
  refine ⟨a, fun t ht => ?_⟩
  have k := (c.trans u fun i => ⟨(c.symm u).left i, (rat i).symm ▸ ha i⟩).trans u (near_modEq p ht)
  refine ⟨⟨Δ, mem, fun d => unit.not_gt ((AlgebraicPrime.abs_lt_one_congr p (red' Δ mem _ _ k).2).2 ?_)⟩,
    L t y on near.left (((cong (fun i => k (.inr i)) (.refl near.left)).symm u).trans u k)⟩
  rwa [show aeval (fun i => (t i : Qbar)) Δ = (eval t Δ : ℤ) from aeval_algebraMap_apply Qbar t Δ, AlgebraicPrime.abs_intCast_lt_iff p]

theorem exists_modEq_all {σ ι : Type} (s : Finset ι) {q : ι → ℕ} (H : Pairwise fun i j => (q i).Coprime (q j)) (a : ι → σ → ℤ) :
    ∃ c : σ → ℤ, ∀ i ∈ s, ∀ k, c k ≡ a i k [ZMOD q i] := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := exists_modEq (Nat.Coprime.prod_left fun j m => H (ne_of_mem_of_not_mem m n)) b (a i)
    exact ⟨c, (forall_mem_insert ..).2 ⟨fun k => (hc k).2, fun j m k =>
      ((hc k).1.of_dvd (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem q m))).trans (hb j m k)⟩⟩

end ShtukaTheory.Abelian.Reference.Approx.Fibres
