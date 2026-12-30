import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

noncomputable section
namespace RamanujanBound.Blowing
open Function Variety
open MvPolynomial (eval₂Hom)
variable {k ι : Type} [Field k] [DecidableEq ι] {X : Variety k}

structure Rees (z : ι → X.Point) where
  W : Variety k
  [isDomain : IsDomain W.A]
  map : Map W X
  [linear : map.Linear]
  κ : Type
  [fintype : Fintype κ]
  b : κ → ι
  a : κ → X.Form
  f : ι → W.Form
  t : κ → W.Form
  e : W.G ≃+ X.G × (ι → ℤ)
  e_map (g) : e (map.deg g) = (g, 0)
  e_f (i) : e (f i).deg = (0, -Pi.single i 1)
  e_t (j) : e (t j).deg = ((a j).deg, Pi.single (b j) 1)
  span (i) : Ideal.span ((fun j => (a j).val) '' (b ⁻¹' {i})) = (z i).ideal
  eq (j) : map.ring (a j).val = (f (b j)).val * (t j).val
  gen : Surjective (eval₂Hom map.ring fun v => (Sum.elim f t v).val)
  irr : W.irr = X.irr.map map.ring * ⨅ i, Ideal.span (.range fun j : {j // b j = i} => (t j).val)
  hom {B : Type} [CommRing B] (g : X.A →+* B) (s : ι → B) (v : κ → B) : (∀ i, IsRegular (s i)) → (∀ j, g (a j).val = s (b j) * v j) →
    ∃ φ : W.A →+* B, (∀ a, φ (map.ring a) = g a) ∧ (∀ i, φ (f i).val = s i) ∧ ∀ j, φ (t j).val = v j

attribute [instance] Rees.isDomain Rees.linear Rees.fintype
attribute [simp] Rees.e_map Rees.e_f Rees.e_t

omit [DecidableEq ι] in
theorem exists_relations {A κ : Type} [CommRing A] [IsDomain A] (b : κ → ι) (a : κ → A) : ∃ P : Ideal (MvPolynomial (ι ⊕ κ) A), P.IsPrime ∧
    (∀ j, .C (a j) - .X (.inl (b j)) * .X (.inr j) ∈ P) ∧ ∀ {B : Type} [CommRing B] (g : A →+* B) (s : ι → B) (v : κ → B),
      (∀ i, IsRegular (s i)) → (∀ j, g (a j) = s (b j) * v j) → ∀ p ∈ P, eval₂Hom g (Sum.elim s v) p = 0 := by
  obtain ⟨K, _, e, inj⟩ : ∃ (K : Type) (_ : Field K) (e : MvPolynomial ι A →+* K), ∀ p, e p = 0 ↔ p = 0 :=
    ⟨FractionRing _, inferInstance, algebraMap _ (FractionRing (MvPolynomial ι A)), fun _ => IsFractionRing.to_map_eq_zero_iff⟩
  obtain ⟨φ, hC, hf, ht⟩ : ∃ φ : MvPolynomial (ι ⊕ κ) A →+* K, (∀ a, φ (.C a) = e (.C a)) ∧ (∀ i, φ (.X (.inl i)) = e (.X i)) ∧
      ∀ j, φ (.X (.inr j)) * e (.X (b j)) = e (.C (a j)) :=
    ⟨eval₂Hom (e.comp MvPolynomial.C) (Sum.elim (fun i => e (.X i)) fun j => e (.C (a j)) / e (.X (b j))), by simp [inj]⟩
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, by simp [hC, hf, ← ht, mul_comm], fun g s v reg eq p (hp : φ p = 0) => ?_⟩
  have key (p : MvPolynomial (ι ⊕ κ) A) : ∃ m q, IsRegular (eval₂Hom g s m) ∧ e m * φ p = e q ∧ eval₂Hom g s m * eval₂Hom g (Sum.elim s v) p = eval₂Hom g s q := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨1, .C a, by simp [hC, isRegular_one]⟩
    | add p p' h h' =>
      obtain ⟨m, q, r, x, y⟩ := h
      obtain ⟨m', q', r', x', y'⟩ := h'
      refine ⟨m * m', m' * q + m * q', map_mul (eval₂Hom g s) m m' ▸ r.mul r', ?_, ?_⟩ <;> simp only [map_mul, map_add, ← x, ← y, ← x', ← y'] <;> ring
    | mul_X p n h =>
      obtain ⟨m, q, r, x, y⟩ := h
      obtain i | j := n
      · exact ⟨m, q * .X i, r, by simp only [map_mul, ← x, ← y, hf, mul_assoc, MvPolynomial.eval₂Hom_X', Sum.elim_inl, and_self]⟩
      · refine ⟨m * .X (b j), q * .C (a j), by simpa using r.mul (reg (b j)), ?_, ?_⟩ <;>
          simp only [map_mul, ← x, ← y, ← ht, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Sum.elim_inr, eq] <;> ring
  obtain ⟨m, q, r, x, y⟩ := key p
  obtain rfl := (inj q).1 (by rw [← x, hp, mul_zero])
  exact r.left.mul_left_eq_zero_iff.1 (y.trans (map_zero _))

theorem nonempty_rees [X.Projective] [IsDomain X.A] [Fintype ι] (z : ι → X.Point) : Nonempty (Rees z) := by
  obtain ⟨κ, _, b, a, span⟩ : ∃ (κ : Type) (_ : Fintype κ) (b : κ → ι) (a : κ → X.Form),
      ∀ i, Ideal.span ((fun j => (a j).val) '' (b ⁻¹' {i})) = (z i).ideal := by
    choose n a h using fun i => exists_forms (IsNoetherian.noetherian (z i).ideal)
    refine ⟨Σ i, Fin (n i), inferInstance, Sigma.fst, fun j => a j.1 j.2, fun i => ?_⟩
    rw [← h, ← Set.range_sigmaMk, ← Set.range_comp]; rfl
  obtain ⟨P, prime, rel, hom⟩ := exists_relations b fun j => (a j).val
  let U := X.regrade (.inl X.G (ι → ℤ))
  let w : ι ⊕ κ → U.G := Sum.elim (fun i => (0, -Pi.single i 1)) fun j => ((a j).deg, Pi.single (b j) 1)
  let V := U.poly w
  let u : Map V X := (X.regradeMap _).comp (U.polyMap w)
  change Ideal V.A at P
  let Y := V.cut (V.core P)
  let m : Map Y X := u.comp (V.cutMap _)
  let x (v) : Y.Form := (V.cutMap _).form (U.polyVar w v)
  let J := X.irr.map m.ring * ⨅ i, Ideal.span (.range fun j : {j // b j = i} => (x (.inr j)).val)
  have : IsNoetherianRing V.A := inferInstanceAs (IsNoetherianRing (MvPolynomial (ι ⊕ κ) X.A))
  have fg : J.FG := (inferInstance : IsNoetherianRing (V.A ⧸ V.core P)).noetherian J
  let o := Y.openMap J fg <| (Ideal.mul_le_inf.trans inf_le_left).trans <| Ideal.map_le_iff_le_comap.2 fun _ h =>
    Ideal.le_radical (Ideal.mem_map_of_mem (V.cutMap _).ring (Ideal.mem_map_of_mem (U.polyMap w).ring h))
  have : Ideal.IsPrime (α := V.A) P := prime
  refine ⟨{
    W := Y.withIrr J fg, isDomain := Ideal.Quotient.isDomain (V.core P), map := m.comp o, linear := ⟨fun _ => rfl⟩, κ, b, a, span
    f i := o.form (x (.inl i)), t j := o.form (x (.inr j)), e := .refl (X.G × (ι → ℤ)), e_map _ := rfl, e_f _ := rfl, e_t _ := rfl, irr := rfl
    eq j := ?_, gen := ?_, hom g s v reg eq := ?_ }⟩
  · refine (Ideal.Quotient.eq (I := V.core P) (y := (U.polyVar w (.inl (b j))).val * (U.polyVar w (.inr j)).val)).2
      ((mem_core (sub_mem (u.map_mem (a j).mem) (V.mul_mem (Form.mem _) (Form.mem _) ?_))).2 (rel j))
    exact Prod.ext (zero_add (a j).deg) (neg_add_cancel (Pi.single (b j) 1 : ι → ℤ))
  · refine (congrArg (fun φ : MvPolynomial (ι ⊕ κ) X.A →+* Y.A => Surjective φ) ?_).mpr (Ideal.Quotient.mk_surjective (I := V.core P))
    exact MvPolynomial.ringHom_ext (fun _ => MvPolynomial.eval₂Hom_C ..) (by rintro (_ | _) <;> exact MvPolynomial.eval₂Hom_X' ..)
  · exact ⟨Ideal.Quotient.lift (V.core P) (eval₂Hom g (Sum.elim s v)) fun p h => hom g s v reg eq p (core_le h),
      MvPolynomial.eval₂Hom_C g (Sum.elim s v), fun i => MvPolynomial.eval₂Hom_X' g (Sum.elim s v) (.inl i),
      fun j => MvPolynomial.eval₂Hom_X' g (Sum.elim s v) (.inr j)⟩

end RamanujanBound.Blowing
