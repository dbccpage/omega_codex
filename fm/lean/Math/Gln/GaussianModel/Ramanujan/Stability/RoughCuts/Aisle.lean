import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.ImageConvergence

namespace RamanujanBound
open CategoryTheory Limits Real Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
  [IsTriangulated D] [HasCoproducts.{0} D] [HasProductsOfShape ℕ D] [IsTriangulated M] [HasCoproducts.{0} M] [Sized D]
  (σ : Stability (FinPart D)) (U : M ⥤ D) [U.CommShift ℤ] [U.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) U] (ε θ : ℝ)

structure Aisle (A : M) : Prop where
  lower : σ.Lower (θ + ε) (U.obj A)
  perp {Q : M} : σ.Upper θ (U.obj Q) → Perp A Q

structure HasFree : Prop where
  nonneg : 0 ≤ ε
  le : ε ≤ 1
  free {θ : ℝ} {Y : D} {N : M} (y : Y ⟶ U.obj N) : σ.Lower θ Y → ∃ (A : M) (a : A ⟶ N) (v : _), Aisle σ U ε θ A ∧ v ≫ U.map a = y

variable {σ U ε θ} {A A' A'' N : M} {X Y : D}

theorem HasFree.of_adjunction {F : D ⥤ M} [F.CommShift ℤ] [F.IsTriangulated] (j : F ⊣ U) (n : 0 ≤ ε) (l : ε ≤ 1)
    (h : ∀ θ B, σ.below θ B → σ.Lower (θ + ε) (U.obj (F.obj B.obj))) : HasFree σ U ε := by
  have := j.isLeftAdjoint
  exact ⟨n, l, fun {θ Y N} y l => ⟨F.obj Y, (j.homEquiv ..).symm y, j.unit.app Y,
    ⟨Generated.map l (F ⋙ U) fun _ ⟨B, b, e⟩ => e ▸ h θ B b, fun k => (Perp.adj_iff j).2 (l.perp k)⟩, by
      rw [← j.homEquiv_unit, Equiv.apply_symm_apply]⟩⟩

namespace Aisle

theorem ext (t : IsExt A A' A'') (h : Aisle σ U ε θ A) (h' : Aisle σ U ε θ A'') : Aisle σ U ε θ A' :=
  ⟨.ext (t.map U) h.lower h'.lower, fun k => t.perp_left (h.perp k) (h'.perp k)⟩

theorem shift (h : Aisle σ U ε (θ + π) A) : Aisle σ U ε θ (A⟦(1 : ℤ)⟧) :=
  ⟨Generated.iso h.lower.shift_one ((U.commShiftIso (1 : ℤ)).app A).symm,
    fun k => (Perp.shift_iff 1).2 (h.perp ((k.shift (-1)).of_iso ((U.commShiftIso (-1 : ℤ)).app _).symm))⟩

theorem sigma {ι : Type} {A : ι → M} (h : ∀ i, Aisle σ U ε θ (A i)) : Aisle σ U ε θ (∐ A) :=
  ⟨.sum _ (isColimitOfHasCoproductOfPreservesColimit U A) fun i => (h i).lower, fun k f => by ext i; simpa using (h i).perp k _⟩

theorem cone (t : IsExt A A' A'') (h : Aisle σ U ε θ A) (h' : Aisle σ U ε θ A') : Aisle σ U ε θ A'' :=
  .ext t.rot h' (.shift ⟨h.lower.mono, fun k => h.perp k.mono⟩)

end Aisle

namespace HasFree
variable (h : HasFree σ U ε)
include h

theorem extend (l : Aisle σ U ε θ A) {a : A ⟶ N} {u : X ⟶ Y} {y : Y ⟶ U.obj N} {v} (o : σ.Onto θ u) (e : v ≫ U.map a = u ≫ y) :
    ∃ (A : M) (a : A ⟶ N) (v : _), Aisle σ U ε θ A ∧ v ≫ U.map a = y := by
  obtain ⟨L, g, s, low⟩ := o
  obtain ⟨Q, q, t⟩ := IsTri.cone a
  obtain ⟨w, hw⟩ := s.desc (y ≫ U.map q) (by rw [← reassoc_of% e, (t.map U).zero, comp_zero])
  obtain ⟨F, f, w, l', rfl⟩ := h.free w low
  obtain ⟨Q', q', t'⟩ := IsTri.cone f
  obtain ⟨A', a', t''⟩ := IsTri.cocone (q ≫ q')
  obtain ⟨_, _, o, -⟩ := t.octahedral_cocone t' t''
  obtain ⟨v, e⟩ := (t''.map U).lift y (by simp [← reassoc_of% hw, (t'.map U).zero])
  exact ⟨A', a', v, .ext o.isExt l l', e⟩

theorem kill (l : Aisle σ U ε θ A) {a : A ⟶ N} {w : Y ⟶ U.obj A} (low : σ.Lower (θ + π) Y) (e : w ≫ U.map a = 0) :
    ∃ (A' : M) (t : A ⟶ A') (a' : _), Aisle σ U ε θ A' ∧ t ≫ a' = a ∧ w ≫ U.map t = 0 := by
  obtain ⟨K, k, s⟩ := IsTri.cocone a
  obtain ⟨w, rfl⟩ := (s.map U).lift w e
  obtain ⟨F, f, w, l', rfl⟩ := h.free w low
  obtain ⟨A', t, s'⟩ := IsTri.cone (f ≫ k)
  obtain ⟨a', e⟩ := s'.desc a (by simp [s.zero])
  exact ⟨A', t, a', .ext s'.isExt.rot l l'.shift, e, by simpa using w ≫= (s'.map U).zero⟩

theorem exists_iso {J : D} (j : J ⟶ U.obj N) (inj : ∀ u : J ⟶ J, u ≫ j = j → u = 𝟙 J)
    (first : ∃ (A : M) (a : A ⟶ N) (v : _), Aisle σ U ε θ A ∧ v ≫ U.map a = j)
    (all : ∀ A (a : A ⟶ N), Aisle σ U ε θ A → ∃ p, p ≫ j = U.map a) :
    ∃ (A : M) (a : A ⟶ N) (e : U.obj A ≅ J), Aisle σ U ε θ A ∧ e.hom ≫ j = U.map a := by
  choose P hP using all
  let α := {x : Σ A : M, (A ⟶ N) × (J ⟶ U.obj A) // Aisle σ U ε θ x.1 ∧ x.2.2 ≫ U.map x.2.1 = j}
  have step (x : α) : ∃ (y : α) (t : x.1.1 ⟶ y.1.1), t ≫ y.1.2.1 = x.1.2.1 ∧ U.map t = P _ x.1.2.1 x.2.1 ≫ y.1.2.2 := by
    obtain ⟨A', t, a', l', e, z⟩ := h.kill x.2.1 (a := x.1.2.1) (w := 𝟙 _ - P _ x.1.2.1 x.2.1 ≫ x.1.2.2)
      (x.2.1.lower.mono (by linarith [h.le, two_le_pi])) (by simp [x.2.2, hP])
    exact ⟨⟨⟨A', a', x.1.2.2 ≫ U.map t⟩, l', by simp [← U.map_comp, e, x.2.2]⟩, t, e, by simpa [sub_eq_zero] using z⟩
  choose next t ht ut using step
  obtain ⟨A, a, s, t, l, hs, ht, ut⟩ : ∃ (A : ℕ → M) (a : ∀ n, A n ⟶ N) (s : ∀ n, J ⟶ U.obj (A n)) (t : ∀ n, A n ⟶ A (n + 1))
      (l : ∀ n, Aisle σ U ε θ (A n)), (∀ n, s n ≫ U.map (a n) = j) ∧ (∀ n, t n ≫ a (n + 1) = a n) ∧ ∀ n, U.map (t n) = P _ (a n) (l n) ≫ s (n + 1) :=
    have ⟨A, a, s, k⟩ := first
    let x (n : ℕ) : α := n.rec ⟨⟨A, a, s⟩, k⟩ fun _ => next
    ⟨fun n => (x n).1.1, fun n => (x n).1.2.1, fun n => (x n).1.2.2, fun n => t (x n), fun n => (x n).2.1, fun n => (x n).2.2, fun _ => ht _, fun _ => ut _⟩
  obtain ⟨L, g, T⟩ := IsTri.cone (hocolimMap t)
  obtain ⟨b, hb⟩ := T.desc (Sigma.desc a) (by ext; simp [hocolimMap, ht])
  have lL : Aisle σ U ε θ L := .cone T.isExt (.sigma l) (.sigma l)
  have col := isColimitOfHasCoproductOfPreservesColimit U A
  have ext {W : D} {u v : U.obj (∐ A) ⟶ W} (e : ∀ n, U.map (Sigma.ι A n) ≫ u = U.map (Sigma.ι A n) ≫ v) : u = v := Cofan.IsColimit.hom_ext col _ _ e
  have desc {W : D} (u : ∀ n, U.obj (A n) ⟶ W) : ∃ v, ∀ n, U.map (Sigma.ι A n) ≫ v = u n := ⟨_, Cofan.IsColimit.fac col u⟩
  have tele n : U.map (Sigma.ι A n) ≫ U.map (hocolimMap t) = U.map (Sigma.ι A n) - P _ (a n) (l n) ≫ s (n + 1) ≫ U.map (Sigma.ι A (n + 1)) := by
    rw [← U.map_comp]; simp [hocolimMap, ut]
  have sp n : s n ≫ P _ (a n) (l n) = 𝟙 J := inj _ (by simp [hP, hs])
  obtain ⟨r, hr⟩ := desc fun n => U.map (Sigma.ι A n) - P _ (a n) (l n) ≫ ∑ i ∈ .range n, s (i + 1) ≫ U.map (Sigma.ι A (i + 1))
  have : Epi (U.map g) := Pretriangulated.Triangle.epi₂ _ (T.map U).choose_spec <|
    Pretriangulated.Triangle.mor₃_eq_zero_of_mono₁ _ (T.map U).choose_spec <| show Mono (U.map (hocolimMap t)) from
      mono_of_mono_fac (f := r) (h := 𝟙 _) (ext fun n => by simp [reassoc_of% tele, hr, reassoc_of% sp, Finset.sum_range_succ])
  obtain ⟨p, hp⟩ := desc fun n => P _ (a n) (l n)
  obtain ⟨p, rfl⟩ := (T.map U).desc p (ext fun n => by simp [reassoc_of% tele, hp, sp])
  have rel n : U.map (Sigma.ι A n) ≫ U.map g = P _ (a n) (l n) ≫ s (n + 1) ≫ U.map (Sigma.ι A (n + 1)) ≫ U.map g := by
    simpa [reassoc_of% tele, sub_eq_zero] using U.map (Sigma.ι A n) ≫= (T.map U).zero
  have const n : s n ≫ U.map (Sigma.ι A n) ≫ U.map g = s 0 ≫ U.map (Sigma.ι A 0) ≫ U.map g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, rel n, reassoc_of% sp]
  refine ⟨L, b, ⟨p, s 0 ≫ U.map (Sigma.ι A 0) ≫ U.map g, (cancel_epi (U.map g)).1 (ext fun n => ?_), by simp [hp, sp]⟩, lL,
    (cancel_epi (U.map g)).1 (ext fun n => ?_)⟩
  · rw [reassoc_of% hp, Category.comp_id, rel n, const (n + 1)]
  · simp only [reassoc_of% hp, hP, ← U.map_comp, hb]; simp

theorem exists_cut (sp : σ.Spacious) {B : FinPart D} {V : D} (t : IsExt B.obj (U.obj N) V) (up : σ.Upper (θ + ε) V) :
    ∃ A Q, IsExt A N Q ∧ Aisle σ U ε θ A ∧ isFin D (U.obj A) ∧ σ.Upper θ (U.obj Q) := by
  have := h.nonneg; have := h.le
  obtain ⟨b, _, t⟩ := t
  obtain ⟨J, j, ⟨lJ, first⟩, ⟨_, _, t', a⟩, all⟩ := sp.exists_greatest (θ := θ) (B := B)
    (fun {Y} y => σ.Lower (θ + ε) Y ∧ ∃ (A : M) (a : A ⟶ N) (v : _), Aisle σ U ε θ A ∧ v ≫ U.map a = y ≫ b) (fun k => k.1.mono)
    (fun y k => by
      choose l A a v l' e using k
      exact ⟨.sigma l, _, Sigma.desc a, Sigma.desc fun i => v i ≫ U.map (Sigma.ι A i), .sigma l', by ext; simp [← U.map_comp, e]⟩)
    fun o ⟨l, _, _, _, l', e⟩ => ⟨o.lower l, h.extend l' o (by simpa using e)⟩
  obtain ⟨W, w, s⟩ := IsTri.cone (j.hom ≫ b)
  obtain ⟨_, _, o, -⟩ := (FinPart.isTri_iff.1 t').exists_octahedron t s
  have uW : σ.Upper θ W := o.isExt.upper₂ a.upper up.mono
  obtain ⟨A, a, e, l, he⟩ := h.exists_iso (j.hom ≫ b)
    (fun u e => s.cancel_left (lJ.perp (uW.shift (-1) (by push_cast; linarith [two_le_pi]))) (by simpa)) first fun A a l => by
      obtain ⟨y, e⟩ := t.lift (U.map a) (l.lower.perp up _)
      obtain ⟨p, rfl⟩ := all (y := y) ⟨l.lower, A, a, 𝟙 _, l, by simp [e]⟩ (sp.tame l.lower.mono)
      exact ⟨p, by simpa using e⟩
  obtain ⟨Q, q, T⟩ := IsTri.cone a
  obtain ⟨i, -⟩ := (he ▸ s.iso_comp e.hom).cone_unique (T.map U)
  exact ⟨A, Q, T.isExt, l, isFin.of_iso J.property e.symm, uW.of_iso i⟩

end HasFree
end RamanujanBound
