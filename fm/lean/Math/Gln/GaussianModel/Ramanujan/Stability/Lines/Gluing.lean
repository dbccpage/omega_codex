import Gln.GaussianModel.Ramanujan.Stability.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Real Filter

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

def Slicing.ofPerp (below above : ℝ → D → Prop) (perp : ∀ {θ A B}, below θ A → above θ B → Perp A B)
    (iso : ∀ {θ} {A B : D}, (A ≅ B) → (below θ A → below θ B) ∧ (above θ A → above θ B))
    (mono : ∀ {θ θ' A}, below θ A → θ ≤ θ' → below θ' A) (shift : ∀ {θ A}, below θ (A⟦(1 : ℤ)⟧) ↔ below (θ + π) A)
    (cut : ∀ θ E, ∃ A B, IsExt A E B ∧ below θ A ∧ above θ B) (bound : ∀ E, ∃ θ θ', above θ E ∧ below θ' E) : Slicing D where
  below := below
  above := above
  below_iff {θ E} := ⟨fun h _ => perp h, fun h => by
    obtain ⟨A, B, ⟨f, g, t⟩, a, b⟩ := cut θ E
    have := (t.isExt.rot.perp_left (h B b) (perp (shift.2 (mono a (by angles))) b)).isZero
    exact (iso (t.isExt.nonempty_iso₁₂ this).some).1 a⟩
  above_iff {θ E} := ⟨fun h _ k => perp k h, fun h => by
    obtain ⟨A, B, t, a, b⟩ := cut θ E
    have := (t.inv.perp_right ((Perp.shift_iff 1).1 (perp (shift.2 (mono a (by angles))) b)) (h A a)).isZero
    exact (iso (t.nonempty_iso₂₃ this).some.symm).2 b⟩
  below_mono := mono
  below_shift_one := shift
  exists_cut := cut
  exists_below E := have ⟨_, _, _, h⟩ := bound E; ⟨_, h⟩
  exists_above E := have ⟨_, _, h, _⟩ := bound E; ⟨_, h⟩

section
variable (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

def Slicing.restrict (σ : Slicing D) (h : ∀ θ E, P E → P (σ.lo θ E) ∧ P (σ.hi θ E)) : Slicing P.FullSubcategory :=
  .ofPerp (fun θ E => σ.below θ E.obj) (fun θ E => σ.above θ E.obj) (fun a b => (Perp.map_iff P.ι).1 (a.perp b))
    (fun e => ⟨(·.of_iso (P.ι.mapIso e)), (·.of_iso (P.ι.mapIso e))⟩) (fun a l => a.mono l)
    ((Slicing.below_congr ((P.ι.commShiftIso (1 : ℤ)).app _)).trans σ.below_shift_one)
    (fun θ E => ⟨⟨_, (h θ _ E.2).1⟩, ⟨_, (h θ _ E.2).2⟩, (isExt_map_iff P.ι).1 (σ.isExt θ E.obj), σ.below_lo .., σ.above_hi ..⟩)
    fun E => have ⟨_, _, k⟩ := σ.exists_between E.obj; ⟨_, _, k.1, k.2⟩

theorem Slicing.Complete.restrict {σ : Slicing D} {μ : D → ℝ} (c : σ.Complete μ) {ρ : Slicing P.FullSubcategory} {ε : ℝ}
    (t : ρ.Turns σ (·.obj) ε) (closed : ∀ E, (∀ ε > 0, ∃ A B, P A ∧ μ B ≤ ε ∧ (IsExt A E B ∨ IsExt B E A)) → P E) :
    ρ.Complete fun E => μ E.obj := by
  have cone {A B : P.FullSubcategory} {f : A.obj ⟶ B.obj} {δ} : ConeLE (μ ·.obj) (ObjectProperty.homMk f) δ ↔ ConeLE μ f δ := by
    refine ⟨fun ⟨_, _, t, h⟩ => ⟨_, _, t.map P.ι, h⟩, fun h => ?_⟩
    obtain ⟨C, g, t⟩ := IsTri.cone (ObjectProperty.homMk f)
    exact ⟨C, g, t, (c.coneLE_iff (t.map P.ι)).1 h⟩
  refine ⟨⟨fun t => c.le_add (t.map P.ι), fun A => (c.iso ((P.ι.commShiftIso (1 : ℤ)).app A)).trans (c.shift_one _),
    c.eq_zero.trans ⟨IsZero.of_full_of_faithful_of_isZero P.ι _, P.ι.map_isZero⟩⟩, fun A f δ b s h => ?_, fun A f δ b s h => ?_⟩
  · obtain ⟨L, i, e, k, w⟩ := c.colimit (fun n => (A n).obj) (fun n => (f n).hom) (t.bounded b) s fun n => cone.1 (h n)
    have p : P L := closed L fun ε p => have ⟨n, _, _, t, l⟩ := (k ε p).exists; ⟨_, _, (A n).2, l, .inl t.isExt⟩
    refine ⟨⟨L, p⟩, fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (e n),
      fun ε p => (k ε p).mono fun _ => (cone (B := ⟨L, _⟩)).2, fun E u h => ?_⟩
    obtain ⟨v, h⟩ := w E.obj (fun n => (u n).hom) fun n => congrArg (·.hom) (h n)
    exact ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (h n)⟩
  · obtain ⟨L, i, e, k, w⟩ := c.limit (fun n => (A n).obj) (fun n => (f n).hom) (t.bounded b) s fun n => cone.1 (h n)
    have p : P L := closed L fun ε p =>
      have ⟨n, _, _, t, l⟩ := (k ε p).exists; ⟨_, _, (A n).2, (c.shift ..).trans_le l, .inr t.isExt.inv⟩
    refine ⟨⟨L, p⟩, fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (e n),
      fun ε p => (k ε p).mono fun _ => (cone (A := ⟨L, _⟩)).2, fun E u h => ?_⟩
    obtain ⟨v, h⟩ := w E.obj (fun n => (u n).hom) fun n => congrArg (·.hom) (h n)
    exact ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (h n)⟩

end

theorem IsExt.exists_adjoint {F : T ⥤ D} {G : D ⥤ T} [F.Full] [F.Faithful] [G.CommShift ℤ] [G.IsTriangulated] {A B : T} {E : D}
    (t : IsExt A (G.obj E) B) (a : F ⊣ G) : ∃ V, IsExt (F.obj A) E V ∧ Nonempty (B ≅ G.obj V) := by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨f, rfl⟩ := (a.homEquiv A E).surjective f
  obtain ⟨V, h, u⟩ := IsTri.cone f
  exact ⟨V, u.isExt, ⟨(t.cone_unique ((u.map G).iso_comp (a.unit.app A))).choose⟩⟩

variable (i : T ⥤ D) (U : D ⥤ T) (s : D ⥤ D)

structure IsLine where
  adj : i ⊣ U
  koszul (E : D) : IsExt (s.obj (s.obj E)) (s.obj E ⊞ s.obj E) E
  zero (A : T) : IsZero (U.obj (s.obj (i.obj A)))
  isZero {E : D} : IsZero (U.obj (s.obj E)) → IsZero (U.obj E) → IsZero E

namespace IsLine
variable {i U s} [U.CommShift ℤ] [U.IsTriangulated] (L : IsLine i U s) (τ : Slicing T)
include L

variable {τ} in
theorem below_next {θ : ℝ} {E : D} (h : τ.below θ (U.obj (s.obj (s.obj E)))) (k : τ.below θ (U.obj (s.obj E))) : τ.below θ (U.obj E) :=
  ((L.koszul E).map U).below₃ h (((IsExt.biprod ..).map U).below₂ k k)

variable {τ} in
theorem below_prev {θ : ℝ} {E : D} (k : τ.below θ (U.obj (s.obj E))) (h : τ.below θ (U.obj E)) : τ.below (θ + π) (U.obj (s.obj (s.obj E))) :=
  ((L.koszul E).map U).below₁ (((IsExt.biprod ..).map U).below₂ k k).mono h

variable [i.Full] [i.Faithful] [s.CommShift ℤ] [s.IsTriangulated] [s.IsEquivalence] [IsTriangulated D]

theorem exists_cut (θ : ℝ) (E : D) : ∃ A V, IsExt A E V ∧ (τ.below θ (U.obj (s.obj A)) ∧ τ.below θ (U.obj A)) ∧
    (τ.above θ (U.obj (s.obj V)) ∧ τ.above θ (U.obj V)) ∧ ∀ X, τ.above θ (U.obj (s.obj X)) → τ.above θ (U.obj X) → Perp A X := by
  have a : i ⋙ s.inv ⊣ s ⋙ U := L.adj.comp s.asEquivalence.symm.toAdjunction
  obtain ⟨W, t, ⟨e⟩⟩ := (τ.isExt θ ((s ⋙ U).obj E)).exists_adjoint a
  obtain ⟨V, t', ⟨e'⟩⟩ := (τ.isExt θ (U.obj W)).exists_adjoint L.adj
  obtain ⟨A, u, v⟩ := t.assoc' t'
  have b := (τ.below_lo θ ((s ⋙ U).obj E)).of_iso (asIso (a.unit.app _))
  refine ⟨A, V, v, ⟨(u.map (s ⋙ U)).below₂ b (.zero (L.zero _)), (u.map U).below₂ (L.below_next (.zero ?_) b) ?_⟩,
    ⟨(t'.map (s ⋙ U)).above₃ (a := θ + π) (.zero (L.zero _)) ((τ.above_hi ..).of_iso e), (τ.above_hi ..).of_iso e'⟩, fun X h k =>
    u.perp_left ((Perp.adj_iff a).2 ((τ.below_lo ..).perp h)) ((Perp.adj_iff L.adj).2 ((τ.below_lo ..).perp k))⟩
  · exact (L.zero _).of_iso ((s ⋙ U).mapIso (s.asEquivalence.counitIso.app _))
  · exact (τ.below_lo ..).of_iso (asIso (L.adj.unit.app _))

def glue : Slicing D :=
  .ofPerp (fun θ E => τ.below θ (U.obj (s.obj E)) ∧ τ.below θ (U.obj E)) (fun θ E => τ.above θ (U.obj (s.obj E)) ∧ τ.above θ (U.obj E))
    (fun {θ E X} h k => by
      obtain ⟨A, V, t, a, v, p⟩ := L.exists_cut τ θ E
      have := L.isZero (((t.map (s ⋙ U)).below₃ a.1 h.1).isZero v.1) (((t.map U).below₃ a.2 h.2).isZero v.2)
      exact (p X k.1 k.2).of_iso (t.nonempty_iso₁₂ this).some (.refl _))
    (fun e => ⟨fun h => ⟨h.1.of_iso ((s ⋙ U).mapIso e), h.2.of_iso (U.mapIso e)⟩,
      fun h => ⟨h.1.of_iso ((s ⋙ U).mapIso e), h.2.of_iso (U.mapIso e)⟩⟩)
    (fun h l => ⟨h.1.mono l, h.2.mono l⟩)
    (and_congr ((Slicing.below_congr (((s ⋙ U).commShiftIso (1 : ℤ)).app _)).trans τ.below_shift_one)
      ((Slicing.below_congr ((U.commShiftIso (1 : ℤ)).app _)).trans τ.below_shift_one))
    (fun θ E => have ⟨A, V, t, a, v, _⟩ := L.exists_cut τ θ E; ⟨A, V, t, a, v⟩)
    fun E => have ⟨_, a, b⟩ := ((τ.eventually_between (U.obj (s.obj E))).and (τ.eventually_between (U.obj E))).exists
      ⟨_, _, ⟨a.1, b.1⟩, a.2, b.2⟩

theorem turns₀ : (L.glue τ).Turns τ (s ⋙ U).obj 0 := ⟨fun _ _ h => h.1.mono, fun _ _ h => h.1.mono⟩

theorem turns₁ : (L.glue τ).Turns τ U.obj 0 := ⟨fun _ _ h => h.2.mono, fun _ _ h => h.2.mono⟩

end IsLine
end RamanujanBound
