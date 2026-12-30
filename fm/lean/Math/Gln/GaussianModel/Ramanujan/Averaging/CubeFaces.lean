import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.Defs
import Gln.GaussianModel.Ramanujan.Averaging.Edge.Defs
import Gln.GaussianModel.Ramanujan.Descent.RoofCube

namespace RamanujanBound.Average

open CategoryTheory Limits Descent

noncomputable section

variable {s : ℕ} {A B : Type*} [Category A] [Category B]

structure Arrow (s : ℕ) where
  dir : Fin s
  (src tgt : Corner s)
  isEdge : IsEdge dir src tgt

instance : Finite (Arrow s) := .of_injective (fun e : Arrow s => (e.dir, e.src, e.tgt)) (by rintro ⟨⟩ ⟨⟩; simp)

variable (s A) in
structure Frame where
  (M J : Corner s → A)
  W : Arrow s → A
  jet (c) : M c ⟶ J c
  src (e) : W e ⟶ J e.src
  tgt (e) : W e ⟶ J e.tgt

abbrev Corners (v : Cube s) := {c // Face.Has v.side c}
abbrev Arrows (v : Cube s) := {e : Arrow s // Face.Has v.side e.src ∧ Face.Has v.side e.tgt}

variable {u v : Cube s}

theorem has_of_le (l : u ≤ v) {c} (h : Face.Has v.side c) : Face.Has u.side c := fun i e => h i (l _ _ e)
theorem Face.Has.eq {v : Face s} {c i σ} (h : v.Has c) (e : v i = some σ) : c i = σ := by have := h i; cases σ <;> simp_all

abbrev Corners.of_le (c : Corners v) (l : u ≤ v) : Corners u := ⟨c, has_of_le l c.2⟩
abbrev Arrows.of_le (e : Arrows v) (l : u ≤ v) : Arrows u := ⟨e, has_of_le l e.2.1, has_of_le l e.2.2⟩
abbrev Arrows.src (e : Arrows v) : Corners v := ⟨_, e.2.1⟩
abbrev Arrows.tgt (e : Arrows v) : Corners v := ⟨_, e.2.2⟩

theorem Arrows.side (e : Arrows v) : v.side e.1.dir = none := Option.eq_none_iff_forall_ne_some.2 fun σ h => by
  simpa [e.1.isEdge.src, e.1.isEdge.tgt] using (e.2.1.eq h).trans (e.2.2.eq h).symm

namespace Frame

variable (F : Frame s A) {T U : A}

abbrev map (G : A ⥤ B) : Frame s B :=
  ⟨fun c => G.obj (F.M c), fun c => G.obj (F.J c), fun e => G.obj (F.W e), fun c => G.map (F.jet c), fun e => G.map (F.src e), fun e => G.map (F.tgt e)⟩

variable (v T) in
structure Fork where
  m (c : Corners v) : T ⟶ F.M c
  w (e : Arrows v) : T ⟶ F.W e
  src (e) : w e ≫ F.src e = m e.src ≫ F.jet _
  tgt (e) : w e ≫ F.tgt e = m e.tgt ≫ F.jet _

namespace Fork

variable {F} (x : F.Fork v T)

abbrev comp (f : U ⟶ T) : F.Fork v U := ⟨fun c => f ≫ x.m c, fun e => f ≫ x.w e, fun e => by simp [x.src], fun e => by simp [x.tgt]⟩

abbrev of_le (x : F.Fork u T) (l : u ≤ v) : F.Fork v T :=
  ⟨fun c => x.m (c.of_le l), fun e => x.w (e.of_le l), fun e => x.src (e.of_le l), fun e => x.tgt (e.of_le l)⟩

abbrev map (G : A ⥤ B) : (F.map G).Fork v (G.obj T) :=
  ⟨fun c => G.map (x.m c), fun e => G.map (x.w e), fun e => by simpa using G.congr_map (x.src e), fun e => by simpa using G.congr_map (x.tgt e)⟩

structure Universal : Prop where
  ext {U : A} {f g : U ⟶ T} : (∀ c, f ≫ x.m c = g ≫ x.m c) → (∀ e, f ≫ x.w e = g ≫ x.w e) → f = g
  lift {U : A} (y : F.Fork v U) : ∃ f, (∀ c, f ≫ x.m c = y.m c) ∧ ∀ e, f ≫ x.w e = y.w e

end Fork

variable (v) in
abbrev shape : MulticospanShape := ⟨Arrows v ⊕ Corners v, Arrows v ⊕ Arrows v, fun | .inl e | .inr e => .inl e, fun | .inl e => .inr e.src | .inr e => .inr e.tgt⟩

variable (v) in
abbrev index : MulticospanIndex (shape v) A where
  left | .inl e => F.W e | .inr c => F.M c
  right | .inl e => F.J e.1.src | .inr e => F.J e.1.tgt
  fst | .inl e => F.src e | .inr e => F.tgt e
  snd | .inl _ | .inr _ => F.jet _

instance : FinCategory (WalkingMulticospan (shape v)) := by
  classical
  have := Fintype.ofFinite (Arrows v)
  have := Fintype.ofFinite (Corners v)
  infer_instance

namespace Fork

variable {F} (x : F.Fork v T)

abbrev cone : Multifork (F.index v) := .ofι _ T (fun | .inl e => x.w e | .inr c => x.m c) fun | .inl e => x.src e | .inr e => x.tgt e

abbrev ofCone (y : Multifork (F.index v)) : F.Fork v y.pt :=
  ⟨fun c => y.ι (.inr c), fun e => y.ι (.inl e), fun e => y.condition (.inl e), fun e => y.condition (.inr e)⟩

theorem universal_ofCone {y : Multifork (F.index v)} (h : IsLimit y) : (ofCone y).Universal :=
  ⟨fun m w => Multifork.IsLimit.hom_ext h (Sum.rec w m), fun z => ⟨h.lift z.cone, fun c => h.fac _ (.left (.inr c)), fun e => h.fac _ (.left (.inl e))⟩⟩

variable {x}

theorem Universal.map (h : x.Universal) (G : A ⥤ B) [PreservesFiniteLimits G] : (x.map G).Universal := by
  choose f m w using fun y : Multifork (F.index v) => h.lift (ofCone y)
  have l : IsLimit x.cone := Multifork.IsLimit.mk _ f (fun y => Sum.rec (w y) (m y))
    fun y g e => h.ext (fun c => (e (.inr c)).trans (m y c).symm) fun a => (e (.inl a)).trans (w y a).symm
  replace l := Multifork.isLimitMapOfPreserves _ G l
  refine ⟨fun m w => Multifork.IsLimit.hom_ext l (Sum.rec w m), fun {U} y => ?_⟩
  let z : Multifork ((F.index v).map G) := .ofι _ U (fun | .inl e => y.w e | .inr c => y.m c) fun | .inl e => y.src e | .inr e => y.tgt e
  exact ⟨l.lift z, fun c => l.fac _ (.left (.inr c)), fun e => l.fac _ (.left (.inl e))⟩

end Fork

structure Faces (X : Cube s ⥤ A) where
  fork (v : Cube s) : F.Fork v (X.obj v)
  universal (v : Cube s) : (fork v).Universal
  map_m {u v : Cube s} (f : u ⟶ v) (c) : X.map f ≫ (fork v).m c = (fork u).m (c.of_le f.le)
  map_w {u v : Cube s} (f : u ⟶ v) (e) : X.map f ≫ (fork v).w e = (fork u).w (e.of_le f.le)

theorem exists_faces [HasFiniteLimits A] : ∃ X, Nonempty (F.Faces X) := by
  have (v : Cube s) : ∃ (T : A) (x : F.Fork v T), x.Universal := ⟨_, _, Fork.universal_ofCone (limit.isLimit _)⟩
  choose T x h using this
  choose f m w using fun u v (l : u ≤ v) => (h v).lift ((x u).of_le l)
  exact ⟨⟨T, fun l => f _ _ l.le, fun v => (h v).ext (by simp [m]) (by simp [w]), fun _ _ => (h _).ext (by simp [m]) (by simp [w])⟩,
    ⟨x, h, fun _ => m _ _ _, fun _ => w _ _ _⟩⟩

namespace Faces

variable {F} {X Y : Cube s ⥤ A} (h : F.Faces X)

abbrev map (G : A ⥤ B) [PreservesFiniteLimits G] : (F.map G).Faces (X ⋙ G) :=
  ⟨fun v => (h.fork v).map G, fun v => (h.universal v).map G, fun f c => (G.map_comp ..).symm.trans (G.congr_map (h.map_m f c)),
    fun f e => (G.map_comp ..).symm.trans (G.congr_map (h.map_w f e))⟩

theorem nonempty_iso (h : F.Faces X) (k : F.Faces Y) : Nonempty (X ≅ Y) := by
  choose f m w using fun v => (k.universal v).lift (h.fork v)
  choose g m' w' using fun v => (h.universal v).lift (k.fork v)
  exact ⟨NatIso.ofComponents (fun v => ⟨f v, g v, (h.universal v).ext (by simp [m, m']) (by simp [w, w']),
    (k.universal v).ext (by simp [m, m']) (by simp [w, w'])⟩) fun _ => (k.universal _).ext (by simp [m, map_m]) (by simp [w, map_w])⟩

abbrev top : X.obj .corner ⟶ F.M fun _ => true := (h.fork .corner).m ⟨_, by simp [Face.Has, Cube.corner]⟩

instance : IsIso h.top := by
  have a : IsEmpty (Arrows (.corner : Cube s)) := ⟨fun e => by simpa [Cube.corner] using e.side⟩
  have b (c : Corners (.corner : Cube s)) : (fun _ => true) = c.1 := funext fun _ => (c.2.eq rfl).symm
  obtain ⟨f, m, -⟩ := (h.universal .corner).lift ⟨fun c => eqToHom (congrArg F.M (b c)), isEmptyElim, isEmptyElim, isEmptyElim⟩
  refine ⟨f, (h.universal _).ext (fun c => ?_) isEmptyElim, m ⟨fun _ => true, _⟩⟩
  have := b c
  obtain ⟨c, _⟩ := c
  obtain rfl : _ = c := this
  simp [m]

end Faces

variable [Abelian A] {F} {X : Cube s ⥤ A} {x : F.Fork v T}

attribute [local instance] Abelian.hasFiniteBiproducts

theorem Fork.Universal.exists_isFace (h : x.Universal) {N : Type} {J : Corner s → A} {g : ∀ c, Fin s → N → (F.J c ⟶ J c)} {φ : ∀ c d, J c ⟶ J d}
    (r : ∀ e, IsRelation (F.src e) (F.tgt e) (fun n => g _ e.dir n ≫ φ e.src e.tgt) (g _ e.dir)) :
    ∃ e, IsFace (fun c i n => F.jet c ≫ g c i n) φ v.side e ∧ ∀ c : Corners v, e c = x.m c := by
  classical
  refine ⟨fun c => if m : Face.Has v.side c then x.m ⟨c, m⟩ else 0, ⟨fun i c d e a b n => ?_, fun f z => ?_, fun {U} y o => ?_⟩, fun c => dite_eq_left c.2⟩
  · let l : Arrows v := ⟨⟨i, c, d, e⟩, a, b⟩
    have := x.w l ≫= (r l).eq n
    rw [reassoc_of% x.src, reassoc_of% x.tgt] at this
    simpa [a, b] using this
  · replace z (c : Corners v) : f ≫ x.m c = 0 := by simpa [c.2] using z c c.2
    refine h.ext (by simp [z]) fun e => zero_comp (f := x.w e) ▸ (r e).ext _ ?_ ?_ <;> simp [x.src, x.tgt, reassoc_of% z]
  · choose w a b using fun e : Arrows v => (r e).lift (y _ ≫ F.jet _) (y _ ≫ F.jet _) (by simpa using o _ _ _ e.1.isEdge e.2.1 e.2.2)
    obtain ⟨f, m, -⟩ := h.lift ⟨fun c => y c, w, a, b⟩
    exact ⟨f, fun c a => by simp [a, m]⟩

theorem Faces.isoError_le [SemiLength A] (h : F.Faces X) {N : Type} {J : Corner s → A} {g : ∀ c, Fin s → N → (F.J c ⟶ J c)} {φ : ∀ c d, J c ⟶ J d}
    (r : ∀ e, IsRelation (F.src e) (F.tgt e) (fun n => g _ e.dir n ≫ φ e.src e.tgt) (g _ e.dir)) {i η}
    (a : Accurate (fun c i n => F.jet c ≫ g c i n) φ i η) (f : u ⟶ v) (t : Cube.Step i u v) : isoError (X.map f) ≤ η := by
  obtain ⟨e, b, m⟩ := (h.universal u).exists_isFace r
  obtain ⟨e', b', m'⟩ := (h.universal v).exists_isFace r
  obtain ⟨σ, q⟩ := t.update
  refine a u.side t.zero (fun l n => by simp [t.later l n]) σ e e' _ b (q ▸ b') fun c n => ?_
  rw [m' ⟨c, q ▸ n⟩, h.map_m, ← m]

end Frame

end

end RamanujanBound.Average
