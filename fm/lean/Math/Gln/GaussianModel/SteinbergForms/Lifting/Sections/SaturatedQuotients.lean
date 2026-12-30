import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NarrowObjects
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LargestQuotient

noncomputable section

namespace SteinbergForms.Lifting.Sector
open CategoryTheory Limits RamanujanBound Slicing Preadditive Real

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {J : Type} {S : Sector D r} {A : Levels J r} {a b s t θ : ℝ}

section
variable {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}

variable (S) in
def Onto (θ : ℝ) (f : X ⟶ Y) : Prop := ∀ Z (ψ : Y ⟶ Z), S.σ.above θ Z → f ≫ ψ = 0 → ψ = 0

theorem Onto.cone (h : S.Onto θ f) (c : IsTri f g) (x : S.σ.below (θ + π) X) : S.σ.below θ Z := S.σ.below_iff.2 fun _ z ψ =>
  c.cancel_right ((x.shift (θ := θ) 1).perp z) (by simpa using h _ (g ≫ ψ) z (by simp [c.zero_assoc]))

theorem Onto.fibre (h : S.Onto θ g) (c : IsTri f g) (y : S.σ.below (θ + π) Y) : S.σ.below (θ + π) X :=
  c.rot.elim fun _ c => (h.cone c y).of_shift

theorem above_of_injective (c : IsTri f g) (y : S.σ.above θ Y) (h : ∀ W (ρ : W ⟶ X), S.σ.below (θ + π) W → ρ ≫ f = 0 → ρ = 0) : S.σ.above θ Z :=
  c.inv.elim fun e c => above.of_shift (n := -1) (a := θ + π) <| S.σ.above_iff.2 fun _ w ρ =>
    c.cancel_left (w.perp (y.shift (θ := θ + π) (-1))) (by simpa using h _ (ρ ≫ e) w (by simp [c.zero]))

end

namespace Obj

variable [IsTriangulated D] {B C E F K P Q X : S.Obj A}

omit [IsTriangulated D] in
theorem IsShort.within {j : K ⟶ E} {p : E ⟶ Q} (c : IsShort j p) (k : K.Within s t) (q : Q.Within s t) : E.Within s t :=
  ⟨fun γ => (c γ).isExt.above₂ (k.1 γ) (q.1 γ), fun γ => (c γ).isExt.below₂ (k.2 γ) (q.2 γ)⟩

theorem exists_fibre (u : E ⟶ F) (f : F.Within s b) (h : ∀ γ K (j : K ⟶ _), IsTri j (u.app γ) → S.σ.Between s t K) (l : t ≤ s + 3 := by angles) :
    ∃ (K : S.Obj A) (j : K ⟶ E), IsShort j u ∧ K.Within s t := by
  choose K j c using fun γ => IsTri.cocone (u.app γ)
  have k γ := h γ _ _ (c γ)
  obtain ⟨K, j, c⟩ := E.exists_sub (P := fun _ j => ∀ γ, IsTri (j γ) (u.app γ)) c (.of (k · |>.2) f.1)
    (fun m => by simp [u.up m, (c _).zero_assoc]) (.of (k · |>.2) (k · |>.1)) c
  exact ⟨K, j, c, fun γ => (h γ _ _ (c γ)).1, fun γ => (h γ _ _ (c γ)).2⟩

theorem exists_cone (u : K ⟶ E) (f : K.Within a t) (h : ∀ γ Q (p : _ ⟶ Q), IsTri (u.app γ) p → S.σ.Between s t Q) (l : t ≤ s + 3 := by angles) :
    ∃ (Q : S.Obj A) (p : E ⟶ Q), IsShort u p ∧ Q.Within s t := by
  choose Q p c using fun γ => IsTri.cone (u.app γ)
  have k γ := h γ _ _ (c γ)
  obtain ⟨Q, p, c⟩ := E.exists_quot (P := fun _ p => ∀ γ, IsTri (u.app γ) (p γ)) c (.of f.2 (k · |>.1))
    (fun m => by simp [← u.up_assoc m, ← Functor.map_comp, (c _).zero]) (.of (k · |>.2) (k · |>.1)) c
  exact ⟨Q, p, c, fun γ => (h γ _ _ (c γ)).1, fun γ => (h γ _ _ (c γ)).2⟩

namespace IsShort

variable {j : K ⟶ E} {p : E ⟶ Q} (c : IsShort j p) (k : K.Within s t) (q : Q.Within s t)
include c k q

theorem octahedral_isShort {i : B ⟶ Q} {v : Q ⟶ C} {x : X ⟶ E} (d : IsShort i v) (e : IsShort x (p ≫ v)) (hx : X.Within s t) (hc : C.Within s t)
    (l : t ≤ s + 3) : ∃ (f : K ⟶ X) (g : X ⟶ B), IsShort f g ∧ g ≫ i = x ≫ p := by
  choose f g o u w using fun γ => (c γ).octahedral_cocone (d γ) (e γ)
  obtain ⟨f, rfl⟩ := e.exists_left (k.fits hc) j u
  obtain ⟨g, rfl⟩ := d.exists_left (hx.fits hc) (x ≫ p) w
  exact ⟨f, g, o, hom_ext w⟩

theorem preimage {i : B ⟶ Q} {v : Q ⟶ C} (d : IsShort i v) (hb : B.Within s t) (hc : C.Within s t) (l : t ≤ s + 3 := by angles) :
    ∃ (X : S.Obj A) (x : X ⟶ E) (f : K ⟶ X) (g : X ⟶ B), IsShort x (p ≫ v) ∧ X.Within s t ∧ IsShort f g ∧ g ≫ i = x ≫ p := by
  obtain ⟨X, x, e, hx⟩ := exists_fibre (t := t) (p ≫ v) hc fun γ _ _ e =>
    have ⟨_, _, o, _⟩ := (c γ).octahedral_cocone (d γ) e; o.isExt.between ⟨k.1 γ, k.2 γ⟩ ⟨hb.1 γ, hb.2 γ⟩
  obtain ⟨f, g, h⟩ := c.octahedral_isShort k q d e hx hc l
  exact ⟨X, x, f, g, e, hx, h⟩

theorem nested {x : X ⟶ E} {v : E ⟶ C} (e : IsShort x v) (hx : X.Within s t) (hc : C.Within s t) (z : j ≫ v = 0) (l : t ≤ s + 3 := by angles) :
    ∃ (B : S.Obj A) (f : K ⟶ X) (g : X ⟶ B) (i : B ⟶ Q) (w : Q ⟶ C), IsShort f g ∧ IsShort i w ∧ B.Within s t := by
  obtain ⟨w, rfl⟩ := c.desc (k.fits hc) v z
  obtain ⟨B, i, d, hb⟩ := exists_fibre (t := t) w hc fun γ _ _ d =>
    have ⟨_, _, o, _⟩ := (c γ).octahedral_cocone d (e γ); ⟨d.isExt.above₁ (q.1 γ) (hc.1 γ), o.isExt.below₃ (k.2 γ) (hx.2 γ)⟩
  obtain ⟨f, g, h, -⟩ := c.octahedral_isShort k q d e hx hc l
  exact ⟨B, f, g, i, w, h, d, hb⟩

theorem trans {x : E ⟶ X} {v : X ⟶ C} (d : IsShort x v) (hc : C.Within s t) (l : t ≤ s + 3 := by angles) :
    ∃ (W : S.Obj A) (w : X ⟶ W) (f : Q ⟶ W) (g : W ⟶ C), IsShort (j ≫ x) w ∧ W.Within s t ∧ IsShort f g := by
  obtain ⟨W, w, e, hw⟩ := exists_cone (s := s) (j ≫ x) k fun γ _ _ e =>
    have ⟨_, _, o, _⟩ := (c γ).exists_octahedron (d γ) e; o.isExt.between ⟨q.1 γ, q.2 γ⟩ ⟨hc.1 γ, hc.2 γ⟩
  choose f g o u y using fun γ => (c γ).exists_octahedron (d γ) (e γ)
  obtain ⟨f, rfl⟩ := c.exists_right (k.fits hw) (x ≫ w) u
  obtain ⟨g, rfl⟩ := e.exists_right (k.fits hc) v y
  exact ⟨W, w, f, g, e, hw, o⟩

end IsShort

omit [IsTriangulated D] in
theorem _root_.SteinbergForms.Lifting.Sector.closed_twist {X Y : D} (h : S.σ.below t X) (q : X ⟶ S.τ.obj Y) :
    Closed S.σ θ (t + 1 / 100) fun _ φ => q ≫ S.τ.map φ = 0 :=
  have ⟨_, _, ρ, b, e⟩ := S.exists_untwist h q; (Closed.kills ρ b).congr fun _ φ _ => e φ

structure Quot (E : S.Obj A) (H : ∀ γ Z, (E.obj γ ⟶ Z) → Prop) (s t : ℝ) where
  (K Q : S.Obj A)
  j : K ⟶ E
  p : E ⟶ Q
  short : IsShort j p
  left : K.Within s t
  right : Q.Within s t
  obeys (γ : J) : H γ _ (p.app γ)
  universal {F : S.Obj A} {b : ℝ} (v : E ⟶ F) : F.Within s b → (∀ γ, H γ _ (v.app γ)) → j ≫ v = 0
  generated {γ Z} (ψ : K.obj γ ⟶ Z) : S.σ.above (s + 1 / 100) Z → (∀ Z' φ e, S.σ.above s Z' → j.app γ ≫ φ = ψ ≫ e → H γ Z' φ) → ψ = 0

omit [IsTriangulated D] in
theorem once (E : S.Obj A) {α β γ f g} {X Z : D} {φ : E.obj γ ⟶ Z} (ρ : X ⟶ E.obj α) (m : f ∈ A.sec β γ 1) (n : g ∈ A.sec α β 1)
    (h : ∀ f ∈ A.sec α γ 1, ρ ≫ E.up α γ f ≫ S.τ.map φ = 0) : ρ ≫ E.up α β g ≫ S.τ.map (E.up β γ f ≫ S.τ.map φ) = 0 := by
  obtain ⟨t, k, e⟩ := E.up_up m n
  simp [reassoc_of% e, sum_comp, comp_sum, ← S.comp_x, reassoc_of% h _ (k _)]

theorem nonempty_quot (e : E.Within s t) {H : ∀ γ Z, (E.obj γ ⟶ Z) → Prop} (closed : ∀ γ, Closed S.σ (s - 1 / 100) t (H γ))
    (stable : ∀ {α γ Z φ f}, H γ Z φ → f ∈ A.sec α γ 1 → H α _ (E.up α γ f ≫ S.τ.map φ)) (l : s + 1 / 100 ≤ t := by angles)
    (l' : t ≤ s + 9 / 4 := by angles) : Nonempty (E.Quot H s t) := by
  let P : S.Problem E.obj s t :=
    { H, closed
      auxiliary_term α γ _ φ ψ := ∃ f ∈ A.sec α γ 1, ψ = E.up α γ f ≫ S.τ.map φ
      le := ⟨l, l'⟩
      child_comp := by rintro _ _ _ _ _ _ u ⟨f, m, rfl⟩; exact ⟨f, m, by simp⟩
      stable := by rintro _ _ _ _ _ - h ⟨f, m, rfl⟩; exact stable h m
      once := by rintro _ _ _ _ _ _ _ _ ρ - - ⟨f, m, rfl⟩ ⟨g, n, rfl⟩ h; exact E.once ρ m n fun f m => h _ ⟨f, m, rfl⟩
      closed_child {α _} γ ρ b := ((closed γ).mono.and (.all fun f => .all fun _ : f ∈ A.sec α γ 1 =>
        (S.closed_twist (θ := s - 1 / 100) b (ρ ≫ E.up α γ f)).mono)).congr fun _ _ _ => and_congr_right fun _ =>
          ⟨fun h _ ⟨f, m, e⟩ => by simpa [e] using h f m, fun h f m => by simpa using h _ ⟨f, m, rfl⟩⟩ }
  obtain ⟨X⟩ := P.nonempty_hull
  have high γ := (X.safe γ).1
  have low γ : S.σ.below t (X.Q γ) := (X.tri γ).isExt.below₃ (X.below γ) (e.2 γ)
  obtain ⟨Q, p, q, h, u⟩ := E.exists_quot (P := fun Q p => (∀ γ, S.σ.Between s t (Q γ)) ∧ (∀ γ, H γ _ (p γ)) ∧ ∀ γ, IsTri (X.j γ) (p γ)) X.tri
    (.of X.below high) (fun m => ((X.safe _).2.2 _ _ ⟨_, m, rfl⟩).elim fun _ e => by rw [← e, (X.tri _).zero_assoc, zero_comp]) (.of low high)
    ⟨fun γ => ⟨high γ, low γ⟩, fun γ => (X.safe γ).2.1, X.tri⟩
  have top γ : S.σ.above s (X.K γ) := (X.tri γ).isExt.above₁ (e.1 γ) (high γ)
  obtain ⟨K, j, w⟩ := E.exists_sub (P := fun K j => ∃ Y : P.Hull, (⟨K, j⟩ : Σ K : J → D, ∀ γ, K γ ⟶ E.obj γ) = ⟨Y.K, Y.j⟩ ∧ ∀ γ, IsTri (j γ) (p.app γ)) u
    (.of X.below (q · |>.1)) (fun m => by simp [p.up m, (u _).zero_assoc]) (.of X.below top) ⟨X, rfl, u⟩
  obtain ⟨⟨_, _, _, _, _, b, _, uni, _, gen⟩, ⟨⟩, c⟩ := w
  exact ⟨K, Q, j, p, c, ⟨fun γ => (c γ).isExt.above₁ (e.1 γ) (q γ).1, b⟩, ⟨(q · |>.1), (q · |>.2)⟩, h,
    fun v f k => hom_ext (uni fun γ => ⟨f.1 γ, k γ, fun _ _ ⟨_, m, e⟩ => ⟨_, (e.trans (v.up m)).symm⟩⟩), gen⟩

abbrev Coker (u : P ⟶ E) (s t : ℝ) := E.Quot (fun γ _ φ => u.app γ ≫ φ = 0) s t

theorem nonempty_coker (u : P ⟶ E) (h : P.Within a t) (e : E.Within s t) (l : s + 1 / 100 ≤ t := by angles) (l' : t ≤ s + 9 / 4 := by angles) :
    Nonempty (Coker u s t) :=
  nonempty_quot e (fun γ => .kills _ (h.2 γ)) fun z m => by simp [← u.up_assoc m, ← Functor.map_comp, z]

namespace Coker

variable {u : P ⟶ E} (X : Coker u s t)
omit [IsTriangulated D]

@[reassoc] theorem zero : u ≫ X.p = 0 := hom_ext X.obeys

theorem kills (v : E ⟶ F) (f : F.Within s b) (z : u ≫ v = 0) : X.j ≫ v = 0 := X.universal v f fun γ => congr(($z).app γ)

theorem exists_onto (h : P.Within a t) (l : t ≤ s + 3 := by angles) : ∃ w : P ⟶ X.K, w ≫ X.j = u ∧ ∀ γ, S.Onto (s + 1 / 100) (w.app γ) :=
  (X.short.lift (h.fits X.right) u (zero X)).imp fun w e => ⟨e, fun γ _ ψ z k => X.generated ψ z fun _ _ _ _ c => by
    simp [← congr(($e).app γ), c, reassoc_of% k]⟩

end Coker
end Obj
end SteinbergForms.Lifting.Sector
