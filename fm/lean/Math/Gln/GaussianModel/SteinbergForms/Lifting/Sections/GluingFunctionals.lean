import Gln.GaussianModel.SteinbergForms.Lifting.Sections.Devissage

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Sector Obj Real

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {J : Type} {S : Sector D r} {A : Levels J r} {s t : ℝ}

variable (A) in
structure Levels.Sides where
  ϖ : A.scalars
  I : Bool → J → J → Set A.B
  mem {p α β a} : a ∈ I p α β → a ∈ A.sec α β 0
  cover {α β γ δ a g b} : a ∈ I true α β → g ∈ A.sec β γ 1 → b ∈ I false γ δ → ∃ f ∈ A.sec α δ 1, b * (g * a) = f * ϖ

namespace Levels.Sides

variable (Y : A.Sides) {E K Q E' E'' : S.Obj A} {p : Bool}

def On (p : Bool) (E : S.Obj A) : Prop := ∀ ⦃α β a⦄, a ∈ Y.I p α β → E.act α β a = 0

structure Null (b : S.Obj A → ℝ) : Prop where
  add {K E Q : S.Obj A} {j : K ⟶ E} {q : E ⟶ Q} : IsShort j q → b E = b K + b Q
  zero {E : S.Obj A} : Y.On true E → Y.On false E → b E = 0

abbrev Piece (E : S.Obj A) (s t : ℝ) :=
  E.Quot (fun γ _ φ => ∀ α β a g, a ∈ Y.I true α β → g ∈ A.sec β γ 1 → (E.act α β a ≫ E.up β γ g) ≫ S.τ.map φ = 0) (s - 1 / 5) (t + 1 / 100)

variable {Y}

theorem On.left {j : K ⟶ E} {q : E ⟶ Q} (h : Y.On p E) (c : IsShort j q) (f : S.Fits K.obj Q.obj) : Y.On p K :=
  fun _ _ _ m => f.left (c _) Fits.near₀ (by simp [j.act (Y.mem m), h m])

theorem On.right {j : K ⟶ E} {q : E ⟶ Q} (h : Y.On p E) (c : IsShort j q) (f : S.Fits K.obj Q.obj) : Y.On p Q :=
  fun _ _ _ m => f.right (c _) Fits.near₀ (by simp [← q.act (Y.mem m), h m])

variable [IsTriangulated D]

variable (Y) in
theorem nonempty_piece (w : E.Within s t) (l : s ≤ t) (l' : t ≤ s + 2) : Nonempty (Y.Piece E s t) :=
  nonempty_quot w.mono (fun _ => .all fun α => .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun _ => S.closed_twist (w.2 α) _)
    fun h m _ _ _ _ i n => by simpa using E.once _ m n fun f m => by simpa using h _ _ _ f i m

namespace Piece

variable (X : Y.Piece E s t)

omit [IsTriangulated D] in
theorem within (w : E.Within s t) : X.K.Within s (t + 1 / 100) := ⟨fun γ => (X.short γ).isExt.above₁ (w.1 γ) (X.right.1 γ), X.left.2⟩

variable (w : E.Within s t) (l : t ≤ s + 2)
include w l

theorem act_p {α β a} (m : a ∈ Y.I true α β) : E.act α β a ≫ X.p.app β = 0 :=
  (w.fits X.right).ext Fits.near₀ fun i => by simpa [E.up_x, S.comp_x i (X.p.app β)] using X.obeys β α β a _ m (A.x_mem β i)

theorem on_true : Y.On true X.Q :=
  fun _ _ _ m => (X.left.fits X.right).right (X.short _) Fits.near₀ (by simp [← X.p.act (Y.mem m), act_p X w l m])

theorem on_false (z : E.scalar Y.ϖ = 0) : Y.On false X.K := fun γ δ b n => (X.left.fits X.right).left (X.short _) Fits.near₀ <| by
  rw [X.j.act (Y.mem n), zero_comp]
  refine X.generated _ (w.1 δ).mono fun _ φ e _ c α β a g m k => ?_
  obtain ⟨v, ev⟩ := ((X.short γ).map S.τ).lift _ (X.obeys γ α β a g m k)
  obtain ⟨f, i, ef⟩ := Y.cover m k n
  rw [← ev, Category.assoc, ← S.τ.map_comp, c, S.τ.map_comp, S.τ.map_comp_assoc, reassoc_of% ev, reassoc_of% E.act_up k (Y.mem m),
    reassoc_of% E.up_act (Y.mem n) (A.mul_mem k (Y.mem m)), ef, ← E.act_up i (Y.ϖ.2.1 α), ← scalar_app, z]
  simp

theorem exists_map (X' : Y.Piece E' s t) (u : E' ⟶ E) : ∃ v, v ≫ X.j = X'.j ≫ u :=
  X.short.lift (X'.left.fits X.right) _ <| (Category.assoc ..).trans <| X'.universal _ X.right fun _ _ _ _ _ m k => by
    rw [Category.assoc, (u ≫ X.p).up k, (u ≫ X.p).act_assoc (Y.mem m), on_true X w l m]; simp

end Piece

variable {b : S.Obj A → ℝ} (h : Y.Null b) (l : s + 1 / 100 ≤ t) (l' : t ≤ s + 2)
include l l'

include h in
theorem Null.add_pieces {j : E' ⟶ E} {q : E ⟶ E''} (c : IsShort j q) (w' : E'.Within s t) (w'' : E''.Within s t) (z : E.scalar Y.ϖ = 0)
    (X' : Y.Piece E' s t) (X : Y.Piece E s t) (X'' : Y.Piece E'' s t) : b X.K = b X'.K + b X''.K := by
  have w := c.within w' w''
  obtain ⟨u, eu⟩ := X.exists_map w l' X' j
  obtain ⟨v, ev⟩ := X''.exists_map w'' l' X q
  obtain ⟨P⟩ := nonempty_coker u X'.left (X.within w)
  have fits := P.left.fits P.right
  obtain ⟨v, rfl⟩ := P.short.desc (P.left.fits X''.left) v <| P.kills v (X''.within w'') <|
    X''.short.left (X'.left.fits X''.right) (by simp [ev, reassoc_of% eu, c.zero])
  have eu' γ : u.app γ ≫ X.j.app γ = X'.j.app γ ≫ j.app γ := congr(($eu).app γ)
  have ev' γ : P.p.app γ ≫ v.app γ ≫ X''.j.app γ = X.j.app γ ≫ q.app γ := by simpa using congr(($ev).app γ)
  have off := X.on_false w l' z
  have right : b P.Q = b X''.K := by
    have onto γ : S.Onto (s - 1 / 5 + 1 / 100) (v.app γ) := fun _ ψ high k => X''.generated ψ high fun _ φ e high d α β a g m n =>
      (c α).cancel_right (((w'.2 α).shift (θ := s - 1) 1).perp (S.turns.above high)) <| by
        obtain ⟨y, ey⟩ := ((X.short γ).map S.τ).lift _ (X.obeys γ α β a g m n)
        rw [Category.assoc, ← q.act_assoc (Y.mem m), ← q.up_assoc n, ← reassoc_of% ey]
        simp [← Functor.map_comp, ← reassoc_of% ev', d, reassoc_of% k]
    obtain ⟨F, i, d, f⟩ := exists_fibre (t := s + 3) v (X''.within w'') fun γ _ _ d =>
      ⟨d.isExt.above₁ (P.right.1 γ) (X''.left.1 γ), ((onto γ).fibre d (P.right.2 γ).mono).mono⟩
    replace f := f.fits (X''.within w'')
    rw [h.add d, h.zero (fun α β a m => f.left (d β) Fits.near₀ ?_) ((off.right P.short fits).left d f), zero_add]
    obtain ⟨y, ey⟩ := (X.short β).lift _ (X.act_p w l' m)
    obtain ⟨y', ey'⟩ := (X'.short β).lift _ (X'.act_p w' l' m)
    have e₁ : j.app α ≫ y = y' ≫ u.app β := (w'.fits X.right).left (X.short β) Fits.near₀ (by simp [ey, eu', reassoc_of% ey', j.act (Y.mem m)])
    have e₂ : X.K.act α β a = X.j.app α ≫ y := (X.left.fits X.right).left (X.short β) Fits.near₀ (by simp [ey, X.j.act (Y.mem m)])
    obtain ⟨n, en⟩ := (c α).desc (y ≫ P.p.app β) (by simp [reassoc_of% e₁, P.obeys β])
    have e₃ : P.Q.act α β a = v.app α ≫ X''.j.app α ≫ n :=
      fits.right (P.short α) Fits.near₀ (by simp [reassoc_of% ev', en, ← P.p.act (Y.mem m), e₂])
    simp [i.act (Y.mem m), e₃, (d α).zero_assoc]
  have left : b P.K = b X'.K := by
    obtain ⟨y, hy, -⟩ := P.exists_onto X'.left
    obtain ⟨i, ei⟩ := c.lift (P.left.fits w'') (P.j ≫ X.j) (by simp [← ev, P.short.zero_assoc])
    have ei' γ : i.app γ ≫ j.app γ = P.j.app γ ≫ X.j.app γ := congr(($ei).app γ)
    have ey : y ≫ i = X'.j := c.left (X'.left.fits w'') (by simp [ei, reassoc_of% hy, eu])
    obtain ⟨B, g, d, f⟩ := exists_cone (s := s - 1 / 5) y X'.left fun γ _ _ d =>
      ⟨above_of_injective d (P.left.1 γ).mono fun _ ρ low k => (X'.short γ).cancel_left (low.perp ((X'.right.1 γ).shift (θ := s - 1 / 5 + π) (-1)))
        (by simp [← congr(($ey).app γ), reassoc_of% k]), d.isExt.below₃ (X'.left.2 γ) (P.left.2 γ)⟩
    replace f := X'.left.fits f
    rw [h.add d, h.zero (E := B) (fun α β a m => f.right (d α) Fits.near₀ ?_) ((off.left P.short fits).right d f), add_zero]
    obtain ⟨x, ex⟩ := (X'.short β).lift _ (X'.act_p w' l' m)
    have : P.K.act α β a = i.app α ≫ x ≫ y.app β := fits.left (P.short β) Fits.near₀ <| (P.left.fits X.right).left (X.short β) Fits.near₀ <| by
      simp only [← hy, comp_app, Category.assoc] at eu'
      simp [eu', reassoc_of% ex, j.act (Y.mem m), reassoc_of% ei', P.j.act_assoc (Y.mem m), X.j.act (Y.mem m)]
    simp [← g.act (Y.mem m), this, (d β).zero]
  rw [h.add P.short, left, right]

variable (Y) in
structure Glues (b a : S.Obj A → ℝ) (s t : ℝ) : Prop where
  adds : Adds a (Torsion Y.ϖ) s t
  eq {E : S.Obj A} {p} : E.Within s t → Torsion Y.ϖ E → Y.On p E → a E = if p then b E else 0

include h in
theorem Null.exists_glues : ∃ a, Y.Glues b a s t := by
  have : ∀ E : S.Obj A, ∃ a : ℝ, E.Within s t → ∃ X : Y.Piece E s t, a = b X.Q := fun E => by
    by_cases w : E.Within s t
    exacts [(Y.nonempty_piece w (by linarith) l').elim fun X => ⟨_, fun _ => ⟨X, rfl⟩⟩, ⟨0, (absurd · w)⟩]
  choose a X eq using this
  have sum E w : a E = b E - b (X E w).K := by rw [eq E w, h.add (X E w).short]; ring
  obtain ⟨x, adds, old⟩ := Adds.torsion (a := a) (e := Y.ϖ) l (by linarith) fun K E Q _ _ c k q z => by
    rw [sum K k, sum Q q, sum E (c.within k q), h.add_pieces l l' c k q z (X K k) _ (X Q q), h.add c]; ring
  refine ⟨x, adds, fun {E p} w tor => tor.induction l (by linarith) (P := fun E => Y.On p E → x E = if p then b E else 0)
    (fun E w z on => ?_) (fun K E Q _ _ c k q tor i j on => ?_) w⟩
  · have f := (X E w).left.fits (X E w).right
    rw [old E w z]; cases p
    · exact (eq E w).trans (h.zero ((X E w).on_true w l') (on.right (X E w).short f))
    · simp [sum E w, h.zero (on.left (X E w).short f) ((X E w).on_false w l' z)]
  · rw [adds c k q tor, i (on.left c (k.fits q)), j (on.right c (k.fits q)), h.add c]; split <;> simp

variable (Y) in
theorem nonneg {a : S.Obj A → ℝ} (adds : Adds a (Torsion Y.ϖ) (s - 1 / 5) (t + 1 / 100))
    (side : ∀ (E : S.Obj A) p, E.Within (s - 1 / 5) (t + 1 / 100) → Torsion Y.ϖ E → Y.On p E → 0 ≤ a E) (w : E.Within s t) (tor : Torsion Y.ϖ E) :
    0 ≤ a E := by
  refine tor.induction l (by linarith) (P := (0 ≤ a ·)) (fun E w z => ?_) (fun K E Q _ _ c k q tor i j => adds c k.mono q.mono tor ▸ add_nonneg i j) w
  obtain ⟨X⟩ := Y.nonempty_piece w (by linarith) l'
  have tor : Torsion Y.ϖ E := ⟨1, by simpa⟩
  have := X.short.torsion (X.left.fits X.right) tor
  rw [adds X.short X.left X.right tor]
  exact add_nonneg (side _ _ X.left this.1 (X.on_false w l' z)) (side _ _ X.right this.2 (X.on_true w l'))

end Levels.Sides
end SteinbergForms.Lifting
