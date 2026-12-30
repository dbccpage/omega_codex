import Gln.GaussianModel.SteinbergForms.Lifting.Sections.SaturatedQuotients

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {J : Type} {S : Sector D r} {A : Levels J r} {s t : ℝ}

variable (A) in
def Levels.scalars : Submonoid A.B where
  carrier := {e | (∀ γ, e ∈ A.sec γ γ 0) ∧ ∀ f, Commute e f}
  one_mem' := ⟨A.one_mem, .one_left⟩
  mul_mem' h k := ⟨fun γ => A.mul_mem (h.1 γ) (k.1 γ), fun f => (h.2 f).mul_left (k.2 f)⟩

namespace Sector.Obj

def Adds (a : S.Obj A → ℝ) (P : S.Obj A → Prop) (s t : ℝ) : Prop :=
  ∀ ⦃K E Q : S.Obj A⦄ ⦃j : K ⟶ E⦄ ⦃p : E ⟶ Q⦄, IsShort j p → K.Within s t → Q.Within s t → P E → a E = a K + a Q

variable [IsTriangulated D] {K E Q : S.Obj A} {j : K ⟶ E} {p : E ⟶ Q} {e : A.scalars}

@[simps] def scalar (E : S.Obj A) (e : A.scalars) : E ⟶ E where
  app γ := E.act γ γ e
  act m := by rw [← E.act_mul (e.2.1 _) m, ← E.act_mul m (e.2.1 _), e.2.2]
  up m := by rw [E.up_act (e.2.1 _) m, E.act_up m (e.2.1 _), e.2.2]

@[reassoc] theorem scalar_comp (u : E ⟶ Q) (e) : E.scalar e ≫ u = u ≫ Q.scalar e := hom_ext fun γ => u.act (e.2.1 γ)

theorem scalar_mul (E : S.Obj A) (e f) : E.scalar (e * f) = E.scalar f ≫ E.scalar e := hom_ext fun γ => E.act_mul (e.2.1 γ) (f.2.1 γ)

theorem IsShort.scalar_left (c : IsShort j p) (f : S.Fits K.obj Q.obj) : K.scalar e = 0 ↔ j ≫ E.scalar e = 0 :=
  ⟨fun h => by simp [← scalar_comp, h], fun h => c.left f (by simp [scalar_comp j, h])⟩

theorem IsShort.scalar_right (c : IsShort j p) (f : S.Fits K.obj Q.obj) : Q.scalar e = 0 ↔ E.scalar e ≫ p = 0 :=
  ⟨fun h => by simp [scalar_comp p, h], fun h => c.right f (by simp [← scalar_comp p, h])⟩

theorem IsShort.scalar (c : IsShort j p) (f : S.Fits K.obj Q.obj) (h : E.scalar e = 0) : K.scalar e = 0 ∧ Q.scalar e = 0 := by
  simp [c.scalar_left f, c.scalar_right f, h]

def Torsion (ϖ : A.scalars) (E : S.Obj A) : Prop := ∃ k : ℕ, E.scalar (ϖ ^ k) = 0

theorem IsShort.torsion (c : IsShort j p) (f : S.Fits K.obj Q.obj) : Torsion e E → Torsion e K ∧ Torsion e Q :=
  fun ⟨k, h⟩ => (c.scalar f h).imp (⟨k, ·⟩) (⟨k, ·⟩)

theorem scalar_pow {k n : ℕ} (h : E.scalar (e ^ k) = 0) (l : k ≤ n) : E.scalar (e ^ n) = 0 := by
  obtain ⟨_, rfl⟩ := exists_add_of_le l
  simp [pow_add, scalar_mul, h]

theorem Coker.halves (X : Coker (E.scalar e) s t) (w : E.Within s t) (h : E.scalar (e * e) = 0) (l : t ≤ s + 3 := by angles) :
    X.K.scalar e = 0 ∧ X.Q.scalar e = 0 :=
  ⟨(X.short.scalar_left (X.left.fits X.right)).2 (X.kills _ w (by rwa [← scalar_mul])), (X.short.scalar_right (X.left.fits X.right)).2 X.zero⟩

variable (l : s + 1 / 100 ≤ t) (l' : t ≤ s + 9 / 4)
include l l'

theorem Adds.double {a : S.Obj A → ℝ} (h : Adds a (·.scalar e = 0) s t) :
    ∃ b, Adds b (·.scalar (e * e) = 0) s t ∧ ∀ E : S.Obj A, E.Within s t → E.scalar e = 0 → b E = a E := by
  have : ∀ E : S.Obj A, ∃ b : ℝ, E.Within s t → ∃ X : Coker (E.scalar e) s t, b = a X.K + a X.Q := fun E => by
    by_cases w : E.Within s t
    exacts [(nonempty_coker (E.scalar e) w w).elim fun X => ⟨_, fun _ => ⟨X, rfl⟩⟩, ⟨0, (absurd · w)⟩]
  choose b X eq using this
  have first {K E Q : S.Obj A} {j : K ⟶ E} {p : E ⟶ Q} (c : IsShort j p) (k : K.Within s t) (q : Q.Within s t) (z : E.scalar (e * e) = 0)
      (zk : K.scalar e = 0) : b E = a K + b Q := by
    have w := c.within k q
    obtain ⟨T, x, f, g, d, ht, o, m⟩ := c.preimage k q (X Q q).short (X Q q).left (X Q q).right
    obtain ⟨v, ev⟩ := c.desc (k.fits w) (E.scalar e) ((c.scalar_left (k.fits q)).1 zk)
    have : (X Q q).j ≫ v = 0 := (X Q q).kills v w (c.right (k.fits w) (by rw [← scalar_comp_assoc, ev, ← scalar_mul, z, comp_zero]))
    have zt : T.scalar e = 0 := (d.scalar_left (ht.fits (X Q q).right)).2 (by simp [← ev, ← reassoc_of% m, this])
    obtain ⟨B, _, _, _, _, c₁, c₂, hb⟩ := (X E w).short.nested (X E w).left (X E w).right d ht (X Q q).right
      ((X E w).kills _ (X Q q).right (by rw [scalar_comp_assoc, (X Q q).zero, comp_zero]))
    linarith [eq E w, eq Q q, h o k (X Q q).left zt, h c₁ (X E w).left hb zt, h c₂ hb (X Q q).right ((X E w).halves w z).2]
  refine ⟨b, fun K E Q j p c k q z => ?_, fun E w z => (eq E w).trans (h (X E w).short (X E w).left (X E w).right z).symm⟩
  obtain ⟨W, _, _, _, c₁, w, c₂⟩ := (X K k).short.trans (X K k).left (X K k).right c q
  have y := (X K k).halves k (c.scalar (k.fits q) z).1
  rw [first c₁ (X K k).left w z y.1, first c₂ (X K k).right q (c₁.scalar ((X K k).left.fits w) z).2 y.2, eq K k, add_assoc]

theorem Adds.torsion {a : S.Obj A → ℝ} (h : Adds a (·.scalar e = 0) s t) :
    ∃ b, Adds b (Torsion e) s t ∧ ∀ E : S.Obj A, E.Within s t → E.scalar e = 0 → b E = a E := by
  choose! next add old using fun (k : ℕ) (a : S.Obj A → ℝ) => Adds.double (a := a) (e := e ^ 2 ^ k) l l'
  let b (k : ℕ) : S.Obj A → ℝ := k.rec a next
  have adds k : Adds (b k) (·.scalar (e ^ 2 ^ k) = 0) s t := by
    induction k with
    | zero => simpa [b] using h
    | succ k i => simpa only [pow_succ 2, mul_two, pow_add e] using add k _ i
  have : ∀ E : S.Obj A, ∃ x : ℝ, ∀ k, E.Within s t → E.scalar (e ^ 2 ^ k) = 0 → b k E = x := fun E => by
    by_cases h : E.Within s t ∧ ∃ k, E.scalar (e ^ 2 ^ k) = 0
    · have same {k n} (z : E.scalar (e ^ 2 ^ k) = 0) (le : k ≤ n) : b n E = b k E := by
        induction n, le using Nat.le_induction with
        | base => rfl
        | succ n le i => exact (old n _ (adds n) E h.1 (scalar_pow z (by gcongr))).trans i
      obtain ⟨n, y⟩ := h.2
      exact ⟨b n E, fun k _ z => (same z (le_max_left k n)).symm.trans (same y (le_max_right ..))⟩
    · exact ⟨0, fun k w z => absurd ⟨w, k, z⟩ h⟩
  choose x eq using this
  refine ⟨x, fun K E Q j p c k q ⟨n, z⟩ => ?_, fun E w z => (eq E 0 w (by simpa)).symm⟩
  replace z := scalar_pow z n.lt_two_pow_self.le
  have y := c.scalar (k.fits q) z
  rw [← eq E n (c.within k q) z, ← eq K n k y.1, ← eq Q n q y.2, adds n c k q z]

theorem Torsion.induction {P : S.Obj A → Prop} (base : ∀ E : S.Obj A, E.Within s t → E.scalar e = 0 → P E)
    (step : ∀ ⦃K E Q : S.Obj A⦄ ⦃j : K ⟶ E⦄ ⦃p : E ⟶ Q⦄, IsShort j p → K.Within s t → Q.Within s t → Torsion e E → P K → P Q → P E)
    (h : Torsion e E) (w : E.Within s t) : P E := by
  obtain ⟨n, z⟩ := h
  replace z := scalar_pow z n.lt_two_pow_self.le
  induction n generalizing E with
  | zero => exact base E w (by simpa using z)
  | succ n i =>
    obtain ⟨X⟩ := nonempty_coker (E.scalar (e ^ 2 ^ n)) w w
    have y := X.halves w (by simpa only [pow_succ 2, mul_two, pow_add e] using z)
    exact step X.short X.left X.right ⟨_, z⟩ (i X.left y.1) (i X.right y.2)

end Sector.Obj
end SteinbergForms.Lifting
