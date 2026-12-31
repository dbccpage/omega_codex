import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.MapsToTwists
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LargestQuotient
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NarrowObjects
import Gln.GaussianModel.SteinbergForms.Lifting.Basic.AbelianCategory

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive Levels

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {C : Type*} [Category* C] [Abelian C] {J : Type} {A : Levels J r} {α β γ : J} {a b d k : ℕ} {f g : A.B} {N N' : A.Mod C}

namespace Levels

abbrev net (N : A.Mod C) (γ : J) (a : ℕ) (i : Fin r) : N.obj (γ, a) ⟶ N.obj (γ, a + 1) := N.act _ _ (A.x i)

def Generated (N : A.Mod C) : Prop := ∀ γ a, Spans (net N γ a)

theorem net_act (m : f ∈ A.sec α γ d) (e : a + d = b) (i) : net N α a i ≫ N.act _ (γ, b + 1) f = N.act _ (γ, b) f ≫ net N γ b i := by
  rw [← N.act_mul (mem_hom m) (mem_hom (A.x_mem α i)), ← N.act_mul (mem_hom (A.x_mem γ i)) (mem_hom m), A.x_comm]

theorem net_app (u : N ⟶ N') (γ a i) : net N γ a i ≫ u.app _ = u.app _ ≫ net N' γ a i := u.comm (mem_hom (A.x_mem γ i))

theorem act_rel {β'} {ι : Type} [Fintype ι] {f' g' : ι → A.B} (p : f ∈ A.sec β γ 1) (q : g ∈ A.sec α β 1) (p' : ∀ k, f' k ∈ A.sec β' γ 1)
    (q' : ∀ k, g' k ∈ A.sec α β' 1) (e : f * g = ∑ k, f' k * g' k) : N.act (α, a) (β, a + 1) g ≫ N.act _ (γ, a + 1 + 1) f =
      ∑ k, N.act (α, a) (β', a + 1) (g' k) ≫ N.act _ _ (f' k) := by
  rw [← N.act_mul (mem_hom p) (mem_hom q), e, N.act_sum _ fun k => mem_hom (A.mul_mem (p' k) (q' k))]
  exact Finset.sum_congr rfl fun k _ => N.act_mul (mem_hom (p' k)) (mem_hom (q' k))

end Levels

namespace Sector.Line

variable [SemiLength C] {S : Sector D r} {K : ℝ} {L : S.Line C K} {Z : D}

theorem Next.of_square {V V' W W' : C} {m : Fin r → (V ⟶ V')} {m' : Fin r → (W ⟶ W')} {u u'} {φ : _ ⟶ Z} {ψ} (n : L.Next m' φ ψ)
    (e : ∀ i, m i ≫ u' = u ≫ m' i) : L.Next m (L.O.map u ≫ φ) (L.O.map u' ≫ ψ) := fun i => by rw [← Functor.map_comp_assoc, e]; simp [n i]

theorem Long.act {φ : _ ⟶ Z} (h : L.Long (net N γ) k b φ) (m : f ∈ A.sec α γ d) (e : a + d = b) :
    L.Long (net N α) k a (L.O.map (N.act (α, a) (γ, b) f) ≫ φ) := by
  induction k generalizing a b Z with
  | zero => trivial
  | succ k i => obtain ⟨ψ, n, h⟩ := h; exact ⟨_, n.of_square (net_act m e), i h (by omega)⟩

variable (L) (l : ℕ)

def IsMap (N : A.Mod C) (E : S.Obj A) (p : ∀ γ, L.O.obj (N.obj (γ, l)) ⟶ E.obj γ) : Prop :=
  ∀ γ, ∃ ψ, L.Next (net N γ l) (p γ) ψ ∧ L.Long (net N γ) 1 (l + 1) ψ ∧ ∀ α, ∀ f ∈ A.sec α γ 1, L.O.map (N.act (α, l) _ f) ≫ ψ = p α ≫ E.up α γ f

private theorem two {ψ : _ ⟶ Z} {χ} (n : L.Next (net N γ (l + 1)) ψ χ) (p : f ∈ A.sec β γ 1) (q : g ∈ A.sec α β 1) :
    ∃ t : Fin r → A.B, (∀ i, t i ∈ A.sec α γ 1) ∧
      L.O.map (N.act (α, l) (β, l + 1) g) ≫ L.O.map (N.act _ _ f) ≫ χ = ∑ i, (L.O.map (N.act _ _ (t i)) ≫ ψ) ≫ S.x i _ :=
  (A.generates one_pos _ (A.mul_mem p q)).imp fun t h => ⟨h.1, by
    rw [← Functor.map_comp_assoc, act_rel p q (A.x_mem γ) h.1 h.2]; simp [sum_comp, n _]⟩

def problem (h : Generated N) : S.Problem (fun γ => L.O.obj (N.obj (γ, l))) (-(1 / 10)) (1 / 10) where
  H γ _ φ := ∃ ψ, L.Next (net N γ l) φ ψ ∧ L.Long (net N γ) 1 (l + 1) ψ ∧
    ∀ α, ∀ f ∈ A.sec α γ 1, L.Long (net N α) 2 l (L.O.map (N.act (α, l) _ f) ≫ ψ)
  auxiliary_term α γ _ φ χ := ∃ ψ, L.Next (net N γ l) φ ψ ∧ ∃ f ∈ A.sec α γ 1, χ = L.O.map (N.act (α, l) _ f) ≫ ψ
  le := by norm_num
  child_comp := by rintro _ _ _ _ _ _ u ⟨ψ, n, f, m, rfl⟩; exact ⟨_, n.comp u, f, m, by simp⟩
  stable := by
    rintro β γ _ _ _ z ⟨ψ, n, ⟨χ, n', -⟩, k⟩ ⟨_, e, f, m, rfl⟩
    obtain rfl := n.unique e (h _ _) z
    obtain ⟨_, e, o⟩ := k β f m
    obtain rfl := (n'.of_square (net_act m rfl)).unique e (h _ _) (S.turns.above z)
    exact ⟨_, e, o, fun α g q => have ⟨t, i, e⟩ := two L l n' m q; e ▸ .sum fun j => (k α _ (i j)).comp _⟩
  once := by
    rintro α β γ _ _ _ _ _ ρ z ⟨ψ, n, ⟨χ, n', -⟩, -⟩ ⟨_, e, f, m, rfl⟩ ⟨_, e', g, q, rfl⟩ k
    obtain rfl := n.unique e (h _ _) z
    obtain rfl := (n'.of_square (net_act m rfl)).unique e' (h _ _) (S.turns.above z)
    obtain ⟨t, i, e⟩ := two L l n' m q
    simp [e, comp_sum, reassoc_of% k _ ⟨ψ, n, _, i _, rfl⟩]
  closed γ := (closed_next (θ := -1) (t := 1 / 20) (h γ l) (.and (closed_long (θ := -(3 / 2)) (h γ) 1 _).mono
    (.all fun α => .all fun _ => .all fun _ => ((closed_long (θ := -(3 / 2)) (h α) 2 l).comp _).mono))).mono
  closed_child {α _} γ ρ b := ((closed_next (θ := -1) (t := 1 / 10) (h γ l) (.and (.and (closed_long (L := L) (θ := -(3 / 2)) (h γ) 1 _).mono
    (.all fun α => .all fun f => .all fun _ : f ∈ A.sec α γ 1 => ((closed_long (L := L) (θ := -(3 / 2)) (h α) 2 l).comp (L.O.map (N.act _ _ f))).mono))
      (.all fun f => .all fun _ : f ∈ A.sec α γ 1 => (Closed.kills ρ b).comp (L.O.map (N.act _ _ f))))).congr fun _ _ z =>
        ⟨fun ⟨ψ, n, k, o⟩ => ⟨⟨ψ, n, k⟩, fun _ ⟨_, n', f, m, e⟩ => e ▸ n.unique n' (h _ _) z ▸ o f m⟩,
          fun ⟨⟨ψ, n, k⟩, o⟩ => ⟨ψ, n, k, fun f m => o _ ⟨ψ, n, f, m, rfl⟩⟩⟩).mono

structure Round (N : A.Mod C) where
  E : S.Obj A
  within : E.Within (-(1 / 10)) (1 / 10)
  p (γ : J) : L.O.obj (N.obj (γ, l)) ⟶ E.obj γ
  isMap : L.IsMap l N E p
  fibre (γ : J) : ∃ (F : D) (j : F ⟶ _), IsTri j (p γ) ∧ S.σ.below (1 / 10) F
  universal {F : S.Obj A} {t : ℝ} {q} : F.Within (-(1 / 10)) t → L.IsMap l N F q → ∀ γ, ∃ u, p γ ≫ u = q γ
  high {γ : J} {Z : D} {φ : _ ⟶ Z} : S.σ.above (-(9 / 100)) Z → L.Long (net N γ) 3 l φ → ∃ u, p γ ≫ u = φ

variable [IsTriangulated D]

theorem nonempty_round (h : Generated N) : Nonempty (L.Round l N) := by
  obtain ⟨X⟩ := (L.problem l h).nonempty_hull
  have high γ := (X.safe γ).1
  have fits : S.Fits X.K X.Q := .of X.below high
  choose ψ n o _ using fun γ => (X.safe γ).2.1
  choose! up eu using fun α γ f m => (X.safe γ).2.2 α _ ⟨_, n γ, f, m, rfl⟩
  have e {α β f} (i) (m : f ∈ A.sec α β 0) : L.O.map (N.act (α, l) _ f) ≫ X.p β ≫ S.x i _ = X.p α ≫ up α β (A.x i * f) := by
    rw [eu _ _ _ (A.mul_mem (A.x_mem β i) m), N.act_mul (b := (β, l)) (mem_hom (A.x_mem β i)) (mem_hom m)]; simp [n β i]
  choose! act ea using fun α β f (m : f ∈ A.sec α β 0) => (X.tri α).desc (L.O.map (N.act _ _ f) ≫ X.p β)
    (fits.ext Fits.near₀ fun i => by simp [e i m, (X.tri α).zero_assoc])
  have low γ : S.σ.below (1 / 10) (X.Q γ) := (X.tri γ).isExt.below₃ (X.below γ) (L.between _).2.mono
  refine ⟨⟨X.Q, .of low high, act, up, fun γ i => fits.right (X.tri γ) Fits.near₁ ((eu _ _ _ (A.x_mem γ i)).trans (n γ i)),
    fun i m => fits.right (X.tri _) Fits.near₁ (by rw [reassoc_of% ea _ _ _ m, e i m]),
    fun {α _ _ γ} _ _ _ _ _ _ p q p' q' e => fits.right (X.tri _) Fits.near₂ ?_⟩, ⟨high, low⟩, X.p,
    fun γ => ⟨_, n γ, o γ, fun α f m => (eu α γ f m).symm⟩, fun γ => ⟨_, _, X.tri γ, X.below γ⟩,
    fun w q γ => (X.tri γ).desc _ (X.universal (fun γ => ?_) γ), fun {γ Z φ} z k => (X.tri γ).desc _ (X.generated _ z.mono fun Z' φ' e z' w => ?_)⟩
  · obtain ⟨χ, n', -⟩ := o γ
    have two {β f g} (p : f ∈ A.sec β γ 1) (q : g ∈ A.sec α β 1) :
        X.p α ≫ up α β g ≫ S.τ.map (up β γ f) = L.O.map (N.act _ (β, l + 1) g ≫ N.act _ _ f) ≫ χ := by
      rw [reassoc_of% eu _ _ _ q, ((n β).comp (up β γ f)).unique (eu _ _ _ p ▸ n'.of_square (net_act p rfl)) (h _ _) (S.turns.above (high γ))]; simp
    simp only [comp_sum, two, p, q, p', q', act_rel p q p' q' e, Functor.map_sum, sum_comp]
  · obtain ⟨ψ, n, o, e⟩ := q γ
    refine ⟨w.1 γ, ⟨ψ, n, o, fun α f m => e α f m ▸ Long.comp (k := 2) ((q α).imp fun _ h => ⟨h.1, h.2.1⟩) _⟩, ?_⟩
    rintro α _ ⟨_, n', f, m, rfl⟩
    exact ⟨_, n.unique n' (h _ _) (w.1 γ) ▸ (e α f m).symm⟩
  · refine (L.problem l h).closed γ _ _ z'.mono fun _ ρ _ m => ?_
    obtain ⟨v, rfl⟩ := (X.tri γ).lift ρ (m _ _ (high γ).mono (X.safe γ).2.1)
    simpa [w] using m _ φ z.mono (k.imp fun _ k => ⟨k.1, k.2.pred, fun _ _ m => k.2.act m rfl⟩) =≫ e

variable {L l} {E F : S.Obj A} {p : ∀ γ, L.O.obj (N.obj (γ, l)) ⟶ E.obj γ}

omit [IsTriangulated D] in
theorem IsMap.comp (h : L.IsMap l N E p) (u : N' ⟶ N) : L.IsMap l N' E fun γ => L.O.map (u.app _) ≫ p γ := fun γ =>
  have ⟨_, n, ⟨_, n', _⟩, e⟩ := h γ
  ⟨_, n.of_square (net_app u γ l), ⟨_, n'.of_square (net_app u γ _), trivial⟩, fun α f m => by
    rw [← Functor.map_comp_assoc, u.comm (mem_hom m)]; simp [e α f m]⟩

@[reassoc] theorem IsMap.act {t} (h : L.IsMap l N E p) (w : E.Within (-(1 / 10)) t) (m : f ∈ A.sec α β 0) :
    p α ≫ E.act α β f = L.O.map (N.act _ _ f) ≫ p β := S.ext (L.between _).2 (w.1 β) fun i => by
  obtain ⟨ψ, n, -, e⟩ := h β
  rw [Category.assoc, E.act_x i m, ← e _ _ (A.mul_mem (A.x_mem β i) m), N.act_mul (b := (β, l)) (mem_hom (A.x_mem β i)) (mem_hom m)]; simp [n i]

namespace Round

variable (R : L.Round l N)

omit [IsTriangulated D] in
theorem ext {θ} (z : S.σ.above θ Z) {u v : _ ⟶ Z} (e : R.p γ ≫ u = R.p γ ≫ v) (le : -3 ≤ θ := by angles) : u = v :=
  have ⟨_, _, t, b⟩ := R.fibre γ; t.cancel_right ((b.shift (θ := θ) 1).perp z) e

theorem exists_map (h : Generated N) (R' : L.Round l N') (u : N ⟶ N') : ∃ v : R.E ⟶ R'.E, ∀ γ, R.p γ ≫ v.app γ = L.O.map (u.app _) ≫ R'.p γ := by
  choose v e using R.universal R'.within (R'.isMap.comp u)
  refine ⟨⟨v, fun m => R.ext (R'.within.1 _) ?_, fun {α β f} m => R.ext (S.turns.above (R'.within.1 _)) ?_⟩, e⟩
  · rw [R.isMap.act_assoc R.within m, e, ← (R'.isMap.comp u).act R'.within m]; simp [reassoc_of% e]
  · obtain ⟨ψ, n, -, k⟩ := R.isMap β
    obtain ⟨_, n', -, k'⟩ := R'.isMap.comp u β
    obtain rfl := (n.comp (v β)).unique (by rw [e]; exact n') (h _ _) (R'.within.1 β)
    rw [← reassoc_of% k α f m, k' α f m]; simp [reassoc_of% e]

end Round
end Sector.Line
end SteinbergForms.Lifting
