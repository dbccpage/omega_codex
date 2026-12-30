import Gln.GaussianModel.Ramanujan.Field.DeFinetti.OverField

noncomputable section
namespace RamanujanBound
open GaussianFoundations GaussianFoundations.Laurent Filter

variable {R K A : Type} [OpField R] [CommRing K] [Ring A]

abbrev algebraOfFixed (σ : K →+* R) (h : ∀ (g : Laurent.Sym) a, g • σ a = σ a) : Algebra K R :=
  σ.toAlgebra' fun a _ => (Laurent.Apart.of_fixed (h · a)).commute

structure Slots (R : Type) [OpField R] (E : A → K → Prop) (Test : A → ℝ → Prop) (r : ℕ) where
  N : Lin
  [ranked : Ranked N]
  ρ : R →+* Op N
  σ : K →+* Op N
  a : Fin r → A →+* Op N
  ρ_σ (y c) : Commute (ρ y) (σ c)
  ρ_a (y i x) : Commute (ρ y) (a i x)
  σ_a (c i x) : Commute (σ c) (a i x)
  a_a {i j} (x y) : i ≠ j → Commute (a i x) (a j y)
  scalar (i) {x c} : E x c → a i x = σ c
  indep {x : Fin r → A} {p : Fin r → ℝ} : (∀ i, Test (x i) (p i)) → 1 - rk (Finset.univ.sup fun i => (a i (x i)).range) ≤ ∏ i, (1 - p i)

namespace Slots

attribute [instance] ranked

inductive Symbol (K A : Type)
  | scalar (c : K)
  | slot (x : A) (s : Site)

instance {K A} : MulAction Laurent.Sym (Symbol K A) where
  smul g | .scalar c => .scalar c | .slot x s => .slot x (g s)
  one_smul x := by cases x <;> rfl
  mul_smul _ _ x := by cases x <;> rfl

@[simp] theorem smul_scalar {K A} (g : Laurent.Sym) (c) : g • (.scalar c : Symbol K A) = .scalar c := rfl
@[simp] theorem smul_slot {K A} (g : Laurent.Sym) (x s) : g • (.slot x s : Symbol K A) = .slot x (g s) := rfl

@[simp] def Symbol.supp {K A} : Symbol K A → Finset Site | .scalar _ => ∅ | .slot _ s => {s}

variable {E : A → K → Prop} {Test : A → ℝ → Prop} (Z : ∀ r, Slots R E Test r) (zero : Test 0 0)
  (prev : ∀ x p, Test x p → ∃ y, Test y (1 - p) ∧ x * y = 0)

@[simp] def op (I : Finset Site) : Symbol K A → Op (Z I.card).N
  | .scalar c => (Z _).σ c
  | .slot x s => if h : s ∈ I then (Z _).a (I.equivFin ⟨s, h⟩) x else 0

abbrev registers : Registers R (Symbol K A) atTop fun I : Finset Site => (Z I.card).N where
  supp := Symbol.supp
  supp_smul _ x := by cases x <;> simp
  smul_eq {_ x} := by cases x <;> simp
  ρ _ := (Z _).ρ
  op := op Z
  commute_ρ a x := .of_forall fun I => by cases x; exact ρ_σ ..; dsimp only [op]; split; exacts [ρ_a .., .zero_right _]
  commute {x y} d := .of_forall fun I => by
    cases x <;> cases y <;> dsimp only [op] <;> (try split_ifs) <;> try simp only [Commute.zero_left, Commute.zero_right]
    exacts [(Commute.all ..).map _, σ_a .., (σ_a ..).symm, a_a _ _ _ (by simpa using d)]
  Test y p := ∃ x s, y = .slot x s ∧ Test x p
  test_smul g _ _ := fun ⟨x, s, e, t⟩ => ⟨x, g s, by simp [e], t⟩
  exists_prev := by
    rintro _ p ⟨x, s, rfl, t⟩
    obtain ⟨y, u, e⟩ := prev x p t
    exact ⟨_, ⟨y, s, rfl, u⟩, le_rfl, fun g => .of_forall fun I => by simp only [smul_slot, op]; split <;> simp [← map_mul, e]⟩
  indep {s} t d ε pos := by
    filter_upwards [(eventually_all_finite s.finite_toSet).2 fun u _ => eventually_ge_atTop u.1.supp] with I m
    suffices ∃ (x : Fin I.card → A) (p : _ → ℝ), (∀ i, Test (x i) (p i)) ∧ (∀ i, (∀ u ∈ s, (I.equivFin.symm i).1 ∉ u.1.supp) → p i = 0) ∧
        (∀ i, ((Z _).a i (x i)).range ≤ listSup s fun u => (op Z I u.1).range) ∧ ∏ i, (1 - p i) = (s.map (1 - ·.2)).prod by
      obtain ⟨x, p, t, -, l, e⟩ := this
      linarith [(Z _).indep t, rk_mono (Finset.sup_le (s := .univ) fun i _ => l i)]
    induction d with
    | nil => exact ⟨0, 0, by simp [zero]⟩
    | @cons u s d _ h =>
      obtain ⟨x, p, t', z, l, e⟩ := h (fun v n => t v (.tail _ n)) fun v n => m v (.tail _ n)
      obtain ⟨u, q⟩ := u
      obtain ⟨y, a, rfl : u = _, k⟩ := t _ (.head _)
      have n : a ∈ I := by simpa using m _ (.head _)
      refine ⟨Function.update x (I.equivFin ⟨a, n⟩) y, Function.update p (I.equivFin ⟨a, n⟩) q, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
      iterate 3 (obtain rfl | w := eq_or_ne i (I.equivFin ⟨a, n⟩); simp [k, n]; simp only [Function.update_of_ne w]); rotate_left
      · rw [List.map_cons, List.prod_cons, ← e, Fintype.prod_eq_mul_prod_compl (I.equivFin ⟨a, n⟩), Fintype.prod_eq_mul_prod_compl (I.equivFin ⟨a, n⟩),
          z _ fun v m => by simpa using d v m]
        simp only [Function.update_self, sub_zero, one_mul]
        exact congrArg _ (Finset.prod_congr rfl (by simp +contextual))
      exacts [t' i, fun h => z i fun v m => h v (.tail _ m), (l i).trans le_sup_right]

include Z zero prev in
theorem exists_field (s : Site) : ∃ (R' : Type) (_ : OpField R') (_ : Algebra K R') (_ : R →ₒ R') (m : A →+* R'),
    (∀ x, Lies {s} (m x)) ∧ (∀ x c, E x c → m x = algebraMap K R' c) ∧ ∀ x p, Test x p → ‖m x‖ = p := by
  obtain ⟨R', _, j, B, sm, norm, rel⟩ := (registers Z zero prev).exists_field
  replace rel (v w) (h : ∀ (g : Laurent.Sym) I, g s ∈ I → _) := rel v w fun g => (eventually_ge_atTop {g s}).mono fun I m => h g I (by simpa using m)
  let c (a : K) : FreeRing (R ⊕ Symbol K A) := .of (.inr (.scalar a))
  let v (x : A) : FreeRing (R ⊕ Symbol K A) := .of (.inr (.slot x s))
  refine ⟨R', _, algebraOfFixed (.mk' ⟨⟨fun a => B (.scalar a), ?_⟩, fun a b => ?_⟩ fun a b => ?_) fun g a => (sm g (.scalar a)).symm, j,
    .mk' ⟨⟨fun x => B (.slot x s), ?_⟩, fun a b => ?_⟩ fun a b => ?_, fun x => (lies_iff (by simp)).2 fun g f => (sm g _).symm.trans (by rw [smul_slot, f s rfl]; rfl),
    fun x a e => ?_, fun x p t => norm _ _ ⟨x, s, rfl, t⟩⟩
  · simpa [c] using rel (c 1) 1
  · simpa [c] using rel (c (a * b)) (c a * c b)
  · simpa [c] using rel (c (a + b)) (c a + c b)
  · simpa +contextual [v] using rel (v 1) 1
  · simpa +contextual [v] using rel (v (a * b)) (v a * v b)
  · simpa +contextual [v] using rel (v (a + b)) (v a + v b)
  · show B _ = B _; simpa +contextual [v, c, scalar _ _ e] using rel (v x) (c a)

end Slots
end RamanujanBound
