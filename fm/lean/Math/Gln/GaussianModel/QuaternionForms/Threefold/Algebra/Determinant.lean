import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Stars
import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Cycles

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

variable {y : Pt B} [y.IsAnchored]

namespace Walls.Circles
variable {n : ℕ} {F : Family (Fin n) y} (ρ : Equiv.Perm (Fin n)) (f g : ∀ j, (F.V j).X → ℝ) {s s' : Finset (Fin n)} {l : Multiset (Fin n)} {P Q : Var y}

def edges {X : Type} (p : ∀ j, X → (F.V j).X) (l : Multiset (Fin n)) : Multiset (Form X) := l.map fun j => .mul (g j ∘ p j) (f (ρ j) ∘ p (ρ j))

omit [y.IsAnchored] in
theorem edges_comp {X X' : Type} {p : ∀ j, X → (F.V j).X} {q : ∀ j, X' → (F.V j).X} {u} (e : ∀ j ∈ s, q j = p j ∘ u) (m : ∀ j ∈ l, j ∈ s ∧ ρ j ∈ s) :
    edges ρ f g q l = (edges ρ f g p l).map (.comap u) := by
  rw [edges, edges, Multiset.map_map]
  exact Multiset.map_congr rfl fun j i => by rw [e _ (m j i).1, e _ (m j i).2]; rfl

def Has (s : Finset (Fin n)) (r : ℝ) : Prop := (∀ j ∈ s.val, j ∈ s ∧ ρ j ∈ s) ∧ ∃ P p Φ C, Part F s P p Φ C ∧ P.I Φ (edges ρ f g p s.val + C) = r

variable {f g}

section
variable (a : ∀ j, F.Smooth j (f j)) (b : ∀ j, F.Smooth j (g j))
include a b

theorem Part.tests_edges_add_of_part {p Φ C} (h : Part F s P p Φ C) (m : ∀ j ∈ l, j ∈ s ∧ ρ j ∈ s) : Tests P.H Φ (edges ρ f g p l + C) :=
  tests_add_iff.2 ⟨⟨h.testsPart.1, Multiset.forall_mem_map_iff.2 fun j i x k => ⟨h.smooth (m j i).1 (b _) x k, h.smooth (m j i).2 (a _) x k⟩⟩, h.testsPart⟩

theorem exists_path (k : ℕ) (j) (d : (List.iterate ρ j (k + 1)).Nodup) : ∃ P p Φ C, Part F (List.iterate ρ j (k + 1)).toFinset P p Φ C ∧
    Tests P.H Φ (edges ρ f g p (List.iterate ρ j k) + C) ∧
    value y (circ P (edges ρ f g p (List.iterate ρ j k) + C) Φ (f j ∘ p j) (g (ρ^[k] j) ∘ p _)) =
      (-1 / 2 : ℝ) ^ k • ((List.iterate ρ j (k + 1)).map fun j => F.Ω j (f j) (g j)).prod := by
  induction k generalizing j with
  | zero =>
    obtain ⟨p, h, e⟩ := Part.single F j
    exact ⟨_, p, _, _, h, by simpa [edges] using F.testsFamily j, by simp [edges, e, Family.Ω]⟩
  | succ k i => ?_
  obtain ⟨z, d⟩ := List.nodup_cons.1 d
  obtain ⟨P, p, Φ, C, h, t, i⟩ := i (ρ j) d
  obtain ⟨p', h', e⟩ := Part.single F j
  obtain ⟨Q, u, u', w, -⟩ := exists_pair (F.V j) P
  obtain ⟨q, H, new, old⟩ := h'.union h (Finset.disjoint_singleton_left.2 (mt List.mem_toFinset.1 z)) w
  simp only [Finset.mem_singleton, forall_eq, e, id_comp] at new
  have m (i) (h : i ≤ k) : ρ^[i] (ρ j) ∈ (List.iterate ρ (ρ j) (k + 1)).toFinset := List.mem_toFinset.2 (List.mem_iterate.2 ⟨i, by omega, rfl⟩)
  have E : edges ρ f g q (List.iterate ρ j (k + 1)) + ((F.c j).map (.comap u) + C.map (.comap u')) = .mul (g j ∘ u) ((f (ρ j) ∘ p (ρ j)) ∘ u') ::ₘ
      ((F.c j).map (.comap u) + (edges ρ f g p (List.iterate ρ (ρ j) k) + C).map (.comap u')) := by
    change .mul (g j ∘ q j) (f (ρ j) ∘ q (ρ j)) ::ₘ edges ρ f g q (List.iterate ρ (ρ j) k) + _ = _
    rw [edges_comp ρ f g old, new, old (ρ j) (m 0 k.zero_le), Multiset.cons_add, Multiset.map_add, add_left_comm, comp_assoc]
    intro x o
    obtain ⟨i, h, rfl⟩ := List.mem_iterate.1 o
    exact ⟨m i h.le, iterate_succ_apply' ρ i _ ▸ m (i + 1) h⟩
  have α := h.smooth (m 0 k.zero_le) (a (ρ j))
  refine ⟨Q, q, _, _, by rw [List.iterate, List.toFinset_cons, Finset.insert_eq]; exact H, ?_⟩
  rw [E]
  refine ⟨tmul (u.left (b j)) (u'.right α) (w.tests_mul_comp (F.testsFamily j) t), ?_⟩
  rw [new, old (ρ^[k + 1] j) (m k le_rfl)]
  refine (isValue.join w (F.testsFamily j) t (b j) α (a j) (h.smooth (m k le_rfl) (b _))).trans ?_
  erw [i]
  rw [mul_smul_comm, smul_smul, ← pow_succ']
  rfl

theorem has_orbit (j) : Has ρ f g (orbit ρ j).toFinset ((-1 / 2) ^ (minimalPeriod ρ j - 1) * ((orbit ρ j).map fun j => F.Ω j (f j) (g j)).prod.re) := by
  refine ⟨by simp, ?_⟩
  have d := nodup_orbit ρ j
  have r := iterate_minimalPeriod (f := ρ) (x := j)
  rw [List.toFinset_val, d.dedup]
  obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (period_pos ρ j)
  simp only [orbit, e] at d r ⊢
  obtain ⟨P, p, Φ, C, h, t, v⟩ := exists_path ρ a b k j d
  have m (i) (h : i ≤ k) : ρ^[i] j ∈ (List.iterate ρ j (k + 1)).toFinset := List.mem_toFinset.2 (List.mem_iterate.2 ⟨i, by omega, rfl⟩)
  let x : Symbol y := ⟨P, _, Φ, f j ∘ p j, _, t, h.smooth (m 0 k.zero_le) (a j), h.smooth (m k le_rfl) (b _)⟩
  refine ⟨P, p, Φ, C, h, .trans (congrArg _ ?_) (x.Γ_star.trans ((isValue.trace x).symm.trans (congrArg τ v)))⟩
  rw [iterate_succ_apply'] at r
  rw [List.iterate_add, ← Multiset.coe_add, add_comm (Multiset.ofList _)]
  exact (congrArg (fun i => .mul (g (ρ^[k] j) ∘ p _) (f i ∘ p i) ::ₘ edges ρ f g p (List.iterate ρ j k) + C) r).trans (Multiset.cons_add ..)

theorem Part.circles {p Φ C} (h : Part F .univ P p Φ C) :
    cycleTrace ρ (fun j => F.Ω j (f j) (g j)) = (∏ j ∈ cycleMinima ρ, (-2) ^ (minimalPeriod ρ j - 1)) * P.I Φ (edges ρ f g p Finset.univ.val + C) := by
  have := P.Z.hasConst_base
  have key (A) (m : A ⊆ cycleMinima ρ) : Has ρ f g (A.biUnion fun j => (orbit ρ j).toFinset)
      (∏ j ∈ A, (-1 / 2) ^ (minimalPeriod ρ j - 1) * ((orbit ρ j).map fun j => F.Ω j (f j) (g j)).prod.re) := by
    induction A using Finset.induction with
    | empty => exact let ⟨P, p, h, e⟩ := Part.empty (F := F); ⟨by simp, P, p, _, _, h, e⟩
    | insert j A z i =>
      rw [Finset.insert_subset_iff] at m
      obtain ⟨o, P, p, Φ, C, h, e⟩ := has_orbit ρ a b j
      obtain ⟨o', P', p', Φ', C', h', e'⟩ := i m.2
      obtain ⟨Q, u, u', w, -⟩ := exists_pair P P'
      have d := (Finset.disjoint_biUnion_right _ A _).2 fun k i => disjoint_orbit ρ m.1 (m.2 i) (by rintro rfl; exact z i)
      obtain ⟨q, H, x, x'⟩ := h.union h' d w
      rw [Finset.biUnion_insert, Finset.prod_insert z, ← e, ← e', ← w.inter (h.tests_edges_add_of_part ρ a b o) (h'.tests_edges_add_of_part ρ a b o')]
      refine ⟨fun k i => ⟨i, Finset.mem_union.2 ((Finset.mem_union.1 i).imp (o k · |>.2) (o' k · |>.2))⟩, Q, q, _, _, H, congrArg _ ?_⟩
      rw [Multiset.map_add, Multiset.map_add, ← edges_comp ρ f g x o, ← edges_comp ρ f g x' o', add_add_add_comm, ← Finset.disjUnion_eq_union _ _ d]
      exact congrArg (· + _) (Multiset.map_add ..)
  obtain ⟨-, P', p', Φ', C', h', e⟩ := biUnion_orbit ρ ▸ key _ subset_rfl
  obtain ⟨Q, r, Ψ, E, q, U⟩ := Part.universal F
  have same {P p Φ C} (h : Part F .univ P p Φ C) : P.I Φ (edges ρ f g p Finset.univ.val + C) = Q.I Ψ (edges ρ f g r Finset.univ.val + E) := by
    obtain ⟨u, d, rfl, rfl, rfl⟩ := U h
    rw [edges_comp ρ f g (s := .univ) (p := r) (u := u) (fun _ _ => rfl) (by simp), ← Multiset.map_add, u.inter d (q.tests_edges_add_of_part ρ a b (by simp))]
  rw [same h, ← same h', e, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← mul_assoc, ← mul_pow]; norm_num [orbit]

end

theorem expand {J : Type} [Fintype J] {Φ C} (f : Fin n → J → P.X → ℝ) (t : Tests P.H Φ C) (a : ∀ i j, SmoothOn P.H (f i j) (tsupport Φ)) :
    P.I Φ (Finset.univ.val.map (fun i => .sq (∑ j, f i j)) + C) =
      ∑ x : Fin n → J × J, P.I Φ (Finset.univ.val.map (fun i => .mul (f i (x i).1) (f i (x i).2)) + C) := by
  induction n generalizing C with
  | zero => simp
  | succ n e => ?_
  have s (i) : SmoothOn P.H (∑ j, f i j) (tsupport Φ) := by simpa using smoothOn_sum (a i) 1
  have T : Tests P.H Φ (Finset.univ.val.map (fun i : Fin n => .sq (∑ j, f i.succ j)) + C) :=
    tests_add_iff.2 ⟨⟨t.1, Multiset.forall_mem_map_iff.2 fun i _ x m => ⟨s _ x m, s _ x m⟩⟩, t⟩
  have c (q : Fin (n + 1) → Form P.X) : Finset.univ.val.map q = q 0 ::ₘ Finset.univ.val.map fun i : Fin n => q i.succ := by simp
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type, c, Multiset.cons_add, P.rules.mul_sum T (fun j _ => a 0 j) (s 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.rules.mul_comm (tmul (a 0 j) (s 0) T), P.rules.mul_sum T (fun j _ => a 0 j) (a 0 j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P.rules.mul_comm (tmul (a 0 k) (a 0 j) T), ← Multiset.add_cons, e _ (tmul (a 0 j) (a 0 k) t) fun i => a _]
  simp only [c, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Multiset.add_cons, Multiset.cons_add]

theorem turn_eq {Φ C} {f g : Fin n → P.X → ℝ} (S : Fin n → Bool) (t : Tests P.H Φ C) (a : ∀ i, SmoothOn P.H (f i) (tsupport Φ))
    (b : ∀ i, SmoothOn P.H (g i) (tsupport Φ)) :
    P.I Φ (l.map (fun i => if S i then .mul (g i) (f i) else .mul (f i) (g i)) + C) = P.I Φ (l.map (fun i => .mul (f i) (g i)) + C) := by
  induction l using Multiset.induction generalizing C with
  | empty => rfl
  | cons i l e =>
    simp only [Multiset.map_cons, Multiset.cons_add]
    split_ifs
    · rw [← Multiset.add_cons, e (tmul (b i) (a i) t), Multiset.add_cons]
      exact P.rules.mul_comm (tmul (b i) (a i) (tests_add_iff.2 ⟨⟨t.1, Multiset.forall_mem_map_iff.2 fun i _ x m => ⟨a _ x m, b _ x m⟩⟩, t⟩))
    · rw [← Multiset.add_cons, e (tmul (a i) (b i) t), Multiset.add_cons]

theorem Part.moore {p Φ C} (h : Part F .univ P p Φ C) {f : Fin n → ∀ j, (F.V j).X → ℝ} (k : ∀ j, (F.c j).card + 1 = (F.V j).dim)
    (a : ∀ i j, F.Smooth j (f i j)) :
    P.I Φ (Finset.univ.val.map (fun i => .sq (∑ j, f i j ∘ p j)) + C) = moore fun j i k => F.Ω j (f i j) (f k j) := by
  have s (i j) := h.smooth (Finset.mem_univ j) (a i j)
  rw [expand _ h.testsPart s, sum_graphs]
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [h.circles ρ (fun j => a (σ j) j) fun j => a (σ (ρ j)) j, sign_eq, ← mul_assoc]
    congr 1
    · push_cast
      simp [← Finset.prod_mul_distrib, ← mul_pow]
    · conv_lhs => rw [← Multiset.map_univ_val_equiv (ρ.trans σ), Multiset.map_map]
      refine congrArg (fun c => P.I Φ (c + C)) (Multiset.map_congr rfl fun j _ => ?_)
      exact congrArg₂ (fun a b => Form.mul (f (σ (ρ j)) a ∘ p a) (f (σ (ρ j)) b ∘ p b)) (by simp) (by simp)
  · refine fun S x => .trans (congrArg (fun c => P.I Φ (c + C)) (Multiset.map_congr rfl fun i _ => ?_)) (turn_eq S h.testsPart (s · _) (s · _))
    exact apply_ite (fun z : Fin n × Fin n => Form.mul (f i z.1 ∘ p z.1) (f i z.2 ∘ p z.2)) ..
  intro x z j
  contrapose! z
  obtain ⟨π, e, -⟩ := h.maps
  have m := Finset.mem_univ j
  obtain ⟨w, W⟩ : ∃ w, turn (fun i => (x i).2 = j) x = w := ⟨_, rfl⟩
  refine (turn_eq (fun i => (x i).2 = j) h.testsPart (s · _) (s · _)).symm.trans (.trans (b := P.I Φ (Finset.univ.val.map
    (fun i => .mul (f i (w i).1 ∘ p _) (f i (w i).2 ∘ p _)) + C)) (congrArg (fun c => P.I Φ (c + C)) (Multiset.map_congr rfl fun i _ => ?_)) ?_)
  · exact W ▸ (apply_ite (fun z : Fin n × Fin n => Form.mul (f i z.1 ∘ p z.1) (f i z.2 ∘ p z.2)) _ (x i).swap (x i)).symm
  let A : Finset (Fin n) := {i | (w i).1 = j ∧ (w i).2 = j}
  let L : Finset (Fin n) := {i | (w i).1 = j ∧ (w i).2 ≠ j}
  refine (π j m).hom.inter_legs (π j m).point (A.val.map (fun i => .sq (f i j)) + F.c j) (L.val.map fun i => (f i j, f i (w i).2 ∘ p _))
    (tests_add_iff.2 ⟨⟨h.testsPart.1, Multiset.forall_mem_map_iff.2 fun i _ x m => ⟨s _ _ x m, s _ _ x m⟩⟩, h.testsPart⟩) ?_ (fun x i => ?_) ?_
  · rw [show (π j m).hom.map (π j m).point = p j from (e j m).symm, Multiset.map_add, add_right_comm, h.forms, Multiset.map_map, Multiset.map_map]
    refine add_le_add (.trans (le_of_eq ?_) (Multiset.map_le_map (Finset.val_le_iff.2
      (A.disjUnion L (Finset.disjoint_filter.2 (by tauto))).subset_univ))) (Finset.single_le_sum (f := fun j => (F.c j).map (Form.comap (p j))) (by simp) m)
    refine .trans (congrArg₂ _ (Multiset.map_congr rfl fun i m => ?_) (Multiset.map_congr rfl fun i m => ?_)) (Multiset.map_add ..).symm <;>
      simp only [A, L, Finset.mem_val, Finset.mem_filter_univ] at m <;> obtain ⟨a, b⟩ := m
    · rw [a, b]; rfl
    · rw [a]; rfl
  · rw [h.test, ← Finset.mul_prod_erase _ _ m, e j m] at i
    replace i := (π j m).mem_left i
    simp only [Multiset.mem_add, or_imp, forall_and, Multiset.forall_mem_map_iff]
    exact ⟨⟨fun k _ => ⟨a k j _ i, a k j _ i⟩, fun q n => (F.testsFamily j).smooth q n _ i⟩, fun k _ => a k j _ i⟩
  have : 2 < 2 * A.card + L.card := z.trans_eq <| by
    simp only [A, L, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← W, turn]
    exact Finset.sum_congr rfl fun i _ => by by_cases a : (x i).1 = j <;> by_cases b : (x i).2 = j <;> simp [a, b]
  have d : _ = Fintype.card (F.V j).ι := k j
  simp only [Multiset.card_add, Multiset.card_map, Finset.card_val]
  omega

end Walls.Circles

namespace Variety.IsProduct
variable {P : Variety B R' ι'} {n : ℕ} {S I : Fin n → Type} [∀ j, NRing (S j)] [∀ j, Fintype (I j)] {Z : ∀ j, Variety B (S j) (I j)} {π : ∀ j, (Z j).Hom P}
  (h : IsProduct π) (b : ∀ j, (π j).base = .id B) (e : ∀ j, y.comap (π j).base = y) {c : ∀ j, Multiset (Form ((Z j).space y))}
  {φ : ∀ j, (Z j).space y → ℝ}
include h b

theorem inter_circle [NeZero n] {f g : ∀ j, (Z j).space y → ℝ} (t : ∀ j, Tests ((Z j).coords y) (φ j) (.mul (f j) (g j) ::ₘ c j)) :
    (List.ofFn fun j => (Z j).Ω y (c j) (φ j) (f j) (g j)).prod.re = (-2) ^ (n - 1) * P.inter y (∏ j, φ j ∘ (π j).map (e j))
      (Finset.univ.val.map (fun j => .mul (g j ∘ (π j).map (e j)) (f (j + 1) ∘ (π (j + 1)).map (e _))) + ∑ j, (c j).map (.comap ((π j).map (e j)))) := by
  have := (Part.of_isProduct (P := ⟨P⟩) ⟨fun j => ⟨Z j⟩, c, φ, fun j => (symbol _ (t j)).testsSymbol⟩ (fun j => ⟨π j, b j, e j⟩) h).circles (f := f) (g := g)
    (.addRight 1) (fun j => (symbol _ (t j)).left) fun j => (symbol _ (t j)).right
  obtain ⟨l, p, o⟩ := shift_spec (n := n)
  rw [cycleTrace, ← cycleMinima, l, Finset.prod_singleton, Finset.prod_singleton, p, o, ← List.ofFn_eq_map] at this
  simp only [Ω_eq]
  exact this

theorem inter_moore {f : Fin n → ∀ j, (Z j).space y → ℝ} (k : ∀ j, (c j).card + 1 = Fintype.card (I j)) (t : ∀ j, Tests ((Z j).coords y) (φ j) (c j))
    (a : ∀ i j, SmoothOn ((Z j).coords y) (f i j) (tsupport (φ j))) :
    P.inter y (∏ j, φ j ∘ (π j).map (e j)) (Finset.univ.val.map (fun i => .sq (∑ j, f i j ∘ (π j).map (e j))) + ∑ j, (c j).map (.comap ((π j).map (e j)))) =
      moore fun j i k => (Z j).Ω y (c j) (φ j) (f i j) (f k j) := by
  simp only [Ω_eq]
  exact (Part.of_isProduct (P := ⟨P⟩) ⟨fun j => ⟨Z j⟩, c, φ, t⟩ (fun j => ⟨π j, b j, e j⟩) h).moore k a

end Variety.IsProduct
end QuaternionForms
