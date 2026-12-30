import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.Acyclic

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Finset Module

variable {J T X E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem exists_choice (R : Submodule ℝ (E × F)) : ∃ σ : E →ₗ[ℝ] F, ∀ x y, (x, y) ∈ R → (x, σ x) ∈ R := by
  let f := LinearMap.fst ℝ E F ∘ₗ R.subtype
  obtain ⟨g, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨σ, rfl⟩ := g.exists_extend
  refine ⟨.snd ℝ E F ∘ₗ R.subtype ∘ₗ σ, fun x y m => ?_⟩
  convert (σ x).2 using 1
  exact Prod.ext congr(($e.symm ⟨x, ⟨_, m⟩, rfl⟩).1) rfl

theorem exists_separating (U : Submodule ℝ E) [FiniteDimensional ℝ U] (φ : X → Dual ℝ E) :
    ∃ s : Finset X, #s ≤ finrank ℝ U ∧ ∀ u ∈ U, (∀ x ∈ s, φ x u = 0) → ∀ x, φ x u = 0 := by
  classical
  induction e : finrank ℝ U using Nat.strong_induction_on generalizing U with | _ n ih =>
  by_cases! h : ∀ u ∈ U, ∀ x, φ x u = 0
  · exact ⟨∅, by simpa⟩
  obtain ⟨u, m, x, z⟩ := h
  have lt := (Submodule.finrank_lt_finrank_of_lt (inf_lt_left (a := U) (b := (φ x).ker) |>.2 (z <| · m))).trans_eq e
  obtain ⟨s, l, k⟩ := ih _ lt _ rfl
  exact ⟨insert x s, (card_insert_le ..).trans (l.trans_lt lt), fun u m z => k u ⟨m, z x (by simp)⟩ fun y o => z y (by simp [o])⟩

def Lies (V : Set (J × T) → Submodule ℝ E) (z : List (J → T) → E) : Prop := z [] = 0 ∧ ∀ l, z l ∈ V (hull l)

def CohomologyDimLeOnFace (V : Set (J × T) → Submodule ℝ E) (R : Set (J × T)) (d : ℕ) : Prop := ∀ n, ∃ Φ : Finset (Dual ℝ (List (J → T) → E)), #Φ ≤ d ∧ ∀ z, Lies V z →
  (∀ l, l.length = n + 1 → hull l ⊆ R → delta z l = 0) → (∀ φ ∈ Φ, φ z = 0) → ∃ w, Lies V w ∧ ∀ l, l.length = n → hull l ⊆ R → delta w l = z l

variable {V : Set (J × T) → Submodule ℝ E} {R A S : Set (J × T)} {a b : ℕ} {s : J × T} {v : J → T} {c : J × T → End ℝ E}

theorem hull_cons (v : J → T) (l) : hull (v :: l) = hull l ∪ hull [v] := by ext; simp [hull, or_comm]

theorem CohomologyDimLeOnFace.mono (h : CohomologyDimLeOnFace V R a) (l : a ≤ b) : CohomologyDimLeOnFace V R b := fun n => (h n).imp fun _ => .imp_left (·.trans l)

theorem classBound_of_notMem {j} (h : ∀ k, (j, k) ∉ R) : CohomologyDimLeOnFace V R a := fun _ => ⟨∅, by simp, fun z p _ _ => ⟨0, ⟨rfl, by simp⟩, fun
  | [], _, _ => p.1.symm
  | v :: _, _, s => (h (v j) (s ⟨v, by simp⟩)).elim⟩⟩

theorem classBound_union_hull [FiniteDimensional ℝ E] (h : hull [v] ⊆ R) : CohomologyDimLeOnFace (fun S => V (S ∪ hull [v])) R (finrank ℝ (V (hull [v]))) := fun n => by
  classical
  obtain ⟨Φ, l, k⟩ := exists_separating (V (hull [v])) id
  refine ⟨Φ.image (· ∘ₗ .proj [v]), card_image_le.trans l, fun z p d o => ⟨(z <| v :: ·), ⟨?_, fun l => ?_⟩, fun l t s => ?_⟩⟩
  · exact (forall_dual_apply_eq_zero_iff ℝ _).1 (k _ (by simpa using p.2 [v]) (by simpa using o))
  · simpa only [hull_cons v l, Set.union_assoc, Set.union_self] using p.2 (v :: l)
  · exact (sub_eq_zero.1 ((delta_cons ..).symm.trans (d (v :: l) (by simpa) (hull_cons v l ▸ Set.union_subset s h)))).symm

variable (V c) in
structure IsKoszul : Prop where
  mono : Monotone V
  into {s : J × T} {S : Set _} {x} : x ∈ V (insert s S) → c s x ∈ V S
  ker {s : J × T} {S : Set _} {x} : s ∉ S → x ∈ V (insert s S) → (c s x = 0 ↔ x ∈ V S)
  onto {s : J × T} {S : Set _} {v : J → T} : hull [v] ⊆ S → s ∉ S → V S ≤ (V (insert s S)).map (c s)

namespace IsKoszul
variable (h : IsKoszul V c)
include h

theorem step (out : s ∉ A) (p : CohomologyDimLeOnFace (fun S => V (S ∪ insert s A)) R a) (q : CohomologyDimLeOnFace (fun S => V (S ∪ A)) (R \ {s}) b) : CohomologyDimLeOnFace (fun S => V (S ∪ A)) R (a + b) := by
  classical
  rintro (_ | n)
  · exact ⟨∅, by simp, fun z p _ _ => ⟨0, ⟨rfl, by simp⟩, by simp [p.1]⟩⟩
  simp only [Set.union_insert] at p
  obtain ⟨⟨Φ, a, p⟩, Ψ, b, q⟩ := And.intro (p (n + 1)) (q n)
  obtain ⟨σ, pick⟩ := exists_choice (E := List (J → T) → E) (F := List (J → T) → E)
    { carrier := {x | Lies (fun S => V (insert s (S ∪ A))) x.2 ∧ ∀ l, l.length = n + 1 → hull l ⊆ R → delta x.2 l = x.1 l}
      zero_mem' := by simp [Lies]
      add_mem' := by simp +contextual [Lies, add_mem]
      smul_mem' := by simp +contextual [Lies, Submodule.smul_mem] }
  refine ⟨Φ ∪ Ψ.image (· ∘ₗ (c s).compLeft _ ∘ₗ σ), (card_union_le ..).trans (add_le_add a (card_image_le.trans b)), fun z mem d o => ?_⟩
  have up (l) := h.mono (Set.subset_insert s _) (mem.2 l)
  rw [forall_mem_union, forall_mem_image] at o
  obtain ⟨lies, e⟩ := (p z ⟨mem.1, up⟩ d o.1).elim (pick z)
  dsimp only at lies e
  obtain ⟨u, lies', e'⟩ := q (fun l => c s (σ z l)) ⟨by simp [lies.1], fun l => h.into (lies.2 l)⟩ (fun l t k => by
    rw [← map_delta, e l t fun _ m => (k m).1]; exact (h.ker (·.elim (k · |>.2 rfl) out) (up l)).2 (mem.2 l)) o.2
  choose y mem' eq using fun l => show ∃ y ∈ V (insert s (hull l ∪ A)), s ∉ hull l → c s y = u l by
    obtain _ | ⟨v, l⟩ := l
    · exact ⟨0, by simp [lies'.1]⟩
    by_cases k : s ∈ hull (v :: l)
    · exact ⟨0, by simp [k]⟩
    exact (h.onto (s := s) (v := v) ((hull_mono (by simp)).trans Set.subset_union_left) (·.elim k out) (lies'.2 (v :: l))).imp fun _ => .imp_right fun e _ => e
  refine ⟨fun l => if l.length = n ∧ hull l ⊆ R then (σ z - delta y) l else 0, ⟨by simp [lies.1], fun l => ?_⟩, fun l t r =>
    (delta_eq (w := σ z - delta y) fun k s _ => ite_eq_left ⟨by omega, (hull_mono s).trans r⟩).trans (by simpa using e l t r)⟩
  dsimp only; split_ifs with t
  swap; · exact zero_mem _
  have m := sub_mem (lies.2 l) (delta_mem (l := l) fun k s _ => h.mono (by grw [hull_mono s]) (mem' k))
  by_cases k : s ∈ hull l ∪ A
  · simpa only [Set.insert_eq_of_mem k] using! m
  refine (h.ker k m).1 ?_
  rw [map_sub, sub_eq_zero, map_delta, ← e' l t.1 fun _ m => ⟨t.2 m, fun e => k (.inl (e ▸ m))⟩]
  exact delta_eq fun j s _ => (eq j fun m => k (.inl (hull_mono s m))).symm

variable [FiniteDimensional ℝ E]

theorem cohomologyDimLeOnFace_univ [Fintype J] [Fintype T] [Nonempty T] (dim : ∀ v, finrank ℝ (V (hull [v])) ≤ a) : CohomologyDimLeOnFace V .univ (Fintype.card T ^ Fintype.card J * a) := by
  classical
  suffices ∀ (I : Finset J) (v : J → T) R A, (∀ s, s ∈ A ↔ s.1 ∉ I ∧ v s.1 = s.2) → A ⊆ R → CohomologyDimLeOnFace (fun S => V (S ∪ A)) R (Fintype.card T ^ #I * a) by
    simpa using this univ (Classical.arbitrary _) .univ ∅ (by simp) (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro v R A e s
    obtain rfl : A = hull [v] := by ext s; simp [e s, hull]
    exact (classBound_union_hull s).mono (by simpa using dim v)
  | insert j I new ih =>
    intro v R A e
    suffices ∀ (Q : Finset T) R, (∀ k, (j, k) ∈ R → k ∈ Q) → A ⊆ R → CohomologyDimLeOnFace (fun S => V (S ∪ A)) R (#Q * (Fintype.card T ^ #I * a)) by
      simpa [new, pow_succ', mul_assoc] using this univ R (by simp)
    intro Q
    induction Q using Finset.induction_on with
    | empty => exact fun R k _ => classBound_of_notMem (j := j) (by simpa using k)
    | insert k Q out last =>
      intro R sub le
      have off : (j, k) ∉ A := by simp [e]
      rw [card_insert_of_notMem out, add_one_mul, add_comm]
      by_cases m : (j, k) ∈ R
      · exact h.step off (ih (Function.update v j k) _ _ (fun (i, t) => by grind) (Set.insert_subset m le)) (last _ (by grind) (by grind))
      · exact (last R (by grind) le).mono (by simp)

theorem finrank_le (sub : hull [v] ⊆ S) (A : Finset (J × T)) (out : ∀ s ∈ A, s ∉ S) : 2 ^ #A * finrank ℝ (V S) ≤ finrank ℝ (V .univ) := by
  classical
  induction A using Finset.induction_on generalizing S with
  | empty => simpa using Submodule.finrank_mono (h.mono S.subset_univ)
  | insert s A new ih =>
    rw [forall_mem_insert] at out
    grw [← ih (sub.trans (Set.subset_insert s S)) (by grind), card_insert_of_notMem new, pow_succ, mul_assoc, two_mul,
      ← ((c s).domRestrict (V (insert s S))).finrank_range_add_finrank_ker]
    have le := h.mono (Set.subset_insert s S)
    refine Nat.mul_le_mul_left _ (add_le_add (Submodule.finrank_mono (by simpa using h.onto sub out.1)) ?_)
    exact (Submodule.comapSubtypeEquivOfLe le).finrank_eq.ge.trans (Submodule.finrank_mono fun x m => (h.ker out.1 x.2).2 m)

end IsKoszul

theorem CohomologyDimLeOnFace.exists_vertical [Fintype T] [DecidableEq T] [Nonempty T] (h : CohomologyDimLeOnFace V .univ a) {M : Mesh J T} {D} (c : IsContraction M V D) (d : ℕ) :
    ∃ Φ : Finset (Dual ℝ (List (J → T) → Pos J T → E)), #Φ ≤ a ∧ ∀ z, IsCocycle M V D d z → (∀ φ ∈ Φ, φ z = 0) →
      ∃ f ∈ M.sections V d ∅, ∀ v, ∃ w ∈ M.sections V (d - 1) (hull [v]), ∀ p, z [v] p = f p + D p (w p) := by
  classical
  obtain ⟨Φ, le, h⟩ := h (d + 1)
  have o : Pos J T := fun _ => .vertex (Classical.arbitrary _)
  obtain ⟨L, e⟩ : ∃ L : (List (J → T) → Pos J T → E) →ₗ[ℝ] _, ∀ z, L z = fun l => if l.length = d + 1 then z l o else 0 :=
    ⟨.pi fun l => if l.length = d + 1 then .proj (R := ℝ) (φ := fun _ => E) o ∘ₗ .proj l else 0, fun z => funext fun l => by split <;> simp [*]⟩
  refine ⟨Φ.image (· ∘ₗ L), card_image_le.trans le, fun z k zero => ?_⟩
  obtain ⟨w, m, eq⟩ := h (L z) ⟨by simp [e], fun l => by
    simp only [e]; split_ifs with t
    swap; · exact zero_mem _
    obtain ⟨v, s⟩ := List.exists_mem_of_length_eq_add_one t
    rw [Mesh.eq_const (k.mem l).1 (by omega) o fun j => .vertex (v j)]
    refine c.mono (Set.union_subset (fun _ m => ?_) .rfl) ((k.mem l).2 _ trivial)
    exact ⟨v, s, .symm (by simpa [Pos.face] using m)⟩⟩
    (fun l t _ => by rw [e, delta_ite t, ← delta_apply, ← k.eq, Mesh.eq_zero (k.mem l).1]; simp) (by simpa using zero)
  obtain ⟨f, w, m, eq⟩ := k.descend c ⟨fun l _ => w l, fun l _ => ⟨M.const_mem _, fun _ _ => c.mono Set.subset_union_right (m.2 l)⟩, fun l t => funext fun p => by
    rw [delta_apply, eq l t (by simp), Mesh.eq_const (k.mem l).1 (by omega) p o]; simp [e, t]⟩ (zero_add d)
  exact ⟨f [], by simpa [hull] using m [] rfl, fun v => ⟨_, (eq [v] rfl).1, by simpa [delta_cons] using (eq [v] rfl).2⟩⟩

end SteinbergForms.Definite.Count
