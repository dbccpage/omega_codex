import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.DefinableSubmodules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Gluing
open CategoryTheory Filter NefGradedModule
universe u
variable {M : Weights} {C : Coefficients} {F : Factor M C} {R : Type u} [Ring R] [Length R] {P Q : NefGradedModule M R} {δ ε : eff F}

variable (F) in
def vector (o : M.Λ) : (M.nef → ℝ) →+ C.T → ℝ :=
  .mk' (fun f t => form F.cone o f (F.curve t 0) (F.curve t 1) (F.curve t 2)) fun _ _ => by ext; simp

theorem vector_eq {I o f g} (h : M.IsForm F.cone I (form F.cone o (f - g))) (k : M.Generates F.cone I) : vector F o f = vector F o g := by
  rw [← sub_eq_zero, ← map_sub]; ext t
  obtain ⟨k, μ, m, n, s, e, l⟩ := k
  exact congr($(h.unit (s := 0) (AddSubgroup.subset_closure (F.curve_mem t 0)) ⟨Set.forall_mem_insert.2 ⟨zero_mem _, k⟩, μ, m, n, s, e,
    fun i => by rw [iSup_insert]; exact Submodule.mem_sup_right (l i)⟩) _ _)

theorem vector_shift {f} (h : f ∈ quartic F.cone) {a : M.nef} (m : a.1 ∈ F.cone) (o) : vector F o (fun b => f (a + b)) = vector F (a + o) f := by
  simp [vector, form_shift F.cone_mem h m]

theorem exists_colon (p : P.Good) {a b μ : M.nef} (e : b = a + μ) (m : μ.1 ∈ F.cone) {n} {s : Fin n → M.S} (h : M.IsNet μ s) {K : (P.shift b).Sub}
    (k : K.IsFormula) : ∃ L : (P.shift a).Sub, L.IsFormula ∧ ∀ o, vector F (μ + o) L.hilbert = vector F o K.hilbert := by
  subst e
  have w := M.net_mem h
  obtain ⟨L, l, e⟩ : ∃ L : (P.shift a).Sub, L.IsFormula ∧ ∀ c x, x ∈ L.obj c ↔ ∀ i ∈ Finset.univ, P.act _ _ (s i) x ∈ K.obj c := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => exact ⟨⊤, .top (p.shift a), by simp⟩
    | insert i _ _ h =>
      obtain ⟨L, l, e⟩ := h
      exact ⟨_, (k.comap (P.times (s := s i) (by simpa using w i))).inf l, by simp [e]⟩
  let u : (P.shift a).shift μ ⟶ P.shift (a + μ) :=
    ⟨fun _ => P.act _ _ 1, fun h => P.act_comm (by simpa [add_assoc] using M.one_mem) (by simpa using h) (by abel)⟩
  have r : (K.comap u).hilbert = K.hilbert := funext fun c => by
    have {a b} (e : a = b) (S) : rlen (Submodule.comap (P.act a b 1) S) = rlen S := by subst e; congr; ext; simp
    exact this (add_assoc ..).symm _
  refine ⟨L, l, fun o => ?_⟩
  rw [← vector_shift (l.quartic (p.shift a) F.cone_mem) m, ← r]
  refine vector_eq ((l.shift μ).isForm (I := .range fun i => (s i, μ)) (k.comap u) ((p.shift a).shift μ) F.cone_mem ?_ ?_ ?_ o)
    ⟨by simpa, μ, m, n, s, h, fun i => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨i, rfl⟩ ⟨1, by simpa using M.one_mem⟩)⟩
  · refine fun c x h => (e ..).2 fun i _ => ?_
    have := K.act_mem (b := μ + c) (s := s i) (by simpa using w i) h
    simp only [u] at this
    rwa [P.act_act (by simpa using w i) (by simpa [add_assoc] using M.one_mem), mul_one] at this
  · rintro _ ⟨i, rfl⟩; exact AddSubgroup.subset_closure m
  · rintro _ ⟨i, rfl⟩ c d v x h
    obtain rfl : d = μ + c := Subtype.ext (eq_add_of_sub_eq v)
    change P.act _ _ 1 (P.act _ _ _ x) ∈ K.obj _
    rw [P.act_act (by simpa [add_assoc] using M.one_mem) (by simpa using w i), one_mul]
    exact (e ..).1 h i (by simp)

theorem exists_extension (p : P.Good) {μ} (m : μ ∈ F.cone) {a b : M.nef} (e : b = a + μ) {K : (P.shift b).Sub} (k : K.IsFormula) :
    ∃ L : (P.shift a).Sub, L.IsFormula ∧ ∀ o, vector F (μ + o) L.hilbert = vector F o K.hilbert := by
  replace m := M.cone_le F.cone_mem m
  induction m using AddSubmonoid.closure_induction_left generalizing a with
  | zero => obtain rfl : b = a := by simpa using e
            exact ⟨K, k, by simp⟩
  | add_left μ m ν _ h =>
    obtain ⟨m, n, s, t⟩ := m
    obtain ⟨L, l, v⟩ := h (a := a + ⟨μ, M.net_nef t⟩) (by simp [e, add_assoc])
    obtain ⟨L', l, w⟩ := exists_colon p rfl m t l
    exact ⟨L', l, fun o => by rw [add_assoc, ← v, ← w]⟩

variable [p : Fact P.Good] [Fact Q.Good] {A B D : Def F P}

def vec (A : Def F P) : C.T → ℝ := vector F F.base A.1.hilbert

@[simp] theorem vec_bot : vec (⊥ : Def F P) = 0 := by simp [vec]

theorem vec_sup_add_inf (A B : Def F P) : vec (A ⊔ B) + vec (A ⊓ B) = vec A + vec B := by
  simp only [vec, ← map_add]; exact congrArg _ (Sub.hilbert_sup_add_inf p.out ..)

theorem vec_ker_add_map (u : P ⟶ Q) (A : Def F P) : vec (A ⊓ Def.comap u ⊥) + vec (Def.map u A) = vec A := by
  simp only [vec, ← map_add]; exact congrArg _ (Sub.hilbert_ker_add_map p.out ..)

theorem quartic_hilbert (A : Def F P) : A.1.hilbert ∈ quartic F.cone :=
  let ⟨a, m, _, h, _⟩ := exists_far 0 (Def.formula A); quartic_of_shift F.cone_mem m (h.quartic (p.out.shift a) F.cone_mem)

theorem isForm (l : B ≤ A) (h : Kills δ A.1 B) (k : Kills ε A.1 B) :
    M.IsForm F.cone {(1, M.wt δ), (1, M.wt ε)} (form F.cone F.base (A.1.hilbert - B.1.hilbert)) := by
  obtain ⟨a, m, -, ⟨x, y, -⟩, e⟩ := exists_far 0 ((Def.formula A).and ((Def.formula B).and (h.and k)))
  rw [← add_sub_cancel a.1 F.base, ← form_shift F.cone_mem (sub_mem (quartic_hilbert A) (quartic_hilbert B)) m]
  refine x.isForm y (p.out.shift a) F.cone_mem (fun _ => l _) ?_ ?_ _
  · rintro _ (rfl | rfl); exacts [δ.2.2, ε.2.2]
  · rintro _ (rfl | rfl) b c d x m
    exacts [(e b).2.2.1 _ (by simpa using d) ⟨x, m, rfl⟩, (e b).2.2.2 _ (by simpa using d) ⟨x, m, rfl⟩]

def Coprime (δ ε : eff F) : Prop := M.Generates F.cone {(1, M.wt δ), (1, M.wt ε)}

theorem Coprime.symm (h : Coprime δ ε) : Coprime ε δ := by rwa [Coprime, Set.pair_comm]

theorem Coprime.vec_sup (c : Coprime δ ε) (h : Kills δ A.1 B) (k : Kills ε A.1 B) : vec (A ⊔ B) = vec B :=
  vector_eq (isForm le_sup_right (h.sup_le .refl) (k.sup_le .refl)) c

theorem vec_le_of_onto (h : Onto δ ⊤ A.1) (n : ℕ) (c : F.base - M.wt δ + n • M.wt M.unit ∈ {o | ∀ t, o - ∑ i, F.curve t i ∈ F.cone}) (l : B ≤ A) :
    vec B ≤ vec A := by
  obtain ⟨b, m, w, ⟨k, a, e, -, r⟩, -⟩ := exists_far δ ((Def.formula B).and (h.shift (eventually_true _)))
  rw [← e, sub_sub_cancel] at w
  obtain ⟨L, k, v⟩ := exists_extension p.out w (a := 0) (by simp) (k.comap (P.times (one_mem e)))
  have s := Sub.hilbert_comap (p.out.shift a) (p.out.shift b) (P.times (one_mem e)) (B.1.shift b)
  rw [show Sub.map _ ⊤ = _ from r, sup_eq_left.2 (show B.1.shift b ≤ A.1.shift b from fun _ => l _)] at s
  replace s := congrArg (vector F (F.base - b)) s
  have t : vector F (F.base - b) (P.shift a).hilbert = _ := vector_shift (quartic_hilbert (⊤ : Def F P)) w _
  simp only [map_sub, Sub.hilbert_shift, vector_shift (quartic_hilbert _) m, add_sub_cancel, ← v, t] at s
  rw [← sub_nonneg, vec, vec, ← s, show a + (F.base - b) = F.base - M.wt δ by grind]
  have q {L : (P.shift 0).Sub} (k : L.IsFormula) (o) (n : ℕ) : form F.cone (o + n • M.wt M.unit) L.hilbert = form F.cone o L.hilbert := by
    induction n with
    | zero => simp
    | succ n h => rw [succ_nsmul, ← add_assoc, k.form_add_principal (p.out.shift 0) F.cone_mem (F.bump_univ ▸ F.bump_mem .univ) F.principal.choose_spec, h]
  intro t
  have := k.form_nonneg (p.out.shift 0) F.cone_mem (F.curve_mem t) (c t)
  rwa [map_sub, q k, ← Sub.hilbert_top, q (.top (p.out.shift 0)),
    show (⊤ : (P.shift 0).Sub).hilbert = P.hilbert from funext fun a => congrArg P.hilbert (zero_add a)] at this

end SteinbergRankThree.Bundles.Curves.Gluing
