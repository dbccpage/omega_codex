import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Defs

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F k' F' : SubField Ω}

structure Vanishing (k F : SubField Ω) where
  Pt : Type
  generic : Ultrafilter Pt
  Vanishes (s : ℝ) (A : Ω.Sub Unit) (Y : Pt → Ω.Sub Unit) : Prop
  mono {s s' A A' Y Y'} : 0 < s → s ≤ s' → F A → F A' → IsNew k Y → IsNew k Y' → (∀ᶠ y in generic, Y y ≤ Y' y) → A' ≤ A →
    Vanishes s' A' Y' → Vanishes s A Y
  old {s B} : 0 < s → k B → Vanishes s B fun _ => B
  sup {s A Y Y'} : 0 < s → F A → IsNew k Y → IsNew k Y' → Vanishes s A Y → Vanishes s A Y' → Vanishes s A (Y ⊔ Y')
  inf {s A A' Y} : 0 < s → F A → F A' → IsNew k Y → Vanishes s A Y → Vanishes s A' Y → Vanishes s (A ⊓ A') Y
  copy {s A Y} (g) : 0 < s → F A → IsNew k Y → Vanishes s A Y → Vanishes s (perm g A) fun y => perm g (Y y)
  mul {s s' S A A' Y Y'} : 0 < s → 0 < s' → F A → F A' → IsNew k Y → IsNew k Y' → S.Countable → On S A → (∀ y, On S (Y y)) → On Sᶜ A' →
    (∀ y, On Sᶜ (Y' y)) → Vanishes s A Y → Vanishes s' A' Y' → Vanishes (s + s') (A ⊔ A') (Y ⊓ Y')
  le : k ≤ F

namespace Vanishing
variable (W : Vanishing k F) {s s' c ε : ℝ} {A A' B : Ω.Sub Unit} {Y Y' : W.Pt → Ω.Sub Unit} {S T : Set Site}

def defect (s : ℝ) (A : Ω.Sub Unit) (Y : W.Pt → Ω.Sub Unit) : ℝ := ⨅ B : {B // F B ∧ W.Vanishes s B Y}, exc B.1 A

theorem defect_nonneg : 0 ≤ W.defect s A Y := Real.iInf_nonneg fun _ => exc_nonneg ..

theorem defect_le (b : F B) (h : W.Vanishes s B Y) : W.defect s A Y ≤ exc B A :=
  ciInf_le (f := fun B : {B // F B ∧ W.Vanishes s B Y} => exc B.1 A) ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩ ⟨B, b, h⟩

theorem new_const (b : k B) : IsNew k fun _ : W.Pt => B := ⟨fun _ => b, (exists_on B).imp fun _ h => ⟨h.1, fun _ => h.2⟩⟩

theorem new_mono (y : IsNew k' Y) (l : k' ≤ k) : IsNew k Y := ⟨fun a => l (y.1 a), y.2⟩

theorem vanishes_top (p : 0 < s) (y : IsNew k Y) : W.Vanishes s ⊤ Y :=
  W.mono p le_rfl F.top F.top y (W.new_const k.top) (.of_forall fun _ => le_top) le_rfl (W.old p k.top)

theorem exists_of_defect_lt (p : 0 < s) (y : IsNew k Y) (h : W.defect s A Y < c) : ∃ B, F B ∧ W.Vanishes s B Y ∧ exc B A < c := by
  have : Nonempty {B // F B ∧ W.Vanishes s B Y} := ⟨⊤, F.top, W.vanishes_top p y⟩
  obtain ⟨B, h⟩ := exists_lt_of_ciInf_lt h
  exact ⟨B, B.2.1, B.2.2, h⟩

theorem exists_off (p : 0 < s) (y : IsNew k Y) (t : T.Countable) (a : On Tᶜ A) (o : ∀ y, On Tᶜ (Y y)) (h : W.defect s A Y < c) :
    ∃ B, F B ∧ W.Vanishes s B Y ∧ exc B A < c ∧ On Tᶜ B := by
  obtain ⟨B, b, v, h⟩ := W.exists_of_defect_lt p y h
  obtain ⟨R, r, m⟩ := y.sites
  obtain ⟨U, d, u, a⟩ := On.exists_countable a
  obtain ⟨g, Z, f, -, -, z, n⟩ := exists_perm_fresh (u.union (r.mono (Set.inter_subset_left (t := Tᶜ)))) t B
  have e (x) : perm g (Y x) = Y x := On.fixed (On.inr (On.inter (m x) (o x))) f
  refine ⟨perm g B, F.perm_mem g b, by simpa only [e] using W.copy g p b y v, ?_,
    On.mono n (Set.union_subset (Set.union_subset d Set.inter_subset_right) z.subset_compl_left)⟩
  rw [← On.fixed (On.inl a) f]; simpa using h

theorem exists_sites (y : IsNew k Y) (a : On S A) (b : On S B) (o : ∀ y, On S (Y y)) :
    ∃ T ⊆ S, T.Countable ∧ On T A ∧ On T B ∧ ∀ y, On T (Y y) := by
  obtain ⟨R, r, m⟩ := y.sites
  obtain ⟨U, u, a', b'⟩ := Sys.exists_sites A B
  exact ⟨S ∩ (R ∪ U), Set.inter_subset_left, (r.union u).mono Set.inter_subset_right, On.inter a (On.inr a'), On.inter b (On.inr b'),
    fun x => On.inter (o x) (On.inl (m x))⟩

theorem exc_sup_eq_mul_of_on_compl (a : On S A) (b : On S B) (o : On Sᶜ A') : exc B (A ⊔ A') = exc B A * exc ⊤ A' := by
  simpa using excess_inf_sup_of_on_compl₂ (N' := ⊤) b a (Class.top _) o

theorem le_of_forall_gt₂ {a b u v : ℝ} (h : ∀ x > a, ∀ y > b, c ≤ x * u + y * v) : c ≤ a * u + b * v := by
  have t : Tendsto (fun e : ℝ => (a + e) * u + (b + e) * v) (𝓝[>] 0) (𝓝 (a * u + b * v)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto t (eventually_nhdsWithin_of_forall fun e p => h _ (lt_add_of_pos_right _ p) _ (lt_add_of_pos_right _ p))

theorem le_add_of_forall_gt {a b : ℝ} (h : ∀ x > a, ∀ y > b, c ≤ x + y) : c ≤ a + b := by
  simpa using le_of_forall_gt₂ (u := 1) (v := 1) (by simpa using h)

@[reducible] def points (lk : k' ≤ k) (lF : F' ≤ F) : Points k' F' where
  Pt := W.Pt
  generic := W.generic
  defect := W.defect
  nonneg _ _ _ := W.defect_nonneg
  mono {s s' A A' Y Y'} p l _ _ y y' h := le_add_of_forall_gt fun x hx z hz => by
    obtain ⟨B, b, v, e⟩ := W.exists_of_defect_lt (p.trans_le l) (W.new_mono y' lk) hx
    grw [W.defect_le b (W.mono p l b b (W.new_mono y lk) (W.new_mono y' lk) h le_rfl v), excess_triangle₄ B A', e, hz]
  old p b := le_antisymm ((W.defect_le (W.le (lk b)) (W.old p (lk b))).trans (by simp)) W.defect_nonneg
  sup {s A Y Y'} p _ y y' := le_add_of_forall_gt fun x hx z hz => by
    replace y := W.new_mono y lk; replace y' := W.new_mono y' lk
    obtain ⟨B, b, v, e⟩ := W.exists_of_defect_lt p y hx
    obtain ⟨B', b', v', e'⟩ := W.exists_of_defect_lt p y' hz
    have c : F (B ⊔ B') := Class.sup _ b b'
    grw [W.defect_le c (W.sup p c y y' (W.mono p le_rfl c b y y (by simp) le_sup_left v)
      (W.mono p le_rfl c b' y' y' (by simp) le_sup_right v')), excess_sup_le₂, e, e']
  inf {s A A' Y} p _ _ y := le_add_of_forall_gt fun x hx z hz => by
    replace y := W.new_mono y lk
    obtain ⟨B, b, v, e⟩ := W.exists_of_defect_lt p y hx
    obtain ⟨B', b', v', e'⟩ := W.exists_of_defect_lt p y hz
    grw [W.defect_le (F.inf b b') (W.inf p b b' y v v'), excess_inf_inf, e, e']
  copy {s A Y} g p _ y := le_of_forall_gt_imp_ge_of_dense fun x hx => by
    replace y := W.new_mono y lk
    obtain ⟨B, b, v, e⟩ := W.exists_of_defect_lt p y hx
    exact (W.defect_le (F.perm_mem g b) (W.copy g p b y v)).trans (by simpa using e.le)
  multiple {s S A A' Y} p _ f y a o a' := by
    replace y := W.new_mono y lk
    obtain ⟨T, d, t, a'⟩ := On.exists_countable a'
    replace d := Set.subset_compl_comm.1 d
    refine (le_of_forall_gt₂ (a := W.defect s A Y) (u := exc ⊤ A') (b := 0) (v := 0) fun x hx _ _ => ?_).trans (by simp)
    obtain ⟨B, b, v, e, n⟩ := W.exists_off p y t (On.mono a d) (fun x => On.mono (o x) d) hx
    grw [W.defect_le b v, exc_sup_eq_mul_of_on_compl (On.mono a d) n (by simpa using a'), e]
    all_goals simp
  mul {s s' S A A' Y Y'} p p' _ _ y y' a o a' o' := le_of_forall_gt₂ fun x hx z hz => by
    replace y := W.new_mono y lk; replace y' := W.new_mono y' lk
    obtain ⟨T, d, t, a', -, o'⟩ := W.exists_sites y' a' a' o'
    replace d := Set.subset_compl_comm.1 d
    obtain ⟨B, b, v, e, n⟩ := W.exists_off p y t (On.mono a d) (fun x => On.mono (o x) d) hx
    obtain ⟨U, d, u, a, n, o⟩ := W.exists_sites y (On.mono a d) n fun x => On.mono (o x) d
    replace d := Set.subset_compl_comm.1 d
    replace a' := On.mono a' d; replace o' (x) := On.mono (o' x) d
    obtain ⟨B', b', v', e', n'⟩ := W.exists_off p' y' u a' o' hz
    grw [W.defect_le (Class.sup _ b b') (W.mul p p' b b' y y' u n o n' o' v v'), excess_sup_le₂, exc_sup_eq_mul_of_on_compl a n a', sup_comm,
      exc_sup_eq_mul_of_on_compl a' n' (by simpa using a), e, e']
    all_goals simp

variable (lk : k' ≤ k) (lF : F' ≤ F) {X : Sys Ω} {N : Ω.Sub Unit}

theorem small_codim_sys_of_vanishes (y : IsNew k' Y) (l : ∀ y, Y y ≤ N) (b : F B) (v : W.Vanishes s B Y) (e : exc B A ≤ ε * exc N A)
    (h : ∀ᶠ y in W.generic, exc N (Y y) ≤ c * exc N A) : (W.points lk lF).HasVanishingSubspace (sys N A) s c ε :=
  ⟨⊤, N, A, Y, k'.top, fun z => by simpa using congr(rk $z), (mul_one _).symm, y, l, (W.defect_le b v).trans e, h⟩

theorem exists_vanishes_exc_lt {ε' : ℝ} (h : (W.points lk lF).HasVanishingSubspace X s c ε) (x : X.Over k' F') (p : 0 < s) (e : ε < ε') :
    ∃ Q N A B Y, k' Q ∧ Q ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ IsNew k' Y ∧ (∀ y, Y y ≤ N) ∧ F B ∧ A ≤ B ∧ W.Vanishes s B Y ∧
      exc B A < ε' * exc N A ∧ ∀ᶠ y in W.generic, exc N (Y y) ≤ c * exc N A := by
  obtain ⟨Q, N, A, Y, q, z, m, y, l, d, h⟩ := h
  obtain ⟨-, a, r⟩ := Sys.over_sys.1 (m ▸ x.mul (Sys.over_sys.2 ⟨q, Class.bot _, by simpa using (rk_nonneg Q).lt_of_ne' (by simpa)⟩))
  have n := W.new_mono y lk
  obtain ⟨B, b, v, e⟩ := W.exists_of_defect_lt p n (d.trans_lt (mul_lt_mul_of_pos_right e r))
  have f : F (B ⊔ A) := Class.sup _ b (lF a)
  exact ⟨Q, N, A, B ⊔ A, Y, q, z, m, y, l, f, le_sup_right, W.mono p le_rfl f b n n (by simp) le_sup_left v,
    ((excess_sup_le₂ ..).trans (by simp)).trans_lt e, h⟩

end Vanishing
end SteinbergRankThree.Hodge
