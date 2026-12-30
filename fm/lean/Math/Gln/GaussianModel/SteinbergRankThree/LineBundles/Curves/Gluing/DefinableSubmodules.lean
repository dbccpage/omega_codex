import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Formulas

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Gluing
open CategoryTheory Filter NefGradedModule
universe u
variable {M : Weights} {C : Coefficients} (F : Factor M C) {R : Type u} [Ring R]

theorem cone_le_nef : F.cone ≤ M.nef := (M.cone_le F.cone_mem).trans (AddSubmonoid.closure_le.2 fun _ ⟨_, _, _, h⟩ => M.net_nef h)

def far : Filter M.nef where
  sets := {s | ∃ o ∈ F.cone, ∀ a : M.nef, a - o ∈ M.nef → a ∈ s}
  univ_sets := ⟨0, by simp⟩
  sets_of_superset := fun ⟨o, m, h⟩ l => ⟨o, m, fun a k => l (h a k)⟩
  inter_sets := fun ⟨o, m, h⟩ ⟨o', m', h'⟩ => ⟨o + o', add_mem m m', fun a k =>
    ⟨h a (by convert add_mem k (cone_le_nef F m') using 1; abel), h' a (by convert add_mem k (cone_le_nef F m) using 1; abel)⟩⟩

def eff : AddSubmonoid M.Vert := .nonneg _ ⊓ (AddSubgroup.closure (F.cone : Set M.Λ)).toAddSubmonoid.comap M.wt

variable {F}

theorem exists_cone {μ} (m : μ ∈ AddSubgroup.closure (F.cone : Set M.Λ)) : ∃ ν ∈ F.cone, μ + ν ∈ F.cone := by
  induction m using AddSubgroup.closure_induction with
  | mem x h => exact ⟨0, by simpa⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ p q => let ⟨a, p, r⟩ := p; let ⟨b, q, s⟩ := q; exact ⟨_, add_mem p q, add_add_add_comm x a y b ▸ add_mem r s⟩
  | neg x _ p => let ⟨a, p, r⟩ := p; exact ⟨_, r, by simpa⟩

theorem exists_far (δ : eff F) {p : M.nef → Prop} (h : ∀ᶠ a in far F, p a) : ∃ a : M.nef, a.1 ∈ F.cone ∧ a - M.wt δ ∈ F.cone ∧ p a ∧ ∀ b, p (a + b) := by
  obtain ⟨ν, n, k⟩ := exists_cone (F := F) (μ := -M.wt δ) (neg_mem δ.2.2)
  obtain ⟨o, m, h⟩ := h
  exact ⟨⟨_, cone_le_nef F (add_mem m n)⟩, add_mem m n, by convert add_mem m k using 1; grind, h _ (by simpa using cone_le_nef F n),
    fun b => h _ (by simpa [add_assoc] using add_mem (cone_le_nef F n) b.2)⟩

theorem far_add {μ} (m : μ ∈ AddSubgroup.closure (F.cone : Set M.Λ)) {p : M.nef → Prop} (h : ∀ᶠ a in far F, p a) :
    ∀ᶠ a : M.nef in far F, ∃ b : M.nef, b - a = μ ∧ p b := by
  obtain ⟨ν, n, k⟩ := exists_cone m
  obtain ⟨o, c, h⟩ := h
  refine ⟨o + ν, add_mem c n, fun a l => ?_⟩
  have : a + μ - o ∈ M.nef := by convert add_mem l (cone_le_nef F k) using 1; abel
  exact ⟨⟨a + μ, by simpa using add_mem this (cone_le_nef F c)⟩, by simp, h _ this⟩

theorem one_mem {δ : eff F} {a b : M.nef} (e : b - a = M.wt δ) : 1 ∈ M.sec (b - a) := e ▸ M.one_mem_wt δ.2.1

variable {P Q : NefGradedModule M R} {δ ε : eff F} {A B D A' B' : P.Sub}

def Kills (δ : eff F) (A B : P.Sub) : Prop := ∀ᶠ a : M.nef in far F, ∀ b : M.nef, b - a = M.wt δ → (A.obj a).map (P.act a b 1) ≤ B.obj b

def Onto (δ : eff F) (A B : P.Sub) : Prop := ∀ᶠ a : M.nef in far F, ∀ b : M.nef, b - a = M.wt δ → (A.obj a).map (P.act a b 1) = B.obj b

variable (P) in
theorem far_factor (δ ε : eff F) {p : M.nef → Prop} (h : ∀ᶠ a in far F, p a) : ∀ᶠ a : M.nef in far F, ∀ c : M.nef, c - a = M.wt ↑(δ + ε) →
    ∃ b : M.nef, b - a = M.wt δ ∧ c - b = M.wt ε ∧ p b ∧ ∀ A : Submodule R _, A.map (P.act a c 1) = (A.map (P.act a b 1)).map (P.act b c 1) := by
  filter_upwards [far_add (μ := M.wt δ) δ.2.2 h] with a ⟨b, e, k⟩ c d
  have : c - b = M.wt ε := by simp at d; grind
  refine ⟨b, e, this, k, fun A => ?_⟩
  rw [← Submodule.map_comp]; congr 1; ext; simp [P.act_act (one_mem this) (one_mem e)]

namespace Kills

theorem refl : Kills δ A A := .of_forall fun _ _ e => Submodule.map_le_iff_le_comap.2 fun _ => A.act_mem (one_mem e)

theorem mono (h : Kills δ A B) (l : A' ≤ A) (r : B ≤ B') : Kills δ A' B' :=
  Eventually.mono h fun a h b e => (Submodule.map_mono (l a)).trans ((h b e).trans (r b))

theorem of_le (h : A ≤ B) : Kills δ A B := refl.mono h le_rfl

theorem sup (h : Kills δ A B) (k : Kills δ A' B') : Kills δ (A ⊔ A') (B ⊔ B') := by
  filter_upwards [h, k] with a h k b e using (Submodule.map_sup ..).trans_le (sup_le_sup (h b e) (k b e))

theorem sup_le (h : Kills δ A B) (k : Kills δ A' B) : Kills δ (A ⊔ A') B := by simpa using h.sup k

theorem inf (h : Kills δ A B) (k : Kills δ A' B') : Kills δ (A ⊓ A') (B ⊓ B') := by
  filter_upwards [h, k] with a h k b e using (Submodule.map_inf_le _).trans (inf_le_inf (h b e) (k b e))

theorem trans (h : Kills δ A B) (k : Kills ε B D) : Kills (δ + ε) A D := by
  filter_upwards [h, far_factor P δ ε k] with a h k c e
  obtain ⟨b, p, q, k, r⟩ := k c e
  grw [r, h b p, k c q]

theorem map (h : Kills δ A B) (u : P ⟶ Q) : Kills δ (A.map u) (B.map u) := by
  filter_upwards [h] with a h b e
  rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
  exact ⟨_, h b e ⟨x, m, rfl⟩, u.comm (one_mem e) x⟩

theorem of_act (h : ∀ a b : M.nef, b - a = M.wt δ → P.act a b 1 = 0) : Kills δ A B := .of_forall fun a b e => by simp [h a b e]

end Kills

namespace Onto

theorem zero : Onto (0 : eff F) A A := .of_forall fun a b e => by
  obtain rfl : b = a := by simpa [sub_eq_zero] using e
  ext; simp

theorem kills (h : Onto δ A B) : Kills δ A B := h.mono fun _ h b e => (h b e).le

theorem trans (h : Onto δ A B) (k : Onto ε B D) : Onto (δ + ε) A D := by
  filter_upwards [h, far_factor P δ ε k] with a h k c e
  obtain ⟨b, p, q, k, r⟩ := k c e
  rw [r, h b p, k c q]

theorem cancel (h : Onto δ A B) (k : Kills (δ + ε) A D) : Kills ε B D := by
  filter_upwards [far_add (μ := -M.wt δ) (neg_mem δ.2.2) (h.and k)] with b ⟨a, e, h, k⟩ c d
  replace e : b - a = M.wt δ := by grind
  rw [← h b e]
  rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
  exact k c (by simp; grind) ⟨x, m, by simp [P.act_act (one_mem d) (one_mem e)]⟩

theorem shift (h : Onto δ A B) {p : M.nef → Prop} (k : ∀ᶠ a in far F, p a) :
    ∀ᶠ b : M.nef in far F, ∃ (a : M.nef) (e : b - a = M.wt δ), p a ∧ (A.shift a).map (P.times (one_mem e)) = B.shift b := by
  obtain ⟨o, m, h⟩ := h
  have : ∀ᶠ a : M.nef in far F, a - o ∈ M.nef := ⟨o, m, fun _ => id⟩
  filter_upwards [far_add (μ := -M.wt δ) (neg_mem δ.2.2) (k.and this)] with b ⟨a, e, k, n⟩
  exact ⟨a, by grind, k, Sub.ext (funext fun c => h (a + c) (by simpa [add_sub_right_comm] using add_mem n c.2) _ (by simp; grind))⟩

end Onto

theorem exists_onto (δ : eff F) (A : P.Sub) : ∃ B ≤ A, Onto δ A B := by
  let D (b : M.nef) := ⨅ (c : M.nef) (d : M.nef) (s) (_ : s ∈ M.sec (d - b)) (_ : d - c = M.wt δ), ((A.obj c).map (P.act c d 1)).comap (P.act b d s)
  refine ⟨A ⊓ ⟨D, fun {a b s x} h => ?_⟩, inf_le_left, .of_forall fun a b e => le_antisymm ?_ ?_⟩
  · simp only [D, Submodule.mem_iInf, Submodule.mem_comap]
    intro m c d t k e
    rw [P.act_act k h]; exact m _ _ _ (by simpa using M.mul_mem k h) e
  · rintro _ ⟨x, m, rfl⟩
    refine ⟨A.act_mem (one_mem e) m, ?_⟩
    simp only [D, SetLike.mem_coe, Submodule.mem_iInf]
    intro c d s h k
    have : s ∈ M.sec (c - a) := by convert h using 2; grind
    exact ⟨_, A.act_mem this m, P.act_comm (one_mem e) this (by ext; simp; grind) x⟩
  · rintro x ⟨-, m⟩
    simp only [D, SetLike.mem_coe, Submodule.mem_iInf] at m
    simpa using m a b 1 (by simpa using M.one_mem) e

variable [Length R] [p : Fact P.Good] [q : Fact Q.Good]

variable (F P) in
def Def : Sublattice P.Sub where
  carrier := {A | ∀ᶠ a in far F, (A.shift a).IsFormula}
  supClosed' A h B k := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [h, k] with a h k
    exact (h.sup k (p.out.shift a) :)
  infClosed' A h B k := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [h, k] with a h k
    exact (h.inf k :)

namespace Def

theorem formula (A : Def F P) : ∀ᶠ a in far F, (A.1.shift a).IsFormula := A.2

instance : BoundedOrder (Def F P) where
  top := ⟨⊤, Eventually.of_forall (f := far F) fun a => Sub.IsFormula.top (p.out.shift a)⟩
  bot := ⟨⊥, Eventually.of_forall (f := far F) fun a => Sub.IsFormula.bot (p.out.shift a)⟩
  le_top A := le_top (a := A.1)
  bot_le A := bot_le (a := A.1)

def map (u : P ⟶ Q) (A : Def F P) : Def F Q := ⟨A.1.map u, (formula A).mono fun a h => h.map (p.out.shift a) (q.out.shift a) (u.shift a)⟩
def comap (u : P ⟶ Q) (A : Def F Q) : Def F P := ⟨A.1.comap u, (formula A).mono fun a h => h.comap (u.shift a)⟩

@[simp] theorem coe_top : (⊤ : Def F P).1 = ⊤ := rfl
@[simp] theorem coe_bot : (⊥ : Def F P).1 = ⊥ := rfl
@[simp] theorem coe_map (u : P ⟶ Q) (A : Def F P) : (map u A).1 = A.1.map u := rfl
@[simp] theorem coe_comap (u : P ⟶ Q) (A : Def F Q) : (comap u A).1 = A.1.comap u := rfl

theorem le_def {A B : Def F P} : A ≤ B ↔ ∀ a, ∀ x ∈ A.1.obj a, x ∈ B.1.obj a := .rfl

theorem gc (u : P ⟶ Q) : GaloisConnection (map (F := F) u) (comap u) := fun _ _ => Sub.gc u _ _

end Def

def image (δ : eff F) (A : Def F P) : Def F P := ⟨(exists_onto δ A.1).choose,
  ((exists_onto δ A.1).choose_spec.2.shift (Def.formula A)).mono fun b ⟨a, _, h, e⟩ => e ▸ h.map (p.out.shift a) (p.out.shift b) _⟩

theorem image_le (δ) (A : Def F P) : image δ A ≤ A := (exists_onto δ A.1).choose_spec.1
theorem onto_image (δ) (A : Def F P) : Onto δ A.1 (image δ A).1 := (exists_onto δ A.1).choose_spec.2

end SteinbergRankThree.Bundles.Curves.Gluing
