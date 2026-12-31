import Gln.GaussianModel.RankTwo.Descent.Module
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Descent.Presented.Meaning
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S} (M : Y.Meaning f)
  {ι κ : Type} [Finite ι] [Finite κ] {α : Type*} {δ δ' : ℝ}
set_option linter.unusedSectionVars false

section
variable {J J' : k.Sub ι} {A B : Ω.Sub ι} {C : S.const.lin.Sub ι}

theorem mono_left (h : M.Takes J A δ) (l : J' ≤ J) : M.Takes J' A δ := M.mono h l (M.off h) (by simp)

theorem mono_right (h : M.Takes J A δ) (l : A ≤ B) (o : On Y.sitesᶜ B) : M.Takes J B δ := M.mono h le_rfl o (by simp [excess_eq_zero₂.2 l])

theorem mono_err (h : M.Takes J A δ) (l : δ ≤ δ') : M.Takes J A δ' := M.mono h le_rfl (M.off h) (by simpa)

theorem of_const (c : On Y.sitesᶜ C) (o : On Y.sitesᶜ A) : M.Takes (Y.source.pow ι ⊓ f C) A (exc (S.const.incl C) A) :=
  M.mono (M.const c) le_rfl o (by simp)

theorem of_le (l : J ≤ Y.source.pow ι) (o : On Y.sitesᶜ A) : M.Takes J A (Nat.card ι - rk A) :=
  M.mono (M.const (Class.top _)) (by simpa) o (by simp [excess_of_ge₂])

theorem bot (o : On Y.sitesᶜ A) : M.Takes ⊥ A 0 := M.mono (M.const (Class.bot _)) bot_le o (by simp [excess_eq_zero₂.2])

theorem sup_sup (h : M.Takes J A δ) (h' : M.Takes J' B δ') : M.Takes (J ⊔ J') (A ⊔ B) (δ + δ') :=
  have o := Class.sup _ (M.off h) (M.off h')
  M.sup (M.mono_right h le_sup_left o) (M.mono_right h' le_sup_right o)

theorem inf_inf (h : M.Takes J A δ) (h' : M.Takes J' B δ') : M.Takes (J ⊓ J') (A ⊓ B) (δ + δ') :=
  M.inf (M.mono_left h inf_le_left) (M.mono_left h' inf_le_right)

theorem inf_const (h : M.Takes J A δ) (c : On Y.sitesᶜ C) : M.Takes (J ⊓ f C) (A ⊓ S.const.incl C) δ := by
  simpa [← inf_assoc, inf_of_le_left (M.le h)] using M.inf_inf h (M.const c)

theorem finsetSup {s : Finset α} {J : α → k.Sub ι} {δ : α → ℝ} (o : On Y.sitesᶜ A) (h : ∀ a ∈ s, M.Takes (J a) A (δ a)) :
    M.Takes (s.sup J) A (∑ a ∈ s, δ a) := by
  induction s using Finset.cons_induction with
  | empty => exact M.bot o
  | cons a s _ ih => rw [Finset.sup_cons, Finset.sum_cons]; exact M.sup (h a (by simp)) (ih fun a m => h a (by simp [m]))

theorem finsetInf {s : Finset α} {A : α → Ω.Sub ι} {δ : α → ℝ} (l : J ≤ Y.source.pow ι) (h : ∀ a ∈ s, M.Takes J (A a) (δ a)) :
    M.Takes J (s.inf A) (∑ a ∈ s, δ a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using M.of_le l (Class.top _)
  | cons a s _ ih => rw [Finset.inf_cons, Finset.sum_cons]; exact M.inf (h a (by simp)) (ih fun a m => h a (by simp [m]))

theorem prod {J' : k.Sub κ} {B} (h : M.Takes J A δ) (h' : M.Takes J' B δ') : M.Takes (J.prod J') (A.prod B) (δ + δ') := by
  refine M.mono_left (M.inf_inf (M.comap .fst h) (M.comap .snd h')) fun x m => ?_
  have : x ∈ Y.source.pow (ι ⊕ κ) := mem_pow.2 (Sum.forall.2 ⟨mem_pow.1 (M.le h (mem_prod.1 m).1), mem_pow.1 (M.le h' (mem_prod.1 m).2)⟩)
  exact ⟨⟨this, m.1⟩, this, m.2⟩

theorem pi {α : Type} [Fintype α] {J : α → k.Sub ι} {A : α → Ω.Sub ι} {δ : α → ℝ} (h : ∀ a, M.Takes (J a) (A a) (δ a)) :
    M.Takes (.pi J) (.pi A) (∑ a, δ a) := by
  have l : Lin.Sub.pi J ≤ Y.source.pow _ := fun x m => mem_pow.2 fun i => mem_pow.1 (M.le (h i.1) (mem_pi.1 m i.1)) i.2
  convert M.finsetInf (s := .univ) l fun a _ => M.mono_left (M.comap (.pull (a, ·)) (h a)) (le_inf l fun x m => by simpa using mem_pi.1 m a)
  ext; simp

theorem relImage {R : k.Sub (ι ⊕ κ)} {P} (r : M.Takes R P δ') (h : M.Takes J A δ) : M.Takes (R.relImage J) (P.relImage A) (δ + δ') :=
  M.map .snd (M.mono_left (M.inf_inf (M.comap .fst h) r) (le_inf (le_inf (inf_le_of_right_le (M.le r)) inf_le_left) inf_le_right))

theorem relPreimage {R : k.Sub (κ ⊕ ι)} {P} (r : M.Takes R P δ') (h : M.Takes J A δ) : M.Takes (R.relPreimage J) (P.relPreimage A) (δ + δ') :=
  M.map .fst (M.mono_left (M.inf_inf (M.comap .snd h) r) (le_inf (le_inf (inf_le_of_right_le (M.le r)) inf_le_left) inf_le_right))

theorem relImage_const {R : S.const.lin.Sub (ι ⊕ κ)} (h : M.Takes J A δ) (o : On Y.sitesᶜ R) :
    M.Takes (Y.source.pow κ ⊓ (f R).relImage J) ((S.const.incl R).relImage A) δ := by
  refine M.mono_left (add_zero δ ▸ M.relImage (M.const o) h) fun y ⟨a, b⟩ => ?_
  obtain ⟨x, m, r⟩ := mem_relImage.1 b
  exact mem_relImage.2 ⟨x, m, mem_pow.2 (Sum.forall.2 ⟨mem_pow.1 (M.le h m), mem_pow.1 a⟩), r⟩

theorem relPreimage_const {R : S.const.lin.Sub (κ ⊕ ι)} (h : M.Takes J A δ) (o : On Y.sitesᶜ R) :
    M.Takes (Y.source.pow κ ⊓ (f R).relPreimage J) ((S.const.incl R).relPreimage A) δ := by
  simpa using M.relImage_const h (Class.relSymm _ o)

theorem image_const {R : S.const.lin.Sub (ι ⊕ κ)} (h : M.Takes J A δ) (o : On Y.sitesᶜ R) (u : R.comap .inr = ⊥) :
    M.Takes ((f R).relImage J) ((S.const.incl R).relImage A) δ := by
  refine M.mono_left (M.relImage_const h o) (le_inf (fun y b => ?_) le_rfl)
  obtain ⟨x, m, r⟩ := mem_relImage.1 b
  obtain ⟨z, r', w⟩ := mem_map_fst.1 ((map_inf_pow (On.indep_compl Y.on_source (f.on o)).symm .fst).ge ⟨mem_map_fst.2 ⟨y, r⟩, M.le h m⟩)
  have e : y - z ∈ (f R).comap .inr := mem_comap_inr.2 (sub_self x ▸ r.sub r')
  rw [← Hom.map_comap, u, Lax.map_bot, Lin.Sub.mem_bot, sub_eq_zero] at e
  exact e ▸ mem_pow.2 fun i => mem_pow.1 w (.inr i)

theorem preimage_const {R : S.const.lin.Sub (κ ⊕ ι)} (h : M.Takes J A δ) (o : On Y.sitesᶜ R) (u : R.comap .inl = ⊥) :
    M.Takes ((f R).relPreimage J) ((S.const.incl R).relPreimage A) δ := by
  simpa using M.image_const h (Class.relSymm _ o) (by rw [← u]; ext; rw [mem_comap_inr, mem_comap_inl, rel_relSymm])

theorem perm_iff {g : Equiv.Perm Site} (x : ∀ s ∈ Y.sites, g s = s) : M.Takes (GaussianFoundations.perm g J) (GaussianFoundations.perm g A) δ ↔ M.Takes J A δ :=
  ⟨fun h => by simpa using M.perm (g := g⁻¹) h fun s m => Equiv.Perm.inv_eq_iff_eq.2 (x s m).symm, (M.perm · x)⟩

end

variable {J : k.Sub Unit} {A B : Ω.Sub Unit} {C : S.const.lin.Sub Unit} {T : Set Site}

theorem le_source (h : M.Takes J A δ) : J ≤ Y.source := by simpa using M.le h

theorem of_le_source (l : J ≤ Y.source) (o : On Y.sitesᶜ A) : M.Takes J A (1 - rk A) := by simpa using M.of_le (J := J) (by simpa) o

theorem mul_sys (h : M.Takes J A δ) (d : Disjoint Y.sites T) (j : On Tᶜ J) (a : On Tᶜ A) (c : On T C) (b : On T B) :
    M.Takes (J ⊓ f C) (A ⊔ B) (δ * exc (S.const.incl C) B) := by
  obtain ⟨⟨T₁, l₁, c₁, j⟩, T₂, l₂, c₂, a⟩ := And.intro (On.exists_countable j) (On.exists_countable a)
  have c' := S.const.incl.on c
  obtain ⟨D, -, o, i⟩ := S.rich.exists_isCompl_off (le_baseConstants_of_swaps S.rich.swaps (S.const.incl_mem C)) (Y.countable.union (c₁.union c₂)) (by sites)
  have a' := M.off h
  have m := M.inf_const (C := C) (M.mul (T := Y.sites ∪ (T₁ ∪ T₂)) (B := S.const.incl C ⊓ B ⊔ D) h (by simp) (by sites) (by sites) (by sites)) (by sites)
  refine M.mono m le_rfl (by sites) (le_of_eq ?_)
  generalize S.const.incl C = E at *
  have r : 1 - rk (E ⊓ B ⊔ D) = exc E B := by
    have := rk_sup_add_inf (E ⊓ B) D
    have e := rk_add_of_isCompl i
    rw [inf_right_comm, i.inf_eq_bot, bot_inf_eq, rk_bot] at this
    rw [excess_eq_rank_sub_rank_inf₂]; simp at e; linarith
  rw [r, add_eq_left, excess_eq_zero₂]
  calc _ ≤ (E ⊓ B ⊔ D ⊔ A.pow Unit) ⊓ (E ⊔ A.pow Unit) := inf_le_inf (by simp [sup_comm]) le_sup_left
    _ = (E ⊓ B ⊔ D) ⊓ E ⊔ A.pow Unit := (inf_sup_pow (by sites) (by sites)).symm
    _ ≤ _ := by rw [sup_inf_assoc_of_le _ inf_le_left, i.symm.inf_eq_bot]; simpa using le_sup_of_le_right inf_le_right

theorem mul_const (h : M.Takes J A δ) (d : Disjoint Y.sites T) (j : On Tᶜ J) (a : On Tᶜ A) (c : On T C) : M.Takes (J ⊓ f C) A (δ * rk C) := by
  simpa using M.mul_sys h d j a c (Class.bot _)

theorem mul_top (h : M.Takes J A δ) (d : Disjoint Y.sites T) (j : On Tᶜ J) (a : On Tᶜ A) (b : On T B) : M.Takes J (A ⊔ B) (δ * (1 - rk B)) := by
  simpa [excess_of_ge₂] using M.mul_sys h d j a (Class.top _) b

def SpansAt (T : Set Site) (A : Ω.Sub Unit) (U : k.Sub Unit) (Λ m : ℝ) : Prop :=
  ∀ (T' : Set Site) (B : Ω.Sub Unit) (G J : k.Sub Unit) (δ : ℝ), Disjoint (Y.sites ∪ T) T' → On T' B → On T' G → M.Takes J (A ⊔ B) δ →
    Y.unit * (m * (1 - rk A) * exc (Fun.const k G) (Fun.map f (S.toFun B)) - Λ * δ) ≤ exc (Y.source ⊓ U ⊓ G) J

variable {M} {U : k.Sub Unit} {ρ Λ m : ℝ} {s : Multiset Member}

theorem SpansAt.perm (h : M.SpansAt T A U Λ m) {g : Equiv.Perm Site} (x : ∀ s ∈ Y.sites, g s = s) :
    M.SpansAt (g '' T) (GaussianFoundations.perm g A) (GaussianFoundations.perm g U) Λ m := by
  intro T' B G J δ d b o t
  obtain ⟨B, rfl⟩ : ∃ X, GaussianFoundations.perm g X = B := ⟨_, perm_perm_inv ..⟩
  obtain ⟨G, rfl⟩ : ∃ X, GaussianFoundations.perm g X = G := ⟨_, perm_perm_inv ..⟩
  obtain ⟨J, rfl⟩ : ∃ X, GaussianFoundations.perm g X = J := ⟨_, perm_perm_inv ..⟩
  rw [← Site.image_of_fix x, ← Set.image_union, Set.disjoint_image_left] at d
  rw [← Hom.map_sup, M.perm_iff x] at t
  rw [← On.fixed Y.on_source x, ← Hom.map_inf, ← Hom.map_inf, Emb.excess_hom_eq]
  simpa using h _ B G J δ d (on_perm.1 b) (on_perm.1 o) t

theorem Spans.exists_off (h : M.Spans s ρ Λ m) {T₀ : Set Site} (c : T₀.Countable) : ∃ (T : Set Site) (A U : _), T.Countable ∧
    Disjoint (Y.sites ∪ T₀) T ∧ On T A ∧ On T U ∧ Maass.sys ⊤ A = S.prod s ∧ rk U ≤ ρ * (1 - rk A) ∧ M.SpansAt T A U Λ m := by
  obtain ⟨T, A, U, t, d, a, u, e, r, h⟩ := h
  obtain ⟨g, x, d'⟩ := exists_copy Y.countable t (Y.countable.union c) d
  exact ⟨_, _, _, t.image g, d', On.image a g, On.image u g, by simpa [e] using sys_perm g ⊤ A, by simpa, SpansAt.perm h x⟩

end RankTwoForms.Descent.Presented.Meaning
