import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.LabelProducts

noncomputable section
namespace GaussianFoundations.Laurent
open Label
variable {R R' R'' : Type} [OpField R] [OpField R'] [OpField R''] {ι γ : Type*} [MulAction Sym γ] {z : γ} {g : Sym} {G H K : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  [Group K] [TopologicalSpace K] [MeasurableSpace K] [CGroup K] {a b c : Frame}
set_option linter.unusedSectionVars false

theorem Frame.pairwise_cons {n} {v : Fin n → Frame} (h : v ⫫ a) (k : Pairwise (v · ⫫ v ·)) : Pairwise fun i j => Matrix.vecCons a v i ⫫ Matrix.vecCons a v j :=
  pairwise_fin_succ_iff.2 ⟨h.apply, fun i => (h.apply i).symm, k⟩

theorem Apart.cons {α : Type*} [MulAction Sym α] {n} {x : α} {v : Fin n → α} (h : x ⫫ z) (k : v ⫫ z) : Matrix.vecCons x v ⫫ z :=
  h.of₂ k (by simp +contextual)

theorem Apart.nil {α : Type*} [MulAction Sym α] [Nominal γ] : (![] : Fin 0 → α) ⫫ z := .of_fixed (by simp)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | exact Apart.nil | apply Apart.cons)

macro "frames_apart" : tactic => `(tactic| 
  ((repeat' with_reducible apply Frame.pairwise_cons) <;> first | exact fun i => Fin.elim0 i | apart))

structure Link (R : Type) [OpField R] (G : Type) [Group G] [MeasurableSpace G] where
  toFun : Frame → Frame → Label R G
  smul (g : Sym) (a b : Frame) : g • toFun a b = toFun (g • a) (g • b)
  junk {a b : Frame} : ¬a ⫫ b → toFun a b = 1

namespace Link
attribute [simp] smul

instance : CoeFun (Link R G) fun _ => Frame → Frame → Label R G := ⟨toFun⟩

variable {l m n p q r : Link R G} (φ : R →ₒ R') (π : G →ₜ* H)

@[ext] theorem ext (h : ∀ a b, a ⫫ b → m a b = n a b) : m = n := by
  have : m.toFun = n.toFun := funext₂ fun a b => by by_cases k : a ⫫ b <;> simp [h, junk, k]
  cases m; cases n; congr

theorem ext_at (h : a ⫫ b) (e : m a b = n a b) : m = n := Link.ext fun _ _ k => by
  obtain ⟨g, rfl, rfl⟩ := Frame.exists_perm₂ h k; rw [← smul, ← smul, e]

theorem apply_apart (h : a ⫫ z) (k : b ⫫ z) : m a b ⫫ z := h.of₂ k (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Link.apply_apart)

open Classical in
def of (f : Frame → Frame → Label R G) (h : ∀ (g : Sym) a b, a ⫫ b → g • f a b = f (g • a) (g • b) := by simp) : Link R G :=
  ⟨fun a b => if a ⫫ b then f a b else 1, fun g a b => by by_cases k : a ⫫ b <;> simp [k, h], fun k => by simp [k]⟩

@[simp] theorem of_apply {f : Frame → Frame → Label R G} {e} (h : a ⫫ b) : of f e a b = f a b := by simp [of, h]

theorem exists_apply (h : a ⫫ b) {u : Label R G} (f : ∀ g : Sym, g • a = a → g • b = b → g • u = u) : ∃ m : Link R G, m a b = u := by
  choose! p e e' using fun (a' b' : Frame) (k : a' ⫫ b') => Frame.exists_perm₂ h k
  have k {g g' : Sym} (e : g • a = g' • a) (e' : g • b = g' • b) : g • u = g' • u := by rw [← inv_smul_eq_iff, ← mul_smul] at e e' ⊢; exact f _ e e'
  refine ⟨of (p · · • u) fun g a b s => ?_, (of_apply h).trans (f _ (e _ _ h) (e' _ _ h))⟩
  rw [← mul_smul]; apply k <;> simp [mul_smul, e, e', s]

def image (m : Link R G) (φ : R →ₒ R') : Link R' G := ⟨fun a b => (m a b).image φ, by simp, fun h => by simp [m.junk h]⟩

def push (m : Link R G) (π : G →ₜ* H) : Link R H :=
  ⟨fun a b => (m a b).map π (map_continuous π).measurable, by simp, fun h => by simp [m.junk h, one_def]⟩

instance instOne : One (Link R G) := ⟨⟨1, by simp, by simp⟩⟩
instance instInv : Inv (Link R G) := ⟨fun m => ⟨fun a b => (m b a)⁻¹, by simp, fun h => by simp [m.junk (mt Apart.symm h)]⟩⟩

@[simp] theorem image_apply : m.image φ a b = (m a b).image φ := rfl
@[simp] theorem push_apply : m.push π a b = (m a b).map π (map_continuous π).measurable := rfl
@[simp] theorem one_apply : (1 : Link R G) a b = 1 := rfl
@[simp] theorem inv_apply : m⁻¹ a b = (m b a)⁻¹ := rfl

instance : InvolutiveInv (Link R G) := ⟨fun _ => Link.ext (by simp)⟩

@[simp] theorem image_id : m.image (.id R) = m := rfl
@[simp] theorem image_image (ψ : R' →ₒ R'') : (m.image φ).image ψ = m.image (ψ.comp φ) := rfl
@[simp] theorem image_one : (1 : Link R G).image φ = 1 := Link.ext (by simp)
@[simp] theorem image_inv : m⁻¹.image φ = (m.image φ)⁻¹ := Link.ext (by simp)
@[simp] theorem image_push : (m.push π).image φ = (m.image φ).push π := Link.ext (by simp)
@[simp] theorem image_inj : m.image φ = n.image φ ↔ m = n := by simp [Link.ext_iff]
@[simp] theorem push_one : (1 : Link R G).push π = 1 := Link.ext (by simp [one_def])
@[simp] theorem push_id : m.push (.id G) = m := Link.ext fun _ _ _ => map_id _ (m := measurable_id)
@[simp] theorem push_push (ρ : H →ₜ* K) : (m.push π).push ρ = m.push (ρ.comp π) := Link.ext fun _ _ _ => by simp only [push_apply, map_map]; rfl

def Comp (l m n : Link R G) : Prop := ∀ ⦃a b c⦄, a ⫫ b → a ⫫ c → b ⫫ c → IsMul (l a b) (m b c) (n a c)

theorem comp_of (ab : a ⫫ b) (ac : a ⫫ c) (bc : b ⫫ c) (h : IsMul (l a b) (m b c) (n a c)) : Comp l m n := fun a' b' c' ab' ac' bc' => by
  obtain ⟨g, rfl, rfl⟩ := Frame.exists_perm₂ ab ab'
  obtain ⟨k, e, rfl⟩ := Frame.exists_perm₁ ((ac.prod bc).symm.smul g) (ac'.prod bc').symm
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  rw [← e.1, ← e.2]; simpa only [← smul, isMul_iff, commute_smul, ← Label.smul_mul, smul_left_cancel_iff] using h

@[simp] theorem comp_image : Comp (l.image φ) (m.image φ) (n.image φ) ↔ Comp l m n := by simp [Comp]

open Classical in
instance instMul : Mul (Link R G) := ⟨fun l m => if h : ∃ n, Comp l m n then h.choose else 1⟩

namespace Comp

theorem unique (h : Comp l m n) (k : Comp l m p) : n = p := Link.ext fun a c ac => by
  obtain ⟨b, f⟩ := Frame.exists_fresh (a, c); rw [apart_prod] at f
  exact (h f.1.symm ac f.2).eq.symm.trans (k f.1.symm ac f.2).eq

theorem eq (h : Comp l m n) : l * m = n := (dite_eq_left ⟨n, h⟩).trans (unique (Exists.choose_spec _) h)
theorem inv (h : Comp l m n) : Comp m⁻¹ l⁻¹ n⁻¹ := fun _ _ _ ab ac bc => (h bc.symm ac.symm ab.symm).inv
theorem div_left (h : Comp l m n) : Comp l⁻¹ n m := fun _ _ _ ab ac bc => (h ab.symm bc ac).div_left
theorem div_right (h : Comp l m n) : Comp n m⁻¹ l := fun _ _ _ ab ac bc => (h ac ab bc.symm).div_right
theorem image (h : Comp l m n) (φ : R →ₒ R') : Comp (l.image φ) (m.image φ) (n.image φ) := by simpa
theorem push (h : Comp l m n) (π : G →ₜ* H) : Comp (l.push π) (m.push π) (n.push π) := fun _ _ _ ab ac bc => (h ab ac bc).map π.toMonoidHom
  (m := (map_continuous π).measurable)

theorem exists_assoc (h : Comp l m p) (k : Comp m n q) : ∃ r, Comp p n r ∧ Comp l q r := by
  have key {a b c d : Frame} (ab : a ⫫ b) (ac : a ⫫ c) (ad : a ⫫ d) (bc : b ⫫ c) (bd : b ⫫ d) (cd : c ⫫ d) :
      (p a c).Commute (n c d) ∧ (l a b).Commute (q b d) ∧ p a c * n c d = l a b * q b d := by
    obtain ⟨x, e⟩ := h ab ac bc; obtain ⟨y, f⟩ := k bc bd cd
    have z : (l a b).Commute (n c d) := Apart.labels (by apart)
    rw [← e, ← f]; exact ⟨z.mul_left y, x.mul_right z, x.mul_assoc z y⟩
  obtain ⟨x, s, -⟩ := Frame.exists_family (Fin 4) (default : Frame)
  have s (i j) (h : i ≠ j := by decide) : x i ⫫ x j := s h
  have all {a c c' d : Frame} (ad : a ⫫ d) (ac : a ⫫ c) (cd : c ⫫ d) (ac' : a ⫫ c') (cd' : c' ⫫ d) : p a c * n c d = p a c' * n c' d := by
    obtain ⟨b, f⟩ := Frame.exists_fresh (a, c, c', d); simp only [apart_prod] at f
    exact (key f.1.symm ac ad f.2.1 f.2.2.2 cd).2.2.trans (key f.1.symm ac' ad f.2.2.1 f.2.2.2 cd').2.2.symm
  obtain ⟨r, e⟩ := exists_apply (s 0 3) (u := p (x 0) (x 2) * n (x 2) (x 3)) fun g e f => by
    simpa [e, f] using all (s 0 3) (e ▸ (s 0 2).smul g) (f ▸ (s 2 3).smul g) (s 0 2) (s 2 3)
  obtain ⟨u, v, w⟩ := key (s 0 1) (s 0 2) (s 0 3) (s 1 2) (s 1 3) (s 2 3)
  exact ⟨r, comp_of (s 0 2) (s 0 3) (s 2 3) ⟨u, e.symm⟩, comp_of (s 0 1) (s 0 3) (s 1 3) ⟨v, (e.trans w).symm⟩⟩

theorem assoc (h : Comp l m p) (k : Comp m n q) : Comp p n r ↔ Comp l q r :=
  let ⟨_, x, y⟩ := h.exists_assoc k; ⟨fun z => x.unique z ▸ y, fun z => y.unique z ▸ x⟩

end Comp

theorem exists_joint [Finite ι] {m : ι → ι → Link R G} (h : ∀ i j k, Comp (m i j) (m j k) (m i k)) {a : ι → Frame} (s : Pairwise (a · ⫫ a ·)) :
    ∃ P : Label R (ι → G), ∀ i j, i ≠ j → m i j (a i) (a j) = P.map fun x => x i * (x j)⁻¹ := by
  obtain e | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨const R 1, by simp⟩
  obtain ⟨b, f⟩ := Frame.exists_fresh a
  have k {i j} (n : i ≠ j) := h i j o (s n) (f.symm.apply i) (f.symm.apply j)
  obtain ⟨P, e⟩ := exists_pi (fun i => m i o (a i) b) fun i j => by
    obtain rfl | n := eq_or_ne j i
    exacts [.refl _, (k n).commute_right]
  exact ⟨P, fun i j n => by simp [← (k n).div_right.eq, ← e]⟩

def reframe (m : Link R G) (f f' : Frame →[Sym] Frame) : Link R G := of fun a b => m (f a) (f' b)

@[simp] theorem reframe_apply {f f'} (h : a ⫫ b) : m.reframe f f' a b = m (f a) (f' b) := of_apply h

theorem Comp.reframe (h : Comp l m n) (f f' f'') : Comp (l.reframe f f') (m.reframe f' f'') (n.reframe f f'') := fun a b c ab ac bc => by
  simp only [reframe_apply, ab, ac, bc]; apply h <;> apart

@[simp] theorem reframe_id : m.reframe (.id _) (.id _) = m := Link.ext (by simp +contextual)

def prod (m : Link R G) (m' : Link R H) : Link R (G × H) := of fun a b => (m a.fst b.fst).pair (m' a.snd b.snd)

variable {l' m' n' : Link R H}

@[simp] theorem prod_apply (h : a ⫫ b) : m.prod m' a b = (m a.fst b.fst).pair (m' a.snd b.snd) := of_apply h
@[simp] theorem image_prod : (m.prod m').image φ = (m.image φ).prod (m'.image φ) := Link.ext (by simp +contextual)

theorem Comp.prod (h : Comp l m n) (k : Comp l' m' n') : Comp (l.prod l') (m.prod m') (n.prod n') := fun a b c ab ac bc => by
  simp only [prod_apply, ab, ac, bc]
  refine (h ?_ ?_ ?_).pair (k ?_ ?_ ?_) (Apart.labels ?_) (Apart.labels ?_) (Apart.labels ?_) (Apart.labels ?_) <;> apart

end Link
end GaussianFoundations.Laurent
