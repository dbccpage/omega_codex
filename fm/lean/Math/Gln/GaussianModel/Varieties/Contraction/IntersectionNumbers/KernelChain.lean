import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.PairingLeftAdjoint
import Gln.GaussianModel.Varieties.Jets.ThickDiagonalColumns

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound Function Finset TensorProduct Matrix
open Jets (Idx)

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} {S : Blocks} {X : Variety A} [e : Embedded X S] [Jets.Base X] {u : S.ι → ℕ}

theorem splits_left {Y : Variety A} {σ ι κ μ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] {x : Y.System σ} {c a₂ a₁ a₀} {f : Matrix ι κ _}
    {g : Matrix κ μ _} (s : x.scale.Splits c a₂ a₁ a₀ f g) : ∃ k : Matrix (σ × ι) ι _, x.scale.Splits c (a₂ - c) a₂ a₁ k f := by
  classical
  choose h' h _ m eq using s.out
  have z j : (x.scale.pow ι j c - f * h j) * f = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, eq_sub_of_add_eq' (eq j), Matrix.mul_sub, ← Matrix.mul_assoc, s.zero]; ext; simp [Jets.Scale.pow, mul_comm]
  refine ⟨.of fun p => (x.scale.pow ι p.1 c - f * h p.1) p.2, fun p i => sub_mem ?_ (by simpa using s.left.mul (m p.1) p.2 i), s.left, Matrix.ext fun p => congrFun₂ (z p.1) p.2,
    fun j => ⟨h j, .of fun i => Pi.single (j, i) 1, m j, fun i p => ?_, by ext; simp [Matrix.mul_apply, Pi.single_apply]⟩⟩
  · rw [Jets.Scale.pow, diagonal_apply]; split; exacts [(congrArg Y.deg (by simp)).le (SetLike.pow_mem_graded c (x.mem p.1)), zero_mem _]
  · rw [of_apply, Pi.single_apply]; split; exacts [(congrArg Y.deg (by simp)).le Y.one_mem, zero_mem _]

def evalFst (φ : Dual A X.A) : X.A ⊗[A] X.A →ₗ[A] X.A := Jets.evalFst φ
def evalSnd (φ : Dual A X.A) : X.A ⊗[A] X.A →ₗ[A] X.A := Jets.evalSnd φ

@[simp] theorem evalFst_tmul (φ) (x y : X.A) : evalFst φ (x ⊗ₜ y) = φ x • y := rfl
@[simp] theorem evalSnd_tmul (φ) (x y : X.A) : evalSnd φ (x ⊗ₜ y) = φ y • x := rfl

def IsChain {β : Type} [Fintype β] (J : ℕ → Ideal (X.A ⊗[A] X.A)) (b : β → X.A) : ∀ l : ℕ, ((Fin l → β) → X.A ⊗[A] X.A) → Prop
  | 0, f => ∀ w, f w ∈ J 0
  | l + 1, f => ∀ φ : Dual A X.A, (∀ w, ∑ p, evalSnd φ (f (Fin.cons p w)) ⊗ₜ b p ∈ J (l + 1)) ∧ IsChain J b l fun w => ∑ p, b p ⊗ₜ evalFst φ (f (Fin.cons p w))

theorem isChain_iff {β : Type} [Fintype β] {J s} {b : β → X.deg (s + s)} {l f} : Jets.IsChain J b l f ↔ IsChain (X := X) J (b ·) l f := by
  have (x y : X.A) : (X.fst X).ring x * (X.snd X).ring y = x ⊗ₜ[A] y := (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp)
  induction l with | zero => rfl | succ l h => simp only [Jets.IsChain, h, this]; rfl

theorem isChain_mul {β : Type} [Fintype β] {J} {b : β → X.A} {l f} (h : IsChain J b l f) (x y : X.A) : IsChain J b l fun w => x ⊗ₜ[A] y * f w := by
  induction l generalizing x y with
  | zero => exact fun w => Ideal.mul_mem_left _ _ (h w)
  | succ l ih =>
    refine fun φ => ⟨fun w => ?_, ?_⟩
    · have k (z : X.A ⊗[A] X.A) : evalSnd φ (x ⊗ₜ y * z) = x * evalSnd (φ ∘ₗ .mulLeft A y) z := by induction z <;> simp [mul_add, *]
      simpa [k, mul_sum] using Ideal.mul_mem_left _ (x ⊗ₜ 1) ((h (φ ∘ₗ .mulLeft A y)).1 w)
    · have k (z : X.A ⊗[A] X.A) : evalFst φ (x ⊗ₜ y * z) = y * evalFst (φ ∘ₗ .mulLeft A x) z := by induction z <;> simp [mul_add, *]
      simpa [k, mul_sum] using ih (h _).2 1 y

theorem isChain_sum {β ι : Type} [Fintype β] [Fintype ι] {J} {b : β → X.A} {l} {f : ι → _} (c : ι → A) (h : ∀ i, IsChain J b l (f i)) :
    IsChain J b l fun w => ∑ i, c i • f i w := by
  induction l with
  | zero => exact fun w => sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (h i w)
  | succ l ih =>
    refine fun φ => ⟨fun w => ?_, ?_⟩
    · simpa [sum_tmul, smul_tmul', smul_sum, sum_comm (γ := ι)] using sum_mem fun i (_ : i ∈ univ) => Submodule.smul_of_tower_mem _ (c i) ((h i φ).1 w)
    · simpa [tmul_sum, smul_sum, sum_comm (γ := ι)] using ih fun i => (h i φ).2

@[elab_as_elim] theorem tens₂_induction {B T : Type} [Ring B] [Algebra A B] [Ring T] [Algebra A T] {H : Submodule A B} {K : Submodule A T} {P : B ⊗[A] T → Prop} {x}
    (m : x ∈ tens₂ H K) (zero : P 0) (tmul : ∀ b ∈ H, ∀ t ∈ K, P (b ⊗ₜ t)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  Submodule.iSup_induction (motive := P) _ m (fun b _ ⟨t, k, e⟩ => e ▸ tmul b b.2 t k) zero add

theorem comm_mem_thick {f : X.A ⊗[A] X.A} (h : f ∈ e.thick u) : TensorProduct.comm A _ _ f ∈ e.thick u := by
  convert! Jets.swap_mem_thick X h using 1
  clear h; induction f with
  | add _ _ a b => rw [map_add, a, b]; exact (map_add ..).symm
  | tmul x y => exact ((Algebra.TensorProduct.tmul_mul_tmul 1 y x 1).trans (by simp)).symm

variable (X u) in
theorem exists_dual (d) : ∃ φ : _ → Dual A X.A, ∀ p q, φ p (basis X u d q) = if p = q then 1 else 0 :=
  ⟨fun p => (basis X u d).coord p ∘ₗ (X.O.proj _).codRestrict _ (X.O.proj_mem _), fun p q =>
    (congrArg ((basis X u d).coord p) (Subtype.ext (X.O.proj_of_mem (basis X u d q).2))).trans (by simp [Finsupp.single_apply, eq_comm])⟩

namespace Ord
variable (m d : ℕ) (E : Ord X)

@[reducible] def bundle : ℕ → Ord X
  | 0 => E.omega d
  | l + 1 => (bundle l).omega m

theorem bundle_eq (l) : E.bundle m d l = (List.replicate l m ++ [d]).foldr (fun d E => E.omega d) E := by
  induction l with | zero => rfl | succ l h => exact congrArg (omega · m) h

variable (u) in
@[reducible] def letters : ∀ l, (Fin l → Index X u m) × Index X u d × Word X u E.word ≃ Word X u (E.bundle m d l).word
  | 0 => .uniqueProd ..
  | l + 1 => ((Fin.consEquiv fun _ => _).symm.prodCongr (.refl _)).trans ((Equiv.prodAssoc ..).trans (.prodCongr (.refl _) (letters l)))

variable {m d E} in
theorem mem_bundle (s : E.Splits u d) {l f} : f ∈ (E.bundle m d l).set u ↔
    (∀ v (φ : Dual A X.A), (fun i => ∑ p, φ (f (E.letters u m d l (v, p, i))) • (basis X u d p).1) ∈ E.set u) ∧
      ∀ i, IsChain (fun _ => e.thick u) (basis X u m ·) l fun v => ∑ p, f (E.letters u m d l (v, p, i)) ⊗ₜ[A] (basis X u d p).1 := by
  obtain ⟨F, -, eq, -⟩ := s
  have mem (c : _ → _ → A) : (fun i => ∑ p, c p i • (basis X u d p).1) ∈ E.set u ↔ _ ∈ F :=
    (and_iff_left fun _ => sum_mem fun p _ => Submodule.smul_mem _ _ (by simp)).symm.trans (Set.ext_iff.1 eq fun i => ∑ p, c p i • (basis X u d p).1)
  have sw m (g : _ → X.A) : ∑ q, g q ⊗ₜ[A] (basis X u m q).1 ∈ e.thick u ↔ ∑ q, (basis X u m q).1 ⊗ₜ[A] g q ∈ e.thick u := by
    constructor <;> exact fun h => by simpa using comm_mem_thick h
  induction l with
  | zero => exact and_congr (forall_const _).symm (forall_congr' fun _ => (sw ..).symm.trans (forall_const (Fin 0 → _)).symm)
  | succ l ih =>
    have k q v r : E.letters u m d (l + 1) (Fin.cons q v, r) = (q, E.letters u m d l (v, r)) := rfl
    obtain ⟨⟨φ, dual⟩, ψ, dual'⟩ := And.intro (exists_dual X u m) (exists_dual X u d)
    refine (and_congr_left' (forall_congr' fun _ => ih)).trans ?_
    simp only [← sw, IsChain, forall_and, Fin.forall_fin_succ_pi, k, and_assoc, mem]
    refine and_congr ⟨fun h q v χ => by simpa [dual] using h χ v (φ q), fun h χ v ξ => ?_⟩ (and_comm.trans (and_congr ⟨fun h i χ v => ?_, fun h => (E.letters u m d l).surjective.forall.2 fun i => ?_⟩
      (forall_comm.trans ?_)))
    · convert F.sum_mem fun q (_ : q ∈ univ) => F.smul_mem (ξ (basis X u m q)) (h q v χ) using 1
      ext; simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, sum_smul, smul_sum, smul_smul, smul_eq_mul, mul_comm (ξ _)]; exact sum_comm
    · convert Ideal.sum_mem _ fun p (_ : p ∈ univ) => (e.thick u).smul_of_tower_mem (χ (basis X u d p)) (h (E.letters u m d l (v, p, i))) using 1
      simpa only [map_sum (evalSnd χ), evalSnd_tmul, sum_tmul, ← smul_tmul', tmul_sum, smul_sum, tmul_smul] using sum_comm
    · simpa [dual'] using h i.2.2 (ψ i.2.1) i.1
    · exact forall₂_congr fun _ _ => .of_eq (congrArg _ (funext fun _ => by simpa [sum_tmul, tmul_sum, smul_tmul] using sum_comm))

end Ord

variable {tw : ℕ → ℤ} {c : ℕ}

def Chain.IsOmega (B : Chain X u tw c) (m l : ℕ) : Prop := ∃ σ : (Fin l → Index X u m) ≃ B.V 1, letI P (v : B.V 1 → _) := IsChain (fun _ => e.thick u) (basis X u m ·) l (v ∘ σ)
  (∀ i, P (B.d 1 i)) ∧ ∀ v, P v → v ᵥ* B.d 0 = 0

variable (X) in
theorem eventually_chain : ∀ᶠ a : ℕ in atTop, ∀ᶠ l in atTop, ∃ (tw : ℕ → ℤ) (c : ℕ) (C : ℕ → ℝ), tw 1 = a ∧ ∀ u : S.ι → ℕ, (∀ k, 0 < u k) →
    ∃ B : Chain X u tw c, B.IsOmega (a + a) l ∧ ∀ p, Fintype.card (B.V p) ≤ C p * S.vol (u ·) ^ l := by
  refine (Jets.splits_syzygy X).mono fun a h => h.mono fun l ⟨c, b, C, h⟩ => ?_
  obtain ⟨D, -, le⟩ := Fibre.exists_card_word X [a + a]
  let tw : ℕ → ℤ := Nat.rec b fun p _ => p.rec a fun p _ => p.rec (-b) fun _ t => t - c
  refine ⟨tw, c, fun p => ((S.prod S).width + 1) ^ p * max C (D ^ l), rfl, fun u pos => ?_⟩
  obtain ⟨ι, κ, f, g, s, l₂, l₀, im, ker⟩ := h (Jets.Size.const ⟨u, u, pos, le_rfl⟩) ⟨.of _, (basis X u (a + a)).map (.ofEq _ _ (congrArg _ (add_smul ..)))⟩
  simp only [isChain_iff] at im ker
  let T p := Σ ι κ μ : Idx, {d : Matrix ι κ _ × Matrix κ μ _ // ((Embedded.prod (e := e) (e' := e)).axes (Sum.elim u u)).scale.Splits c (tw (p + 2)) (tw (p + 1)) (tw p) d.1 d.2}
  let t : ∀ p, T p := Nat.rec ⟨ι, .of _, κ, (f, g), s⟩ fun _ t => ⟨.of _, t.1, t.2.1, (_, t.2.2.2.1.1), (splits_left t.2.2.2.2).choose_spec⟩
  refine ⟨⟨fun p => (t p).2.2.1, fun p => (t p).2.2.2.1.2, fun p => (t p).2.2.2.2⟩, ⟨.refl _, im, ker⟩, fun p => ?_⟩
  have v := (Fibre.vol_pos pos).le
  suffices ∀ i ∈ ({(t p).1, (t p).2.1, (t p).2.2.1} : Set Idx), Fintype.card i ≤ ((S.prod S).width + 1) ^ p * (max C (D ^ l) * S.vol (u ·) ^ l) from
    (this _ (by simp)).trans (mul_assoc ..).ge
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  induction p with
  | zero =>
    simp only [pow_zero, one_mul]
    refine ⟨by grw [← le_max_left]; exact l₂, ?_, by grw [← le_max_left]; exact l₀⟩
    grw [← le_max_right, ← mul_pow, ← show Fintype.card (Index X u (a + a)) ≤ D * S.vol (u ·) by simpa using le u pos]
    exact (Nat.cast_le.2 (Fintype.card_pi_const ..).le).trans (Nat.cast_pow ..).le
  | succ p h =>
    have up {n : ℕ} {x : ℝ} (h : n ≤ x) : n ≤ ((S.prod S).width + 1) * x := h.trans (le_mul_of_one_le_left (n.cast_nonneg.trans h) (by simp))
    rw [pow_succ', mul_assoc]
    exact ⟨by grw [← h.1]; exact mod_cast ((Fintype.card_prod ..).trans (congrArg (· * _) (Fintype.card_fin _))).le, up h.1, up h.2.1⟩

theorem Layout.exists_frame (L : Layout S G) (m d) (E : Ord X) (l) : letI 𝔣 := L.power (E.bundle m d l).word; letI 𝔤 := (L.power (.replicate l m)).mul (L.frame.mul (L.power E.word))
    ∃ τ : ∀ i, 𝔣.w i ≃ 𝔤.w i, ∀ i (x : G.Ω i), τ i (𝔣.head x) = 𝔤.head x ∧ 𝔣.tail x = 𝔤.tail x := by
  induction l with
  | zero => exact ⟨fun _ => (Equiv.punitProd _).symm, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ l h =>
    obtain ⟨τ, h⟩ := h
    exact ⟨fun i => (Equiv.prodCongr (.refl _) (τ i)).trans (Equiv.prodAssoc ..).symm, fun i x => ⟨congrArg (fun y : _ × _ => ((L.frame.head x, y.1), y.2)) (h i _).1, (h i _).2⟩⟩

theorem Chain.IsOmega.exists_equiv {B : Chain X u tw c} {m l d} (h : B.IsOmega m l) {E : Ord X} (s : E.Splits u (d : ℕ)) {ψ : _ → Dual A X.A}
    (sum : ∀ y ∈ X.deg (d • e.unit u), ∑ p, ψ p y • (basis X u d p).1 = y) : ∃ σ : B.V 1 × Index X u d × Word X u E.word ≃ Word X u (E.bundle m d l).word,
    (∀ f ∈ (E.bundle m d l).set u, (∀ v (φ : Dual A X.A), (fun i => ∑ p, φ (f (σ (v, p, i))) • (basis X u d p).1) ∈ E.set u) ∧
      ∀ i w, ∑ v, (∑ p, f (σ (v, p, i)) ⊗ₜ[A] (basis X u d p).1) * B.d 0 v w = 0) ∧
    ∀ x y (w : B.V 2 → A), (∀ z ∈ X.deg ((tw 1 - tw 2) • e.unit u), z • y ∈ E.deg u d) →
      (fun r => x * coef (ψ (σ.symm r).2.1) (y (σ.symm r).2.2) (∑ i, w i • B.d 1 i (σ.symm r).1)) ∈ (E.bundle m d l).set u := by
  obtain ⟨σ, im, ker⟩ := h
  refine ⟨(σ.symm.prodCongr (.refl _)).trans (E.letters u m d l), fun f k => ((Ord.mem_bundle s).1 k).imp (fun h _ => h _) fun h i => congrFun (ker _ (by simpa [comp_def] using h i)),
    fun x y w mem => (Ord.mem_bundle s).2 ?_⟩
  have deg v := sum_mem fun i (_ : i ∈ univ) => Submodule.smul_mem _ (w i) ((B.splits 1).right i v)
  replace im := isChain_sum w im
  generalize hf : (fun v => ∑ i, w i • B.d 1 i v) = f
  simp only [Function.comp_def, congrFun hf] at deg im ⊢
  have k v i : ∑ p, (x * coef (ψ p) (y i) (f v)) ⊗ₜ[A] (basis X u d p).1 = x ⊗ₜ y i * f v :=
    tens₂_induction (deg v) (by simp) (fun a _ z m => by simp [smul_tmul, ← tmul_sum, mul_comm (y i), sum (z * y i) (by simpa using (mem z m).2 i), -tmul_smul])
      fun _ _ a b => by simp only [map_add, mul_add, add_tmul, sum_add_distrib, a, b]
  refine ⟨fun v φ => ?_, fun i => by simpa [k] using isChain_mul im x (y i)⟩
  obtain ⟨F, -, eq, -⟩ := s
  have : (fun i => evalFst φ (x ⊗ₜ y i * f (σ v))) ∈ F := tens₂_induction (deg (σ v)) (by simp only [mul_zero, map_zero]; exact F.zero_mem)
    (fun a _ z m => Set.mem_of_eq_of_mem (by ext; simp [mul_comm (y _)]) (F.smul_mem (φ (x * a)) (eq.le (mem z m)))) fun _ _ a b => by simpa [mul_add] using! add_mem a b
  simpa [← k] using (eq.ge this).1

end GaussianVarieties.Contract
