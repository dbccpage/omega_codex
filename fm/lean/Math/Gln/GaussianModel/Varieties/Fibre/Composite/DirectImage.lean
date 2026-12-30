import Gln.GaussianModel.Varieties.Fibre.Composite.FourfoldSections
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts
import Gln.GaussianModel.Varieties.Fibre.Generic.MarkIdeals

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open RamanujanBound RamanujanBound.Variety TensorProduct Module Finset Contract Function GaussianCohomology GaussianFoundations.Laurent
open GaussianVarieties.Class (toRing)

variable {F R α β ι : Type} [Ring F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ι] {S S' T : Blocks}

section
variable {Y Y' : Variety Qbar} [e : Embedded Y S] [Embedded Y' S']

variable (Y) in
def val (l : Dual Qbar R) : R ⊗[Qbar] S.Ring →ₗ[Qbar] Y.A := (toRing Y).symm.toLinearMap ∘ₗ Marked.slice l

theorem mem_iff_val {V : Submodule Qbar S.Ring} {x} : x ∈ V.baseChange R ↔ ∀ l, toRing Y (val Y l x) ∈ V := by simp [val, Marked.mem_baseChange]

variable (Y) in
theorem val_ext {x y : R ⊗[Qbar] S.Ring} : x = y ↔ ∀ l, val Y l x = val Y l y := by simpa [sub_eq_zero] using mem_iff_val (Y := Y) (V := ⊥) (x := x - y)

@[simp] theorem val_mul (l) (x : R ⊗[Qbar] S.Ring) (y) : val Y l (x * 1 ⊗ₜ toRing Y y) = val Y l x * y := by simp [val, Marked.slice_mul]

variable (R) in
def withCoefs (f : Y.A →ₗ[Qbar] Y'.A) : R ⊗[Qbar] S.Ring →ₗ[R] R ⊗[Qbar] S'.Ring := ((toRing Y').toLinearMap ∘ₗ f ∘ₗ (toRing Y).symm.toLinearMap).baseChange R

theorem val_over (f : Y.A →ₗ[Qbar] Y'.A) (l x) (c : R) : val Y' l (withCoefs R f x * c ⊗ₜ 1) = f (val Y l (x * c ⊗ₜ 1)) :=
  x.inductionOn (by simp [val, withCoefs]) fun _ _ a b => by simp only [map_add, add_mul, a, b]

def comb (θ : F →ₗ[Qbar] R) (c : α → F) (s : Row R α S) : R ⊗[Qbar] S.Ring := ∑ a, s a * θ (c a) ⊗ₜ 1

def HoldsIn {J : Type} (θ : F →ₗ[Qbar] R) (I : J → Ideal Y.A) (W : Set (J × (α → F))) (s : Row R α S) : Prop := ∀ c ∈ W, ∀ l, val Y l (comb θ c.2 s) ∈ I c.1

variable (Y) in
def Holds (θ : F →ₗ[Qbar] R) (u : S.ι → ℕ) : Problem S F α → Row R α S → Prop := HoldsIn θ fun m : S.Mark => (m.ideal u).map e.reduce

variable {θ : F →ₗ[Qbar] R} {u : S.ι → ℕ}

variable (Y) in
theorem mem_sol_iff {W : Problem S F α} {g s} : s ∈ (W.map θ).sol u g ↔ (∀ a l, val Y l (s a) ∈ Y.deg (e.degree g)) ∧ Holds Y θ u W s := by
  simp only [Problem.mem_sol, Problem.map, Set.forall_mem_image, mem_iff_val (Y := Y), Submodule.restrictScalars_mem, toRing_mem, ← Class.map_toRing (X := Y)]
  exact and_congr (forall₂_congr fun _ _ => (toRing Y).injective.mem_set_image) .rfl

omit e in
theorem comb_smul (c : α → F) (k : ι → Qbar) (s : Row R (α × ι) S) : comb θ (fun r => k r.2 • c r.1) s = ∑ r, k r • comb θ c (s ⟨·, r⟩) := by
  simp [comb, Fintype.sum_prod_type_right, smul_sum, ← smul_tmul']

theorem holds_sliced {J : Type} {I : J → Ideal Y.A} {W} {s : Row R (α × ι) S} :
    HoldsIn θ I (sliced W) s ↔ ∀ c ∈ W, ∀ l, ∀ k ∈ c.2, ∑ r, k r • val Y l (comb θ c.1.2 (s ⟨·, r⟩)) ∈ I c.1.1 := by
  refine (Set.iUnion₂_subset_iff (t := {c : _ × _ | ∀ l, val Y l (comb θ c.2 s) ∈ I c.1})).trans (forall₂_congr fun c _ => Set.forall_mem_image.trans ?_)
  simp only [Set.mem_ofPred, comb_smul, map_sum, map_smul]
  exact ⟨fun h l k m => (Submodule.span_le (p := .comap (Fintype.linearCombination Qbar fun r => val Y l (comb θ c.1.2 (s ⟨·, r⟩))) ((I c.1.1).restrictScalars Qbar))).2
    (fun _ m => h m l)
    ((exists_gens c.2).choose_spec.2.le (Submodule.subset_span m)), fun h k m l => h l k ((exists_gens c.2).choose_spec.1 m)⟩

variable (Y) in
theorem mark_zero (pos : ∀ k, 0 < u k) : (Blocks.Mark.zero.ideal u).map e.reduce = ⊥ := by ext; rw [← toRing_mem, Blocks.Mark.map_zero pos]; simp

end

variable (S S' T) in
abbrev Four := (S.prod T).prod (T.prod S')

variable (T) in
abbrev join {B : Type} (a : (S.prod S').ι → B) (d d' : B) : (Four S S' T).ι → B := Sum.elim (Sum.elim (a <| .inl ·) fun _ => d) (Sum.elim (fun _ => d') (a <| .inr ·))

def outside (m : (Four S S' T).Mark) : (S.prod S').Mark | .inl i => m (.inl (.inl i)) | .inr i => m (.inr (.inr i))

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {Z : Variety A} [e : Embedded Z T] [Jets.Base Z] {tw : ℕ → ℤ} {c d d' : ℕ}
  (X X' C : Variety Qbar) [Embedded X S] [Embedded X' S'] [e' : Embedded C T] (B : Chain Z 1 tw c)

variable {X X'} in
theorem glue_mem_iff {m : (Four S S' T).Mark} {u} {f : Index Z 1 d × Index Z 1 d' → (X.prod X').A} : glue C f ∈ (m.ideal (join T u 1 1)).map Embedded.reduce ↔
    ∀ k ∈ annihilatingForms₃ Z (m <| .inl <| .inr ·) d, ∀ k' ∈ annihilatingForms₃ Z (m <| .inr <| .inl ·) d', ∑ p, (k p.1 * k' p.2) • f p ∈ ((outside m).ideal u).map Embedded.reduce := by
  have l {X X' Y Y' : Variety Qbar} (f : Map Y X) (g : Map Y' X') [f.Linear] [g.Linear] : (f.prodMap g).ring.comp (X.fst X').ring = (Y.fst Y').ring.comp f.ring ∧
      (f.prodMap g).ring.comp (X.snd X').ring = (Y.snd Y').ring.comp g.ring := 
    ⟨RingHom.ext (Jets.pair_fst (f.comp (Y.fst Y')) (g.comp (Y.snd Y'))), RingHom.ext (Jets.pair_snd (f.comp (Y.fst Y')) (g.comp (Y.snd Y')))⟩
  have := sum_mem_iff (((outside m).ideal u).map Embedded.reduce) ((Blocks.Mark.ideal (S := T) (m <| .inl <| .inr ·) 1).map e'.reduce)
    ((Blocks.Mark.ideal (S := T) (m <| .inr <| .inl ·) 1).map e'.reduce) ((e.change e').ring <| basis Z 1 d ·) ((e.change e').ring <| basis Z 1 d' ·) f
  refine .trans (.of_eq (congrArg (glue C f ∈ ·) ?_)) (this.trans ?_)
  · simp only [mark_prod, Ideal.map_sup, Ideal.map_map, l]
    exact (congrArg (_ ⊔ ·) (sup_comm ..)).trans (sup_sup_sup_comm ..)
  simp only [mem_killers (C := C), forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun _ => forall_comm

def spread : Row R (α × B.Middle d d') (S.prod S') →ₗ[R] B.V 1 → Row R α (Four S S' T) := .pi fun v => .pi fun a =>
  ∑ p, withCoefs R (.mulRight Qbar ((mid X X' C).ring (vector C p)) ∘ₗ (ends X X' C).alg.toLinearMap) ∘ₗ .proj (a, v, p)

def onFour {ι κ : Type} (f : Matrix ι κ (Z.prod Z).A) : Matrix ι κ (four X X' C).A := f.map ((mid X X' C).ring.comp (change₂ Z C).ring)

variable {X X' C B} {s : Row R (α × B.Middle d d') (S.prod S')} {θ : F →ₗ[Qbar] R}

omit [Fintype α] in
theorem val_spread_mul (l v a) (r : R) : val _ l (spread X X' C B s v a * r ⊗ₜ 1) = glue C fun p => val (X.prod X') l (s (a, v, p) * r ⊗ₜ 1) := by
  simp only [spread, LinearMap.pi_apply, LinearMap.sum_apply, sum_mul, map_sum, LinearMap.comp_apply, val_over]; rfl

omit [Fintype α] in
theorem val_spread (l v a) : val _ l (spread X X' C B s v a) = glue C fun p => val (X.prod X') l (s (a, v, p)) := by
  simpa only [← Algebra.TensorProduct.one_def, mul_one] using val_spread_mul (X := X) (X' := X') (C := C) (s := s) l v a 1

theorem val_comb (l v) (f : α → F) : val _ l (comb θ f (spread X X' C B s v)) = glue C fun p => val (X.prod X') l (comb θ f (s ⟨·, v, p⟩)) := by
  simp only [comb, map_sum, val_spread_mul, glue, sum_mul]; exact sum_comm

variable (s) in
def SatisfiesEquations : Prop := ∀ a, ∀ k ∈ B.equations d d', ∑ r, k r • s (a, r) = 0

omit [Fintype α] in
theorem satisfiesEquations_iff : SatisfiesEquations s ↔ times (onFour X X' C (B.d 0)) (spread X X' C B s) = 0 := by
  have (w : B.V 0) (a l) : val (four X X' C) l (times (onFour X X' C (B.d 0)) (spread X X' C B s) w a) = ∑ r : B.Middle d d', (ends X X' C).ring (val _ l (s (a, r))) *
      (mid X X' C).ring ((change₂ Z C).ring (B.d 0 r.1 w * (basis Z 1 d r.2.1).1 ⊗ₜ (basis Z 1 d' r.2.2).1)) := by
    rw [times_apply, map_sum, Fintype.sum_prod_type]
    simp only [val_mul, val_spread, glue, sum_mul, map_mul, change_tmul, mul_assoc, mul_comm ((mid ..).ring (vector ..))]; rfl
  simp only [funext_iff, val_ext (four X X' C), val_ext (X.prod X'), Pi.zero_apply, map_zero, this, sum_eq_zero_iff, SatisfiesEquations, Chain.equations, Set.forall_mem_range, map_sum, map_smul]
  exact ⟨fun h w a l φ ψ => h a (w, φ, ψ) l, fun h a w l => h ..⟩

variable (R X X' C B) in
def Through (V : Problem (Four S S' T) F α) (W : Problem (S.prod S') F (α × B.Middle d d')) : Prop := ∀ θ : F →ₗ[Qbar] R, θ 1 = 1 → ∀ u s, (∀ k, 0 < u k) →
  (Holds (X.prod X') θ u W s ↔ (∀ v, Holds (four X X' C) θ (join T u 1 1) V (spread X X' C B s v)) ∧ SatisfiesEquations s)

theorem through_sliced [DecidableEq α] {V : Problem (Four S S' T) F α} {W : Set (((S.prod S').Mark × (α → F)) × Set (B.Middle d d' → Qbar))}
    (h : ∀ u (f : (α → F) → B.Middle d d' → (X.prod X').A), (∀ k, 0 < u k) →
    ((∀ c ∈ W, ∀ k ∈ c.2, ∑ r, k r • f c.1.2 r ∈ (Blocks.Mark.ideal c.1.1 u).map Embedded.reduce) ↔
      ∀ c ∈ V, ∀ v, glue C (f c.2 ⟨v, ·⟩) ∈ (c.1.ideal (join T u 1 1)).map Embedded.reduce)) :
    Through R X X' C B V (sliced (W ∪ .range fun p => ((.zero, Pi.single p 1), B.equations d d'))) := fun θ one u s pos => by
  refine holds_sliced.trans (Set.union_subset_iff.trans (and_congr ?_ (Set.range_subset_iff.trans (forall_congr' fun a => ?_))))
  · replace h (l) := h u (fun c r => val _ l (comb θ c (s ⟨·, r⟩))) pos
    simp only [Holds, HoldsIn, val_comb]
    exact ⟨fun k v c m l => (h l).1 (fun c m => k m l) c m v, fun k c m l => (h l).2 (fun c m v => k v c m l) c m⟩
  have (x : Row R α (S.prod S')) : comb θ (Pi.single a 1) x = x a * θ 1 ⊗ₜ 1 := by simp [comb, Pi.single_apply, apply_ite θ, ite_tmul]
  change (∀ l, ∀ k ∈ B.equations d d', ∑ r, k r • val _ l (comb θ (Pi.single a 1) _) ∈ (Blocks.Mark.zero.ideal u).map _) ↔ _
  simp only [this, one, ← Algebra.TensorProduct.one_def, mul_one, mark_zero _ pos, Ideal.mem_bot, val_ext (X.prod X'), map_sum, map_smul, map_zero]
  exact ⟨fun h k m l => h l k m, fun h l k m => h k m l⟩

variable (R X X' C B d d') in
theorem through_comp (ψ : Problem (S.prod T) F α) (φ : Problem (T.prod S') F β) : Through R X X' C B (ψ.outer φ) (B.comp d d' ψ φ) := by
  classical
  have key {d d' : ℕ} (m) (I : Ideal (X.prod X').A) (f : B.V 1 → Index Z 1 d → Index Z 1 d' → _) :
      (∀ k : B.V 1 → Index Z 1 d' → _, (∀ v q, k v q ∈ annihilatingForms₃ Z m d) → ∑ v, ∑ q, ∑ p, k v q p • f v p q ∈ I) ↔
        ∀ v, ∀ k ∈ annihilatingForms₃ Z m d, ∀ k' ∈ annihilatingForms₃ Z .zero d', ∑ q, ∑ p, (k p * k' q) • f v p q ∈ I := by
    refine ⟨fun h v k a k' _ => ?_, fun h k a => sum_mem fun v _ => sum_mem fun q _ => ?_⟩
    · obtain ⟨φ, a, b⟩ := a
      simpa [mul_comm] using h (fun w q => (if w = v then k' q else 0) • k) fun w q => ⟨(if w = v then k' q else 0) • φ, fun f m => mul_eq_zero_of_right _ (a f m), fun p => congrArg (_ * ·) (b p)⟩
    · simpa [Jets.coord_self] using h v _ (a v q) _ ((mem_killers (C := C)).2 ⟨extendForm C (Jets.coord (basis Z 1 d') q), by simp [mark_zero C (u := 1)], rfl⟩)
  refine through_sliced fun u f _ => Set.union_subset_iff.trans (.trans (and_congr ?_ ?_) Set.union_subset_iff.symm) <;>
    refine Set.image2_subset_iff.trans (.trans (forall₄_congr fun c _ b _ => ?_) Set.image2_subset_iff.symm) <;> refine .trans ?_ (forall_congr' fun _ => glue_mem_iff C).symm
  · rw [show outside (c.1.inl (T.prod S')) = .inl S' (c.1 <| .inl ·) from funext (Sum.rec (fun _ => rfl) fun _ => rfl)]
    change (∀ k, _ → ∑ r : B.Middle d d', _ ∈ _) ↔ _
    simp only [Fintype.sum_prod_type (α₁ := B.V 1), Fintype.sum_prod_type_right (α₁ := Index ..)]
    refine .trans ?_ (key _ _ fun v p q => f _ (v, p, q))
    exact ⟨fun h k => h fun r => k r.1 r.2.2 r.2.1, fun h k => h fun v q p => k (v, p, q)⟩
  · rw [show outside (c.1.inr (S.prod T)) = .inr S (c.1 <| .inr ·) from funext (Sum.rec (fun _ => rfl) fun _ => rfl)]
    change (∀ k, _ → ∑ r : B.Middle d d', _ ∈ _) ↔ _
    simp only [Fintype.sum_prod_type]
    refine .trans ?_ ((key (c.1 <| .inl ·) (((Blocks.Mark.inr S (c.1 <| .inr ·)).ideal u).map Embedded.reduce)
      fun v q p => f (fun p => if p.1 = b then c.2 p.2 else 0) (v, p, q)).trans ?_)
    · exact ⟨fun h k => h fun r => k r.1 r.2.1 r.2.2, fun h k => h fun v p q => k (v, p, q)⟩
    exact ⟨fun h v k a k' b => by simpa only [mul_comm] using h v k' b k a, fun h v k a k' b => by simpa only [mul_comm] using h v k' b k a⟩

end GaussianVarieties.Fibre.Generic
