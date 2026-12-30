import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory

universe u v

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Cech

section

variable {L : Type u} {M : Type v} [AddCommGroup M]

def sd {a : ℕ} (f : (Fin (a + 1) → L) → M) (l : Fin (a + 2) → L) : M :=
  ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • f fun k => l (i.succAbove k)

def cons {a : ℕ} (y : L) (l : Fin a → L) : Fin (a + 1) → L := Fin.cons y l

theorem sd_cons {a : ℕ} (f : (Fin (a + 2) → L) → M) (y : L) (l : Fin (a + 2) → L) :
    sd f (cons y l) = f l - sd (fun m => f (cons y m)) l := by
  have e : ∀ i : Fin (a + 2), (fun k => cons y l (i.succ.succAbove k)) = cons y fun k => l (i.succAbove k) := fun i => by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Fin.succ_succAbove_zero]; rfl
    · rw [Fin.succ_succAbove_succ]; rfl
  have e₀ : (fun k => cons y l ((0 : Fin (a + 3)).succAbove k)) = l := by
    funext k
    rw [Fin.succAbove_zero]; rfl
  unfold sd
  rw [Fin.sum_univ_succ, e₀, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [e, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

theorem sd_zero (f : (Fin 1 → L) → M) (l : Fin 2 → L) : sd f l = (f fun _ => l 1) - f fun _ => l 0 := by
  have e₀ : (fun k => l ((0 : Fin 2).succAbove k)) = fun _ => l 1 := funext fun k => by rw [Subsingleton.elim k 0]; rfl
  have e₁ : (fun k => l ((1 : Fin 2).succAbove k)) = fun _ => l 0 := funext fun k => by rw [Subsingleton.elim k 0]; rfl
  unfold sd
  rw [Fin.sum_univ_two, e₀, e₁]
  simp [sub_eq_add_neg]

theorem sd_sd : ∀ {a : ℕ} (f : (Fin (a + 1) → L) → M) (l : Fin (a + 3) → L), sd (sd f) l = 0
  | 0, f, l => by
    obtain ⟨y, m, rfl⟩ : ∃ y m, l = cons y m := ⟨l 0, Fin.tail l, (Fin.cons_self_tail l).symm⟩
    rw [sd_cons, sd_zero, sd_zero, sd_zero, sd_zero]
    exact sub_eq_zero.2 (sub_sub_sub_cancel_right _ _ (f fun _ => y)).symm
  | a + 1, f, l => by
    obtain ⟨y, m, rfl⟩ : ∃ y m, l = cons y m := ⟨l 0, Fin.tail l, (Fin.cons_self_tail l).symm⟩
    have e : ∀ g g' : (Fin (a + 2) → L) → M, sd (fun n => g n - g' n) m = sd g m - sd g' m := fun g g' => by
      simp only [sd, smul_sub, Finset.sum_sub_distrib]
    rw [sd_cons, funext (sd_cons f y), e, sd_sd, sub_zero, sub_self]

theorem eq_sd {a : ℕ} {f : (Fin (a + 2) → L) → M} (h : ∀ l, sd f l = 0) (y : L) (l : Fin (a + 2) → L) :
    sd (fun m => f (cons y m)) l = f l :=
  (sub_eq_zero.1 ((sd_cons f y l).symm.trans (h _))).symm

theorem eq_const {f : (Fin 1 → L) → M} (h : ∀ l, sd f l = 0) (y : L) (l : Fin 1 → L) : (f fun _ => y) = f l := by
  have := sub_eq_zero.1 ((sd_zero f (cons y l)).symm.trans (h _))
  exact this.symm.trans (congrArg f (funext fun k => by rw [Subsingleton.elim k 0]; rfl))

end

section

variable {C : Type 1} [Category.{0} C] {J : Type} [Category.{0} J] {Y P : C ⥤ Type}

def mk (s : J ⥤ C) (x : ∀ i, P.obj (s.obj i)) (e : ∀ {i j} (u : i ⟶ j), P.map (s.map u) (x i) = x j) : J ⥤ P.Elements where
  obj i := P.elementsMk (s.obj i) (x i)
  map u := ⟨s.map u, e u⟩
  map_id i := Functor.Elements.hom_ext (s.map_id i)
  map_comp u w := Functor.Elements.hom_ext (s.map_comp u w)

theorem mk_congr (M : C → Type) (l : J) (φ : ∀ t : J ⥤ P.Elements, M (t.obj l).1) (s : J ⥤ C) (x x' : ∀ i, P.obj (s.obj i))
    (e : ∀ {i j} (u : i ⟶ j), P.map (s.map u) (x i) = x j) (e' : ∀ {i j} (u : i ⟶ j), P.map (s.map u) (x' i) = x' j) (h : x = x') :
    @Eq (M (s.obj l)) (φ (mk s x e)) (φ (mk s x' e')) := by
  subst h
  rfl

structure Lift (v : Y ⟶ P) (t : J ⥤ P.Elements) where
  y : ∀ i, Y.obj (t.obj i).1
  nat : ∀ {i j} (u : i ⟶ j), Y.map (t.map u).1 (y i) = y j
  lies : ∀ i, v.app _ (y i) = (t.obj i).2

theorem Lift.nonempty (v : Y ⟶ P) (onto : ∀ c, Function.Surjective (v.app c)) {q : ℕ} (t : Fin (q + 1) ⥤ P.Elements) :
    Nonempty (Lift v t) := by
  obtain ⟨y, hy⟩ := onto _ (t.obj 0).2
  refine ⟨⟨fun i => Y.map (t.map (homOfLE (Fin.zero_le i))).1 y, fun {i j} u => ?_, fun i => ?_⟩⟩
  · rw [← Functor.map_comp_apply, ← CategoryOfElements.comp_val, ← t.map_comp]
    rfl
  · rw [NatTrans.naturality_apply, hy]
    exact (t.map _).2

end

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A} {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S}

def alt {n : ℕ} (φ : Fin n → M.Hom N) : M.Hom N where
  f := ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (φ i).f
  comm g x := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, SemilinearOperatorModule.Hom.comm]

theorem alt_f {n : ℕ} (φ : Fin n → M.Hom N) (x : M.X) : (alt φ).f x = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (φ i).f x := by
  simp only [alt, LinearMap.sum_apply, LinearMap.smul_apply]

theorem map_alt {n : ℕ} (φ : Fin n → M.Hom N) {G : Type*} [AddCommGroup G] (e : N.X →+ G) (x : M.X) :
    e ((alt φ).f x) = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • e ((φ i).f x) := by
  simp only [alt_f, map_sum, map_zsmul]

theorem alt_mem {n : ℕ} (φ : Fin n → M.Hom N) {W : Submodule A N.X} {x : M.X} (h : ∀ i, (φ i).f x ∈ W) : (alt φ).f x ∈ W := by
  rw [alt_f]
  exact sum_mem fun i _ => zsmul_mem (h i) _

theorem alt_d {n : ℕ} {K K' : Cx.{u} S} (φ : ∀ q, Fin n → (K.X q).Hom (K'.X q))
    (h : ∀ q i x, (φ (q + 1) i).f ((K.d q).f x) = (K'.d q).f ((φ q i).f x)) (q : ℕ) (x : (K.X q).X) :
    (alt (φ (q + 1))).f ((K.d q).f x) = (K'.d q).f ((alt (φ q)).f x) := by
  simp only [alt_f, map_sum, map_zsmul, h]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Cech
