import Gln.GaussianModel.Varieties.Product.DirectImage

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent Filter Topology TensorProduct Module Function Marked
open Omega (rows axis)
open Fintype (card)

structure Projection (S T : Blocks) where
  ring : S.Ring →ₐ[Qbar] T.Ring
  index : S.ι → T.ι
  moving (k) : T.moving (index k) = S.moving k
  mark : S.Mark → T.Mark
  Slice : Type
  slice : Slice → T.Ring →ₗ[Qbar] S.Ring
  slice_mul (c x y) : slice c (ring x * y) = x * slice c y
  shift (c f) : ∃ (n : ℕ) (t : Fin n → Slice) (x : _ → S.Ring), ∀ y, slice c (y * f) = ∑ j, slice (t j) y * x j
  eq_zero {y} : (∀ c, slice c y = 0) → y = 0
  mem_mark {n m y} : 0 < n → (y ∈ ((mark m).ideal (T.units n)).map T.reduce ↔ ∀ c, slice c y ∈ (m.ideal (S.units n)).map S.reduce)
  slice_mem (c) {b y} : y ∈ T.sections b → slice c y ∈ S.sections (b ∘ index)
  finite (a : T.ι → ℝ) : ∃ C ≥ 0, ∀ n > 0, ∃ (k : ℕ) (t : Fin k → Slice), k * S.vol (S.units (n : ℕ)) ≤ C * T.vol (T.units n) ∧
    ∀ c, ∃ w : _ → Qbar, ∀ y ∈ T.sections fun j => ⌈a j * (T.units n j : ℕ)⌉, slice c y = ∑ j, w j • slice (t j) y
  axis (n j) : ∃ k z, axis T n j = ring (axis S n k) * z ∧ ∀ m : ℕ, ∀ x ∈ S.sections (S.degree n m), ring x * z ^ m ∈ T.sections (T.degree n m)

namespace Projection
variable {S T : Blocks}

variable (S) in
protected def id : Projection S S := ⟨.id .., id, fun _ => rfl, id, Unit, fun _ => .id, fun _ _ _ => rfl, fun _ f => ⟨1, default, fun _ => f, by simp⟩, (· ()), by simp, fun _ _ _ => id,
  fun _ => ⟨1, zero_le_one, fun _ _ => ⟨1, default, by simp, fun _ => ⟨1, by simp⟩⟩⟩, fun _ j => ⟨j, 1, by simp +contextual [-Submodule.mem_map]⟩⟩

theorem tmul_mem {g x y} (a : x ∈ S.sections (g ∘ .inl)) (b : y ∈ T.sections (g ∘ .inr)) : iso S T (x ⊗ₜ y) ∈ (S.prod T).sections g :=
  (sections_prod _).ge ⟨_, Submodule.apply_mem_map₂ (TensorProduct.mk ..) a b, rfl⟩

variable (S T) in
def fst : Projection S (S.prod T) where
  ring := (iso S T).toAlgHom.comp Algebra.TensorProduct.includeLeft
  index := .inl
  moving _ := rfl
  mark m := m.sum .zero
  Slice := _
  slice := cut S
  slice_mul c x y := iso_induction y (by simp [← map_mul]) (by simp +contextual [mul_add])
  shift c f := by
    obtain ⟨f, rfl⟩ := (iso S T).surjective f
    obtain ⟨n, x, z, rfl⟩ := f.exists_sum_tmul_eq
    exact ⟨n, fun j => c ∘ₗ .mulRight Qbar (z j), x, fun y => iso_induction y (by simp [Finset.mul_sum, ← map_mul]) fun _ _ a b => by simp only [add_mul, map_add, a, b, Finset.sum_add_distrib]⟩
  eq_zero := eq_zero_of_cut
  mem_mark {n m y} p := by
    obtain ⟨y, rfl⟩ := (iso S T).surjective y
    exact (iso_mem_mark.trans mem_twoSided).trans (forall_congr' fun φ => imp_iff_right fun y h => (congrArg φ ((Blocks.Mark.map_zero (T.units_pos p)).le h)).trans φ.map_zero)
  slice_mem c _ _ h := (mem_sections.1 h c).1
  finite a := by
    obtain ⟨C, C0, h⟩ := T.exists_finrank_le fun k => a (.inr k) + 1
    refine ⟨C, C0.le, fun n p => ⟨_, dual T fun j => ⌈a (.inr j) * (T.units n j : ℕ)⌉, ?_, fun c => ⟨_, fun y m => eq_sum ((cut S).flip y) (mem_sections.1 m · |>.2) c⟩⟩⟩
    have := S.vol_pos (S.units_pos (Nat.cast_pos.2 p : (0 : ℝ) < n))
    grw [h _ _ (T.units_pos p) fun k => (Int.ceil_lt_add_one _).le.trans (by rw [add_one_mul]; gcongr; exact_mod_cast T.units_pos p k), Blocks.vol_prod, mul_right_comm, mul_assoc]
    simp only [Blocks.cast_units]; rfl
  axis n j := by
    obtain ⟨s, e⟩ := (exists_axes S T).1
    refine ⟨_, _, e j n, fun m x h => ?_⟩
    simpa [← map_pow, ← map_mul] using tmul_mem (g := (S.prod T).degree n m) h (y := Omega.axis T n (s j).2 ^ m) (((T.embedded Qbar).axes (T.units n)).scale.pow_mem _ m)

variable {R ι κ α : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] [Fintype α] (p : Projection S T)

theorem excess_bot₃ {V : Type} [AddCommGroup V] [Module R V] (A : Submodule R V) : exc A ⊥ = rdim R A := by rw [exc, inf_bot_eq]; simp

theorem excess_inf_self₃ {V : Type} [AddCommGroup V] [Module R V] {A B : Submodule R V} : exc A (A ⊓ B) = exc A B := by rw [exc, inf_left_idem, exc]

def column (a : α) (c : p.Slice) : (ι × α → R ⊗[Qbar] T.Ring) →ₗ[R] ι → R ⊗[Qbar] S.Ring := (onto R R (p.slice c)).compLeft ι ∘ₗ .funLeft R _ (·, a)

theorem column_apply (a : α) (c s) (i : ι) : p.column (R := R) a c s i = onto R R (p.slice c) (s (i, a)) := rfl

def meet (Z : Submodule R (ι → R ⊗[Qbar] S.Ring)) (U : Submodule R (α → R ⊗[Qbar] T.Ring)) : Submodule R (ι × α → R ⊗[Qbar] T.Ring) :=
  (⨅ (a) (c), Z.comap (p.column a c)) ⊓ ⨅ i : ι, U.comap (.funLeft R _ (i, ·))

variable {Z Z' : Submodule R (ι → R ⊗[Qbar] S.Ring)} {U U' : Submodule R (α → R ⊗[Qbar] T.Ring)}

theorem mem_meet {s} : s ∈ p.meet Z U ↔ (∀ a c, p.column a c s ∈ Z) ∧ ∀ i, (s ⟨i, ·⟩) ∈ U := by simp only [meet, Submodule.mem_inf, Submodule.mem_iInf]; rfl

theorem column_mem {b s} (m : s ∈ rows T R (ι × α) b) (a c) : p.column a c s ∈ rows S R ι (b ∘ p.index) := fun _ t =>
  (mem_tens (R := R)).2 fun μ => Set.mem_of_eq_of_mem (s := S.sections _) (left_over (R := R) μ (p.slice c) _) (p.slice_mem c ((mem_tens (R := R)).1 (m _ t) μ))

def Spanned (b : T.ι → ℤ) (k : ℕ) : Prop := ∃ t : Fin k → p.Slice, ∀ c, ∃ w : _ → Qbar, ∀ y ∈ T.sections b, p.slice c y = ∑ j, w j • p.slice (t j) y

variable {p} {b : T.ι → ℤ} {k : ℕ} (h : p.Spanned b k)
include h

theorem Spanned.excess_iInf_comap_column_le {A : Submodule R (ι × α → _)} [FinDim R A] (l : A ≤ rows T R _ b ⊓ p.meet Z U) :
    exc A (⨅ (a) (c), Z'.comap (p.column a c)) ≤ card α * k * exc (rows S R ι (b ∘ p.index) ⊓ Z) Z' := by
  obtain ⟨t, h⟩ := h
  rw [← excess_inf_self₃]
  refine (excess_mono₄ (A := A) (A' := A) le_rfl (B := A ⊓ ⨅ j ∈ (.univ : Finset (α × Fin k)), Z'.comap (p.column j.1 (t j.2))) ?_).trans ?_
  · simp only [SetLike.le_def, Submodule.mem_inf, Submodule.mem_iInf]
    refine fun s m => ⟨m.1, fun a c => ?_⟩
    obtain ⟨w, h⟩ := h c
    rw [Submodule.mem_comap]
    convert Z'.sum_mem (t := .univ) fun j _ => Z'.smul_of_tower_mem (w j) (m.2 (a, j) (by simp)) using 1
    refine funext fun i => left_ext fun μ => ?_
    simpa only [column_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, left_over] using h _ ((mem_tens (R := R)).1 ((l m.1).1 (i, a) trivial) μ)
  rw [excess_inf_self₃]
  refine (excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ (exc (rows S R ι (b ∘ p.index) ⊓ Z) Z') fun j _ => ?_).trans (by simp))
  rw [← excess_map_eq_excess_comap]
  exact excess_mono₄ (by rintro _ ⟨s, m, rfl⟩; exact ⟨p.column_mem (l m).1 _ _, (p.mem_meet.1 (l m).2).1 ..⟩) le_rfl

theorem Spanned.excess_meet_le : exc (rows T R _ b ⊓ p.meet Z U) (p.meet Z' U') ≤ card α * k * exc (rows S R ι (b ∘ p.index) ⊓ Z) Z' + card ι * exc (rows T R α b ⊓ U) U' := by
  refine excess_inf_le₃.trans (add_le_add (h.excess_iInf_comap_column_le le_rfl) (.trans (by simp) ((excess_iInf_le₂ (A := rows T R _ b ⊓ p.meet Z U) .univ fun i : ι => U'.comap (.funLeft R _ (i, ·))).trans
    ((Finset.sum_le_card_nsmul _ _ (exc (rows T R α b ⊓ U) U') fun j _ => ?_).trans (by simp)))))
  rw [← excess_map_eq_excess_comap]
  exact excess_mono₄ (by rintro _ ⟨s, m, rfl⟩; exact ⟨fun _ t => m.1 _ t, (p.mem_meet.1 m.2).2 _⟩) le_rfl

omit h in
def timesRows (u : Matrix ι κ R) : (ι × α → R ⊗[Qbar] T.Ring) →ₗ[R] κ × α → R ⊗[Qbar] T.Ring := .pi fun x => ∑ i, LinearMap.mulRight R (u i x.1 ⊗ₜ 1) ∘ₗ .proj (i, x.2)

omit h in
theorem timesRows_apply (u : Matrix ι κ R) (s) (x : κ × α) : timesRows (T := T) u s x = ∑ i, s (i, x.2) * u i x.1 ⊗ₜ 1 := by simp [timesRows]

theorem Spanned.error_le {u : Matrix ι κ R} (stable : ∀ i j, ∀ v ∈ U, (v · * u i j ⊗ₜ 1) ∈ U) (Y) :
    exc (rows T R _ b ⊓ p.meet Z U) ((p.meet Y U).comap (timesRows u)) + rdim R ↥(rows T R _ b ⊓ p.meet Z U ⊓ (timesRows u).ker) ≤ card α * k * Omega.error Z Y u (b ∘ p.index) := by
  have (a : α) (c s) : p.column a c (timesRows u s) = Omega.times S u (p.column a c s) := funext fun j => by
    simp only [column_apply, timesRows_apply, Omega.times_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (s (i, a)).inductionOn (by simp) (by simp +contextual [add_mul])
  rw [Omega.error, mul_add]
  refine add_le_add (.trans ?_ (h.excess_iInf_comap_column_le (Z := Z) (Z' := Y.comap (Omega.times S u)) (U := U) le_rfl)) ?_
  · conv_rhs => rw [← excess_inf_self₃]
    refine excess_mono₄ le_rfl fun s m => p.mem_meet.2 ⟨fun a c => by rw [this]; exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 a) c, fun j => ?_⟩
    simpa [timesRows_apply, Finset.sum_fn] using U.sum_mem (t := .univ) fun i _ => stable i j _ ((p.mem_meet.1 m.1.2).2 i)
  have k := h.excess_iInf_comap_column_le (A := rows T R _ b ⊓ p.meet Z U ⊓ (timesRows u).ker) (Z := Z ⊓ (Omega.times S u).ker) (Z' := ⊥) (U := U) fun s m =>
    ⟨m.1.1, p.mem_meet.2 ((p.mem_meet.1 m.1.2).imp_left fun h a c => ⟨h a c, (this ..).symm.trans ((congrArg _ m.2).trans (map_zero _))⟩)⟩
  rw [show ⨅ (a : α) (c), Submodule.comap (p.column (R := R) (ι := ι) a c) ⊥ = ⊥ from bot_unique fun s m => funext fun x => left_ext fun μ => (p.eq_zero fun c =>
    (left_over (R := R) ..).symm.trans ((congrArg _ (congrFun ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m x.2) c) x.1)).trans (map_zero _))).trans (map_zero _).symm] at k
  rwa [excess_bot₃, excess_bot₃, ← inf_assoc] at k

omit h in
theorem stable_meet (a : Class.Stable Z) (b : Class.Stable U) : Class.Stable (p.meet Z U) := fun f s m => p.mem_meet.2 <| (p.mem_meet.1 m).imp (fun h x c => by
  obtain ⟨n, t, y, e⟩ := p.shift c f
  convert Z.sum_mem (t := .univ) fun j _ => a (y j) _ (h x (t j)) using 1
  funext i
  simp only [column_apply, Finset.sum_apply]
  exact (s (i, x)).inductionOn (by simp [e, tmul_sum]) (by simp +contextual [add_mul, Finset.sum_add_distrib])) fun h i => b f _ (h i)

end Projection
end GaussianVarieties.Product
