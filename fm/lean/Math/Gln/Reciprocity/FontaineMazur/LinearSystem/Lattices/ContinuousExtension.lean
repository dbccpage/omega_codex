import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.ProductLaws
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open Set MetricLattice
open scoped NNReal

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E : Bundle Λ}

theorem Bundle.Lat.exists_continuous_extension {α β : Type*} [Preorder α] [PseudoMetricSpace β] {a : α → β}
    {b : α → E.Lat} (mono : Monotone b) (K : ℝ≥0) (lip : ∀ x y, dist (b x) (b y) ≤ K * dist (a x) (a y))
    (dense : ∀ y, ∃ A B, y ∈ closure (a '' Icc A B)) : ∃ f : β → E.Lat, Continuous f ∧ ∀ x, f (a x) = b x := by
  have iso := UniformSpace.Completion.coe_isometry (α := E.Lat)
  obtain ⟨g, hg, eq⟩ := DenseRange.exists_lipschitzWith_extension (a := a)
    (b := fun x => (b x : UniformSpace.Completion E.Lat)) (C := K)
    (fun y => let ⟨_, _, h⟩ := dense y; closure_mono (image_subset_range _ _) h) (by simpa using lip)
  have (y : β) : ∃ Y : E.Lat, Y = g y := by
    obtain ⟨A, B, h⟩ := dense y
    have closed := ((isComplete_image_iff iso.isUniformInducing).2 (isComplete_Icc (b A) (b B))).isClosed
    obtain ⟨Y, -, h⟩ := closure_minimal (image_subset_iff.2 fun x (hx : x ∈ Icc A B) =>
      by exact ⟨b x, ⟨mono hx.1, mono hx.2⟩, (eq x).symm⟩) (closed.preimage hg.continuous) h
    exact ⟨Y, h⟩
  choose f hf using this
  exact ⟨f, iso.comp_continuous_iff.1 (hg.continuous.congr fun y => (hf y).symm),
    fun x => iso.injective ((hf _).trans (eq x))⟩

namespace PreGround

variable {C : PreGround Λ} (j : C.Completion E) (m : Move)

theorem finDeg_image (T) : (j.sub T).FinDeg := j.finDeg_iff.2 ⟨T, rfl⟩

theorem dense_image : DenseRange j.sub := E.dense_finDeg.mono fun _ => j.finDeg_iff.1

theorem image_le_iff {S T} : j.sub S ≤ j.sub T ↔ S ≤ T := by
  simp only [← relVal_eq_zero_iff, relVal, ← map_inf, j.val_sub]

theorem dist_image (Y Z : C.Lat) : dist (j.lat Y) (j.lat Z) = C.deg (Y.1 ⊔ Z.1) - C.deg (Y.1 ⊓ Z.1) := by
  rw [MetricLattice.dist_eq, ← map_sup, ← map_inf, j.val_lat, j.val_lat]; rfl

theorem exists_mem_closure (Y : E.Lat) : ∃ A B, Y ∈ closure (j.lat '' Icc A B) := by
  obtain ⟨δ, h⟩ := Y.exists_boundedBy
  refine ⟨-δ +ᵥ C.unit, (δ +ᵥ C.unit) ⊔ (-δ +ᵥ C.unit), ?_⟩
  rw [← sup_eq_left.2 h.ge, ← inf_eq_left.2 h.le]
  refine map_mem_closure (f := fun Y => Y ⊓ (δ +ᵥ E.o) ⊔ (-δ +ᵥ E.o)) (by fun_prop) (j.denseRange_lat Y) ?_
  rintro _ ⟨Z, rfl⟩
  exact ⟨Z ⊓ (δ +ᵥ C.unit) ⊔ (-δ +ᵥ C.unit), ⟨le_sup_right, sup_le_sup_right inf_le_right _⟩,
    by simp only [map_sup, map_inf, j.lat_vadd, j.lat_unit]⟩

theorem exists_moveSub :
    ∃ f : BoundedLatticeHom E.Sub E.Sub, Continuous f ∧ ∀ T, f (j.sub T) = j.sub (C.move m T) := by
  obtain ⟨f, lip, eq⟩ := (dense_image j).exists_lipschitzWith_extension (b := fun T => j.sub (C.move m T)) (C := 1)
    fun S T => by simp only [MetricLattice.dist_eq, ← map_sup, ← map_inf, j.val_sub, C.val_move]; simp
  have cont := lip.continuous
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, by simpa using eq ⊤, by simpa using eq ⊥⟩, cont, eq⟩ <;>
    refine (dense_image j).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun S T => ?_ <;>
    simp only [← map_sup, ← map_inf, eq]

theorem exists_moveLat : ∃ f : E.Lat → E.Lat, Continuous f ∧ ∀ Y, f (j.lat Y) = j.lat (C.actBounded m Y) :=
  Bundle.Lat.exists_continuous_extension
    (fun _ _ h => OrderHomClass.mono j.lat (OrderHomClass.mono (C.act m) h)) 1
    (fun Y Z => by simp only [dist_image, actBounded_coe, ← map_sup, ← map_inf, C.deg_act]; simp)
    (exists_mem_closure j)

theorem exists_mulLat : ∃ f : E.Lat × E.Lat → E.Lat, Continuous f ∧
    ∀ p : C.Lat × C.Lat, f (Prod.map j.lat j.lat p) = j.lat (C.mulBounded p.1 p.2) := by
  refine Bundle.Lat.exists_continuous_extension
    (fun _ _ h => by exact OrderHomClass.mono j.lat (C.mul_le_mul h.1 h.2)) 2
    (fun ⟨Y, Z⟩ ⟨Y', Z'⟩ => ?_) fun ⟨Y, Z⟩ => ?_
  · refine (dist_triangle _ (j.lat (C.mulBounded Y' Z)) _).trans ?_
    rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
    refine add_le_add (le_max_of_le_left ?_) (le_max_of_le_right ?_) <;>
      simp only [Prod.map, dist_image, mulBounded_coe, ← C.sup_mul, ← C.inf_mul, ← mul_sup, ← mul_inf,
        ← Sublattice.coe_sup, ← Sublattice.coe_inf, deg_mul_bounded] <;> linarith
  · obtain ⟨A, B, h⟩ := exists_mem_closure j Y
    obtain ⟨A', B', k⟩ := exists_mem_closure j Z
    exact ⟨(A, A'), (B, B'), by rw [← Icc_prod_Icc, prodMap_image_prod, closure_prod_eq]; exact ⟨h, k⟩⟩

def moveSub : BoundedLatticeHom E.Sub E.Sub := (exists_moveSub j m).choose

def moveLat : E.Lat → E.Lat := (exists_moveLat j m).choose

def mulLat (Y Z : E.Lat) : E.Lat := (exists_mulLat j).choose (Y, Z)

theorem moveSub_sub (T) : moveSub j m (j.sub T) = j.sub (C.move m T) := (exists_moveSub j m).choose_spec.2 T

theorem moveLat_lat (Y) : moveLat j m (j.lat Y) = j.lat (C.actBounded m Y) := (exists_moveLat j m).choose_spec.2 Y

theorem mulLat_lat (Y Z) : mulLat j (j.lat Y) (j.lat Z) = j.lat (C.mulBounded Y Z) :=
  (exists_mulLat j).choose_spec.2 (Y, Z)

@[fun_prop] theorem continuous_moveSub : Continuous (moveSub j m) := (exists_moveSub j m).choose_spec.1

@[fun_prop] theorem continuous_moveLat : Continuous (moveLat j m) := (exists_moveLat j m).choose_spec.1

@[fun_prop] theorem continuous_mulLat {α : Type*} [TopologicalSpace α] {Y Z : α → E.Lat} (hY : Continuous Y)
    (hZ : Continuous Z) : Continuous fun a => mulLat j (Y a) (Z a) :=
  (exists_mulLat j).choose_spec.1.comp (hY.prodMk hZ)

attribute [irreducible] moveSub moveLat mulLat

theorem moveSub_laws : Move.Laws (moveSub j · ·) :=
  C.move_laws.of_denseRange (dense_image j) (continuous_moveSub j) (moveSub_sub j)

theorem moveLat_laws : Move.Laws (moveLat j) :=
  (C.act_laws.of_injective (b := C.actBounded) Subtype.val_injective fun _ _ => rfl).of_denseRange
    j.denseRange_lat (continuous_moveLat j) (moveLat_lat j)

end PreGround

end FontaineMazurTheory
