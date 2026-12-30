import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ₀ Λ : DepthSpace} {φ : DepthHom Λ₀ Λ} {G : Bundle Λ₀} {A B E F P : Bundle Λ}

structure LatClosed (subs : Set E.Sub) (lats : Set E.Lat) : Prop where
  sup : ∀ {Y Z}, Y ∈ lats → Z ∈ lats → Y ⊔ Z ∈ lats
  inf : ∀ {Y Z}, Y ∈ lats → Z ∈ lats → Y ⊓ Z ∈ lats
  vadd : ∀ (δ : Λ) {Y}, Y ∈ lats → δ +ᵥ Y ∈ lats
  cut : ∀ {S Y Z}, S ∈ subs → Y ∈ lats → Z ∈ lats → S.cut Y Z ∈ lats
  isClosed : IsClosed lats

def Bundle.GeneratedBy (E : Bundle Λ) (gens : Set E.Lat) : Prop :=
  ∀ L, LatClosed univ L → gens ⊆ L → ∀ Y, Y ∈ L

structure Substructure (E : Bundle Λ) where
  subs : Set E.Sub
  lats : Set E.Lat
  bot_mem : ⊥ ∈ subs
  top_mem : ⊤ ∈ subs
  sup_mem : ∀ {S T}, S ∈ subs → T ∈ subs → S ⊔ T ∈ subs
  inf_mem : ∀ {S T}, S ∈ subs → T ∈ subs → S ⊓ T ∈ subs
  isClosed : IsClosed subs
  o_mem : E.o ∈ lats
  latClosed : LatClosed subs lats
  lattice_harderNarasimhanStep_mem : ∀ {Y S' S}, Y ∈ lats → S' ∈ subs → S ∈ subs → FinLE S' S → ∀ t, harderNarasimhanStep Y.deg S' S t ∈ subs

structure IsLatMap (g : A.Sub → P.Sub) (f : A.Lat → P.Lat) : Prop where
  inf : ∀ Y Z, f (Y ⊓ Z) = f Y ⊓ f Z
  exists_val : ∃ c k : ℝ, ∀ Y, val (f Y) = c * val Y + k
  vadd : ∀ (δ : Λ) Y, f (δ +ᵥ Y) = δ +ᵥ f Y
  cut : ∀ (S : A.Sub) Y Z, f (S.cut Y Z) = (g S).cut (f Y) (f Z)

namespace IsLatMap

variable {g : A.Sub → P.Sub} {f : A.Lat → P.Lat} (h : IsLatMap g f)
include h

theorem sup (Y Z : A.Lat) : f (Y ⊔ Z) = f Y ⊔ f Z := by
  obtain ⟨c, k, e⟩ := h.exists_val
  refine (eq_of_le_of_val_le ((Monotone.of_map_inf h.inf).le_map_sup Y Z) ?_).symm
  have := val_sup_add_val_inf (f Y) (f Z)
  rw [← h.inf, e, e, e] at this
  rw [e]
  linear_combination c * val_sup_add_val_inf Y Z - this

theorem continuous : Continuous f := by
  obtain ⟨c, k, e⟩ := h.exists_val
  exact (lipschitzWith_of_val_sub_le (.of_map_inf h.inf) (C := c) fun a b _ => by rw [e, e]; linarith).continuous

theorem trans {g' : P.Sub → E.Sub} {f' : P.Lat → E.Lat} (h' : IsLatMap g' f') :
    IsLatMap (fun S => g' (g S)) fun Y => f' (f Y) where
  inf _ _ := by rw [h.inf, h'.inf]
  exists_val := by
    obtain ⟨c, k, e⟩ := h.exists_val
    obtain ⟨c', k', e'⟩ := h'.exists_val
    exact ⟨c' * c, c' * k + k', fun Y => by rw [e', e]; ring⟩
  vadd _ _ := by rw [h.vadd, h'.vadd]
  cut _ _ _ := by rw [h.cut, h'.cut]

theorem latClosed {subs subs' L} (k : LatClosed subs' L) (maps : ∀ S ∈ subs, g S ∈ subs') :
    LatClosed subs (f ⁻¹' L) where
  sup a b := by rw [mem_preimage, h.sup]; exact k.sup a b
  inf a b := by rw [mem_preimage, h.inf]; exact k.inf a b
  vadd δ _ a := by rw [mem_preimage, h.vadd]; exact k.vadd δ a
  cut s a b := by rw [mem_preimage, h.cut]; exact k.cut (maps _ s) a b
  isClosed := k.isClosed.preimage h.continuous

end IsLatMap

theorem Embedding.isLatMap (e : Embedding A P) : IsLatMap e.sub e.lat :=
  ⟨map_inf e.lat, ⟨1, 0, by simp⟩, e.lat_vadd, e.lat_cut⟩

theorem Tensor.isLatMap_left (t : Tensor A B P) (Z : B.Lat) : IsLatMap t.left (t.lat · Z) :=
  ⟨fun _ _ => t.inf_lat .., ⟨_, _, fun _ => t.val_lat ..⟩, fun _ _ => t.vadd_lat .., fun _ _ _ => (t.cut_left ..).symm⟩

theorem Tensor.isLatMap_right (t : Tensor A B P) (Y : A.Lat) : IsLatMap t.right (t.lat Y ·) :=
  t.swap.isLatMap_left Y

namespace Bundle.GeneratedBy

variable {gens : Set A.Lat} (gen : A.GeneratedBy gens) {g g' : A.Sub → P.Sub} {f f' : A.Lat → P.Lat}
include gen

theorem mono {gens' : Set A.Lat} (le : gens ⊆ gens') : A.GeneratedBy gens' :=
  fun L h k => gen L h (le.trans k)

theorem mem (h : IsLatMap g f) (s : Substructure P) (subs : ∀ S, g S ∈ s.subs) (base : ∀ Y ∈ gens, f Y ∈ s.lats)
    (Y : A.Lat) : f Y ∈ s.lats := gen _ (h.latClosed s.latClosed fun S _ => subs S) base Y

theorem eq (h : IsLatMap g f) (h' : IsLatMap g' f') (subs : ∀ S, g S = g' S) (base : ∀ Y ∈ gens, f Y = f' Y)
    (Y : A.Lat) : f Y = f' Y := by
  refine gen {Y | f Y = f' Y} ⟨?_, ?_, ?_, ?_, isClosed_eq h.continuous h'.continuous⟩ base Y <;>
    simp +contextual [h.sup, h'.sup, h.inf, h'.inf, h.vadd, h'.vadd, h.cut, h'.cut, subs]

theorem tensor_mem {gens' : Set B.Lat} (gen' : B.GeneratedBy gens') (t : Tensor A B P) (s : Substructure P)
    (left : ∀ S, t.left S ∈ s.subs) (right : ∀ T, t.right T ∈ s.subs)
    (base : ∀ Y ∈ gens, ∀ Z ∈ gens', t.lat Y Z ∈ s.lats) (Y : A.Lat) (Z : B.Lat) : t.lat Y Z ∈ s.lats :=
  gen.mem (t.isLatMap_left Z) s left (fun Y h => gen'.mem (t.isLatMap_right Y) s right (base Y h) Z) Y

end Bundle.GeneratedBy

theorem Embedding.isClosed_image_lat (e : Embedding A E) {L : Set A.Lat} (closed : IsClosed L) :
    IsClosed (e.lat '' L) := by
  refine (Topology.IsClosedEmbedding.mk e.isometry_lat.isEmbedding ?_).isClosedMap L closed
  refine isClosed_of_closure_subset fun Y hY => ?_
  obtain ⟨δ, hδ⟩ := Y.exists_boundedBy
  have c := ((isComplete_image_iff e.isometry_lat.isUniformInducing).2
    (Lat.isComplete_Icc (-δ +ᵥ A.o) (δ +ᵥ A.o))).isClosed
  have := c.closure_subset (map_mem_closure (f := fun Y => Y ⊓ (δ +ᵥ E.o) ⊔ (-δ +ᵥ E.o))
    ((continuous_id.inf continuous_const).sup continuous_const) hY (by
      rintro _ ⟨Z, rfl⟩
      exact ⟨Z ⊓ (δ +ᵥ A.o) ⊔ (-δ +ᵥ A.o), ⟨le_sup_right, sup_le inf_le_right
        ((Lat.neg_vadd_le hδ.1 _).trans (Lat.le_vadd hδ.1 _))⟩, by simp⟩))
  rw [inf_eq_left.2 hδ.le, sup_eq_left.2 hδ.ge] at this
  exact image_subset_range _ _ this

theorem LatClosed.image {L : Set A.Lat} (h : LatClosed univ L) (e : Embedding A E) :
    LatClosed (range e.sub) (e.lat '' L) where
  sup := by rintro _ _ ⟨Y, a, rfl⟩ ⟨Z, b, rfl⟩; exact ⟨_, h.sup a b, map_sup ..⟩
  inf := by rintro _ _ ⟨Y, a, rfl⟩ ⟨Z, b, rfl⟩; exact ⟨_, h.inf a b, map_inf ..⟩
  vadd δ := by rintro _ ⟨Y, a, rfl⟩; exact ⟨_, h.vadd δ a, e.lat_vadd ..⟩
  cut := by rintro _ _ _ ⟨S, rfl⟩ ⟨Y, a, rfl⟩ ⟨Z, b, rfl⟩; exact ⟨_, h.cut trivial a b, e.lat_cut ..⟩
  isClosed := e.isClosed_image_lat h.isClosed

theorem LatClosed.all {ι : Sort*} {subs : Set E.Sub} {s : ι → Set E.Sub} {L : ι → Set E.Lat}
    (h : ∀ i, LatClosed (s i) (L i)) (le : ∀ i, subs ⊆ s i) : LatClosed subs {Y | ∀ i, Y ∈ L i} where
  sup a b i := (h i).sup (a i) (b i)
  inf a b i := (h i).inf (a i) (b i)
  vadd δ _ a i := (h i).vadd δ (a i)
  cut s a b i := (h i).cut (le i s) (a i) (b i)
  isClosed := by convert isClosed_iInter fun i => (h i).isClosed; ext; simp

namespace Substructure

@[simps] def all {ι : Sort*} (s : ι → Substructure E) : Substructure E where
  subs := {S | ∀ i, S ∈ (s i).subs}
  lats := {Y | ∀ i, Y ∈ (s i).lats}
  bot_mem i := (s i).bot_mem
  top_mem i := (s i).top_mem
  sup_mem a b i := (s i).sup_mem (a i) (b i)
  inf_mem a b i := (s i).inf_mem (a i) (b i)
  isClosed := by convert isClosed_iInter fun i => (s i).isClosed; ext; simp
  o_mem i := (s i).o_mem
  latClosed := .all (fun i => (s i).latClosed) fun i _ h => h i
  lattice_harderNarasimhanStep_mem y a b h t i := (s i).lattice_harderNarasimhanStep_mem (y i) (a i) (b i) h t

variable (s : Substructure E)

@[simps] def inter (r : Substructure E) : Substructure E where
  subs := s.subs ∩ r.subs
  lats := s.lats ∩ r.lats
  bot_mem := ⟨s.bot_mem, r.bot_mem⟩
  top_mem := ⟨s.top_mem, r.top_mem⟩
  sup_mem a b := ⟨s.sup_mem a.1 b.1, r.sup_mem a.2 b.2⟩
  inf_mem a b := ⟨s.inf_mem a.1 b.1, r.inf_mem a.2 b.2⟩
  isClosed := s.isClosed.inter r.isClosed
  o_mem := ⟨s.o_mem, r.o_mem⟩
  latClosed := have h := s.latClosed; have k := r.latClosed
    ⟨fun a b => ⟨h.sup a.1 b.1, k.sup a.2 b.2⟩, fun a b => ⟨h.inf a.1 b.1, k.inf a.2 b.2⟩,
      fun δ _ a => ⟨h.vadd δ a.1, k.vadd δ a.2⟩, fun c a b => ⟨h.cut c.1 a.1 b.1, k.cut c.2 a.2 b.2⟩,
      h.isClosed.inter k.isClosed⟩
  lattice_harderNarasimhanStep_mem y a b h t := ⟨s.lattice_harderNarasimhanStep_mem y.1 a.1 b.1 h t, r.lattice_harderNarasimhanStep_mem y.2 a.2 b.2 h t⟩

@[simps] def comap (e : Embedding A E) : Substructure A where
  subs := e.sub ⁻¹' s.subs
  lats := e.lat ⁻¹' s.lats
  bot_mem := by simpa using s.bot_mem
  top_mem := by simpa using s.top_mem
  sup_mem a b := by simpa using s.sup_mem a b
  inf_mem a b := by simpa using s.inf_mem a b
  isClosed := s.isClosed.preimage e.continuous_sub
  o_mem := by simpa using s.o_mem
  latClosed := e.isLatMap.latClosed s.latClosed fun _ h => h
  lattice_harderNarasimhanStep_mem {Y _ _} y a b h t := by
    rw [mem_preimage, ← e.harderNarasimhanStep_sub Y.deg h]; exact s.lattice_harderNarasimhanStep_mem y a b (e.finLE h) t

@[simps] def ofRange (e : Embedding A E) : Substructure E where
  subs := range e.sub
  lats := range e.lat
  bot_mem := ⟨⊥, map_bot _⟩
  top_mem := ⟨⊤, map_top _⟩
  sup_mem := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, map_sup ..⟩
  inf_mem := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, map_inf ..⟩
  isClosed := e.isometry_sub.isClosedEmbedding.isClosed_range
  o_mem := ⟨_, e.lat_o⟩
  latClosed := by rw [← image_univ (f := e.lat)]; exact .image (by constructor <;> simp) e
  lattice_harderNarasimhanStep_mem := by
    rintro _ _ _ ⟨Y, rfl⟩ ⟨S', rfl⟩ ⟨S, rfl⟩ h t
    exact ⟨_, (e.harderNarasimhanStep_sub Y.deg ⟨e.sub_le_sub.1 h.1, e.finDeg_sub_iff.1 h.2, e.finDeg_sub_iff.1 h.3⟩ t).symm⟩

theorem harderNarasimhanStep_mem {S' S : E.Sub} (h' : S' ∈ s.subs) (h : S ∈ s.subs) (le : FinLE S' S) (t : ℝ) :
    harderNarasimhanStep Sub.deg S' S t ∈ s.subs := by simpa using s.lattice_harderNarasimhanStep_mem s.o_mem h' h le t

theorem exists_finDeg_near {S : E.Sub} (h : S ∈ s.subs) {ε : ℝ} (pos : 0 < ε) :
    ∃ Z ∈ s.subs, Z.FinDeg ∧ dist S Z < ε := by
  obtain ⟨T, hT, near⟩ := E.dense_finDeg.exists_dist_lt S (show 0 < ε / 6 by positivity)
  obtain ⟨C, hC⟩ := E.exists_deg_le
  obtain ⟨l, lpos, large⟩ := exists_pos_lt_mul pos (24 * (C - T.deg))
  obtain ⟨δ, hδ, rfl⟩ := exists_size_eq Λ lpos.le
  refine ⟨harderNarasimhanStep (S.red δ).deg ⊥ ⊤ (-(size δ / 2)), s.lattice_harderNarasimhanStep_mem
    (s.latClosed.cut h s.o_mem (s.latClosed.vadd _ s.o_mem)) s.bot_mem s.top_mem .bot_top _, finDeg_harderNarasimhanStep, ?_⟩
  have best := le_slopeExcess (S.red δ).deg (-(size δ / 2)) hT bot_le le_top
  rw [slopeExcess_eq_harderNarasimhanStep _ .bot_top] at best
  have hZ : (harderNarasimhanStep (S.red δ).deg ⊥ ⊤ (-(size δ / 2))).FinDeg := finDeg_harderNarasimhanStep
  generalize harderNarasimhanStep (S.red δ).deg ⊥ ⊤ (-(size δ / 2)) = Z at best hZ ⊢
  simp only [Lat.deg, Sub.red_vol hδ] at best
  have li := liouville hZ hT hδ
  rw [contact] at li
  refine lt_of_mul_lt_mul_left ?_ lpos.le
  have tri := mul_le_mul_of_nonneg_left (dist_triangle S T Z) lpos.le
  have small := mul_lt_mul_of_pos_left near lpos
  rw [dist_eq_relVal_add_relVal S T] at tri small
  rw [dist_eq_relVal_add_relVal T Z] at tri
  linarith [hC _ (hZ.sup hT), hC _ (hZ.inf hT), lengthMod_triangle δ Z S T, lengthMod_le hδ S T,
    lengthMod_le hδ T S, congrArg (size δ * ·) (val_sub_val Z T), mul_pos lpos pos]

def subLattice : Sublattice E.Sub := ⟨s.subs, fun _ a _ b => s.sup_mem a b, fun _ a _ b => s.inf_mem a b⟩

def latLattice : Sublattice E.Lat :=
  ⟨s.lats, fun _ a _ b => s.latClosed.sup a b, fun _ a _ b => s.latClosed.inf a b⟩

@[reducible] def completeMetricLattice : CompleteMetricLattice s.subLattice :=
  letI : BoundedOrder s.subLattice :=
    { top := ⟨⊤, s.top_mem⟩, bot := ⟨⊥, s.bot_mem⟩, le_top S := le_top (a := S.1), bot_le S := bot_le (a := S.1) }
  letI : MetricLattice s.subLattice :=
    { val a := val a.1, val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1, dist_eq a b := dist_eq a.1 b.1 }
  haveI : CompleteSpace s.subLattice := s.isClosed.completeSpace_coe
  .ofBounded _ E.val_bot

theorem isComplete_Icc (Y Z : s.latLattice) : IsComplete (Icc Y Z) := by
  intro l cauchy le
  obtain ⟨X, mem, lim⟩ := Lat.isComplete_Icc Y.1 Z.1 _ (cauchy.map uniformContinuous_subtype_val)
    (Filter.le_principal_iff.2 (Filter.le_principal_iff.1 le :))
  have := cauchy.1
  exact ⟨⟨X, s.latClosed.isClosed.mem_of_tendsto lim (.of_forall fun X => X.2)⟩, mem,
    (tendsto_subtype_rng (f := id)).2 lim⟩

theorem dense_finDeg : Dense {S : s.subLattice | S.1.FinDeg} := fun S => Metric.mem_closure_iff.2 fun _ pos =>
  have ⟨Z, mem, h⟩ := s.exists_finDeg_near S.2 pos
  ⟨⟨Z, mem⟩, h⟩

def bundle : Bundle Λ where
  Sub := s.subLattice
  subLattice := s.completeMetricLattice
  Lat := s.latLattice
  latMetric :=
    { val a := val a.1, val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1, dist_eq a b := dist_eq a.1 b.1 }
  twist :=
    { vadd δ Y := ⟨δ +ᵥ Y.1, s.latClosed.vadd δ Y.2⟩
      zero_vadd Y := Subtype.ext (zero_vadd Λ Y.1)
      add_vadd a b Y := Subtype.ext (add_vadd a b Y.1) }
  o := ⟨_, s.o_mem⟩
  val_o := E.val_o
  vadd_inf' δ Y Z := Subtype.ext (E.vadd_inf' δ Y Z)
  inf_vadd' a b Y := Subtype.ext (E.inf_vadd' a b Y)
  val_vadd' δ Y := E.val_vadd' δ Y
  bounded' Y := E.bounded' Y
  isComplete_Icc' := s.isComplete_Icc
  cut' S Y Z := ⟨S.1.cut Y Z, s.latClosed.cut S.2 Y.2 Z.2⟩
  cut_eq' S _ _ _ _ h₁ h₂ h₃ := Subtype.ext (S.1.cut_eq h₁ h₂ h₃)
  vadd_cut' δ S Y Z := Subtype.ext (E.vadd_cut' δ S Y Z)
  cut_mono' Y Z _ _ le := E.cut_mono' Y Z le
  val_cut' S _ h := E.val_cut' S h
  FinDeg' S := S.1.FinDeg
  deg' S := S.1.deg
  finDeg_bot' := E.finDeg_bot'
  finDeg_top' := E.finDeg_top'
  finDeg_sup' h k := h.sup k
  finDeg_inf' h k := h.inf k
  deg_bot' := E.deg_bot'
  dense' := s.dense_finDeg
  isClosed' a := (E.isClosed' a).preimage continuous_subtype_val
  bddAbove' := E.bddAbove'.imp fun _ h S => h S.1
  liouville' h k nonneg := E.liouville' h k nonneg

theorem slopesLE {Y : E.Lat} {S' S : E.Sub} {a : ℝ} (y : Y ∈ s.lats) (h' : S' ∈ s.subs) (h : S ∈ s.subs)
    (le : FinLE S' S) (bound : ∀ X ∈ s.subs, X.FinDeg → S' ≤ X → X ≤ S →
      Y.deg X - Y.deg S' ≤ a * (val X - val S')) : SlopesLE Y.deg S' S a := by
  refine slopesLE_of_slopeExcess_nonpos le ?_
  rw [slopeExcess_eq_harderNarasimhanStep _ le, sub_nonpos]
  exact bound _ (s.lattice_harderNarasimhanStep_mem y h' h le a) finDeg_harderNarasimhanStep (le_harderNarasimhanStep le) harderNarasimhanStep_le

def incl : Embedding s.bundle E where
  sub := ⟨⟨⟨fun S : s.subLattice => S.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  lat := s.latLattice.subtype
  val_sub _ := rfl
  val_lat _ := rfl
  lat_o := rfl
  lat_vadd _ _ := rfl
  lat_cut _ _ _ := rfl
  finDeg_sub h := h
  deg_sub _ := rfl
  lat_slopesLE {Y S' S _} h := s.slopesLE Y.2 S'.2 S.2 ⟨h.1, h.2, h.3⟩ fun X mem => h.bound (X := ⟨X, mem⟩)

theorem range_incl_sub : range s.incl.sub = s.subs := Subtype.range_coe

theorem range_incl_lat : range s.incl.lat = s.lats := Subtype.range_coe

theorem exists_generated {gens : Set E.Lat} (le : gens ⊆ s.lats) (o : E.o ∈ gens) :
    ∃ (A : Bundle Λ) (i : Embedding A E), range i.sub = s.subs ∧ gens ⊆ range i.lat ∧
      (∀ Y, i.lat Y ∈ s.lats) ∧ A.GeneratedBy (i.lat ⁻¹' gens) := by
  let r : Substructure E :=
    { s with
      lats := {Y | ∀ L : {L // LatClosed s.subs L ∧ gens ⊆ L}, Y ∈ L.1}
      o_mem := fun L => L.2.2 o
      latClosed := .all (fun L : {L // LatClosed s.subs L ∧ gens ⊆ L} => L.2.1) fun _ => le_rfl
      lattice_harderNarasimhanStep_mem := fun y => s.lattice_harderNarasimhanStep_mem (y ⟨_, s.latClosed, le⟩) }
  have has : gens ⊆ range r.incl.lat := r.range_incl_lat ▸ fun Y h L => L.2.2 h
  have mem (Y) : r.incl.lat Y ∈ r.lats := r.range_incl_lat.le ⟨Y, rfl⟩
  refine ⟨_, r.incl, r.range_incl_sub, has, fun Y => mem Y ⟨_, s.latClosed, le⟩, fun L closed base Y => ?_⟩
  have := closed.image r.incl
  rw [r.range_incl_sub] at this
  refine r.incl.isometry_lat.injective.mem_set_image.1 (mem Y ⟨_, this, fun Z h => ?_⟩)
  obtain ⟨Z, rfl⟩ := has h
  exact ⟨Z, base h, rfl⟩

end Substructure

namespace Embedding

variable (i : Embedding A E)

theorem exists_subHom_into {L : Type*} [Lattice L] [BoundedOrder L] (f : BoundedLatticeHom L E.Sub)
    (h : ∀ S, f S ∈ range i.sub) : ∃ g : BoundedLatticeHom L A.Sub, ∀ S, i.sub (g S) = f S := by
  choose g hg using h
  refine ⟨⟨⟨⟨g, fun _ _ => ?_⟩, fun _ _ => ?_⟩, ?_, ?_⟩, hg⟩ <;> exact i.isometry_sub.injective (by simp [hg])

theorem exists_bundleMap_into (b : BundleMap φ G E) (hS : ∀ S, b.sub S ∈ range i.sub)
    (hY : ∀ Y, b.lat Y ∈ range i.lat) :
    ∃ c : BundleMap φ G A, (∀ S, i.sub (c.sub S) = b.sub S) ∧ ∀ Y, i.lat (c.lat Y) = b.lat Y := by
  obtain ⟨g, hg⟩ := i.exists_subHom_into b.sub hS
  have inj := i.isometry_lat.injective
  obtain ⟨f, hf⟩ : ∃ f : LatticeHom G.Lat A.Lat, ∀ Y, i.lat (f Y) = b.lat Y := by
    choose f hf using hY
    refine ⟨⟨⟨f, fun _ _ => ?_⟩, fun _ _ => ?_⟩, hf⟩ <;> exact inj (by simp [hf])
  have fin {S : G.Sub} (h : S.FinDeg) : (g S).FinDeg := i.finDeg_sub_iff.1 (hg S ▸ b.finDeg_sub h)
  exact ⟨⟨g, f, fun _ => by rw [← i.val_sub, hg, b.val_sub], fun _ => by rw [← i.val_lat, hf, b.val_lat],
    inj (by simp [hf]), fun _ _ => inj (by simp [hf]), fun _ _ _ => inj (by simp [hf, hg, i.lat_cut, b.lat_cut]),
    fin, fun h => by rw [← i.deg_sub (fin h), hg, b.deg_sub h]⟩, hg, hf⟩

theorem exists_baseChange_into (b : BaseChange φ G E) (hS : ∀ S, b.sub S ∈ range i.sub)
    (hY : ∀ Y, b.lat Y ∈ range i.lat) :
    ∃ c : BaseChange φ G A, (∀ S, i.sub (c.sub S) = b.sub S) ∧ ∀ Y, i.lat (c.lat Y) = b.lat Y := by
  obtain ⟨c, hg, hf⟩ := i.exists_bundleMap_into b.toBundleMap hS hY
  exact ⟨⟨c, fun {Y _ _ _} h => (i.slopesLE_iff (c.lat Y).deg).1 (by rw [hf, hg, hg]; exact b.lat_slopesLE h)⟩, hg, hf⟩

theorem exists_embedding_into (e : Embedding B E) (hS : ∀ S, e.sub S ∈ range i.sub)
    (hY : ∀ Y, e.lat Y ∈ range i.lat) :
    ∃ c : Embedding B A, (∀ S, i.sub (c.sub S) = e.sub S) ∧ ∀ Y, i.lat (c.lat Y) = e.lat Y := by
  obtain ⟨c, h⟩ := i.exists_baseChange_into (φ := .id Λ) { e with } hS hY
  exact ⟨{ c with }, h⟩

theorem exists_tensor_into (t : Tensor B F E) (hS : ∀ S, t.left S ∈ range i.sub) (hT : ∀ T, t.right T ∈ range i.sub)
    (hY : ∀ Y Z, t.lat Y Z ∈ range i.lat) : ∃ u : Tensor B F A, (∀ S, i.sub (u.left S) = t.left S) ∧
      (∀ T, i.sub (u.right T) = t.right T) ∧ ∀ Y Z, i.lat (u.lat Y Z) = t.lat Y Z := by
  obtain ⟨l, hl⟩ := i.exists_subHom_into t.left hS
  obtain ⟨r, hr⟩ := i.exists_subHom_into t.right hT
  choose f hf using hY
  have inj := i.isometry_lat.injective
  have auxiliaryStatement_holds {S : B.Sub} (h : S.FinDeg) : (l S).FinDeg := i.finDeg_sub_iff.1 (hl S ▸ t.finDeg_left h)
  have finr {T : F.Sub} (h : T.FinDeg) : (r T).FinDeg := i.finDeg_sub_iff.1 (hr T ▸ t.finDeg_right h)
  exact ⟨{
    left := l, right := r, lat := f, finDeg_left := auxiliaryStatement_holds, finDeg_right := finr
    val_inf := fun _ _ => by rw [← i.val_sub, map_inf, hl, hr, t.val_inf]
    lat_o := inj (by simp [hf])
    inf_lat := fun _ _ _ => inj (by simp [hf, t.inf_lat])
    lat_inf := fun _ _ _ => inj (by simp [hf, t.lat_inf])
    vadd_lat := fun _ _ _ => inj (by simp [hf])
    lat_vadd := fun _ _ _ => inj (by simp [hf])
    val_lat := fun _ _ => by rw [← i.val_lat, hf, t.val_lat]
    cut_left := fun _ _ _ _ => inj (by simp only [i.lat_cut, hf, hl, t.cut_left])
    cut_right := fun _ _ _ _ => inj (by simp only [i.lat_cut, hf, hr, t.cut_right])
    lat_deg_inf := fun Y Z _ _ h k => by
      rw [← i.lat_deg_sub _ ((auxiliaryStatement_holds h).inf (finr k)), map_inf, hf, hl, hr, t.lat_deg_inf Y Z h k]
    lat_deg_sup := fun Y Z _ _ h k => by
      rw [← i.lat_deg_sub _ ((auxiliaryStatement_holds h).inf (finr k)), ← i.lat_deg_sub _ ((auxiliaryStatement_holds h).sup (finr k)),
        ← i.lat_deg_sub _ (auxiliaryStatement_holds h), ← i.lat_deg_sub _ (finr k), map_inf, map_sup, hf, hl, hr, t.lat_deg_sup Y Z h k]
    lat_slopesLE := fun {Y Z _ _ _ _ _ _} h k => (i.slopesLE_iff (f Y Z).deg).1 (by
      simpa only [map_sup, map_inf, hf, hl, hr] using t.lat_slopesLE h k) }, hl, hr, hf⟩

include i in
theorem isNeutral_source [E.IsNeutral] : A.IsNeutral :=
  ⟨by rw [← i.deg_sub .top, map_top, IsNeutral.deg_top], fun h => i.deg_sub h ▸ IsNeutral.deg_nonpos (i.finDeg_sub h)⟩

end Embedding

end FontaineMazurTheory
