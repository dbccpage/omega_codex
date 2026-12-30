import Gln.Reciprocity.FontaineMazur.Extension.Scalars.Depths
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MetricLattice Set

namespace FontaineMazurTheory.Scalars

open Frac

theorem exists_largest_minimiser {Λ : DepthSpace} {E : Bundle Λ} {A B : E.Lat} (le : A ≤ B) {F : E.Lat → ℝ}
    (cont : Continuous F) (nonneg : ∀ Y, 0 ≤ F Y) (sub : ∀ Y Z, F (Y ⊔ Z) + F (Y ⊓ Z) ≤ F Y + F Z) :
    ∃ X ∈ Icc A B, ∀ Y ∈ Icc A B, F X ≤ F Y ∧ (F Y = F X → val Y = val X → Y = X) := by
  obtain ⟨m, hm⟩ := Real.exists_isGLB ((nonempty_Icc.2 le).image F) ⟨0, forall_mem_image.2 fun Y _ => nonneg Y⟩
  have low {Y} (h : Y ∈ Icc A B) : m ≤ F Y := hm.1 (mem_image_of_mem F h)
  obtain ⟨v, hv⟩ := Real.exists_isLUB (s := {v | ∀ η > 0, ∃ Y ∈ Icc A B, F Y ≤ m + η ∧ v ≤ val Y})
    ⟨val A, fun η pos => by
      obtain ⟨_, ⟨Y, mem, rfl⟩, -, lt⟩ := hm.exists_between (lt_add_of_pos_right m pos)
      exact ⟨Y, mem, lt.le, val_mono mem.1⟩⟩
    ⟨val B, fun v h => have ⟨Y, mem, _, h⟩ := h 1 one_pos; h.trans (val_mono mem.2)⟩
  let good (η : ℝ) : Set E.Lat := Icc A B ∩ ({Y | F Y ≤ m + η} ∩ {Y | v - η ≤ val Y})
  have ne (η) (pos : 0 < η) : (good η).Nonempty := by
    obtain ⟨w, mem, lt, -⟩ := hv.exists_between (sub_lt_self v pos)
    exact (mem η pos).imp fun Y h => ⟨h.1, h.2.1, lt.le.trans h.2.2⟩
  have small (ε : ℝ) (pos : 0 < ε) : ∃ η > 0, ∀ Y ∈ good η, ∀ Z ∈ good η, dist Y Z < ε := by
    have := mt (@hv.1 (v + ε / 4)) (by linarith)
    simp only [mem_setOf_eq] at this
    push Not at this
    obtain ⟨η, hη, h⟩ := this
    refine ⟨min (η / 2) (ε / 4), by positivity, ?_⟩
    rintro Y ⟨hY, h₁, h₂⟩ Z ⟨hZ, k₁, k₂⟩
    simp only [mem_setOf_eq] at h₁ h₂ k₁ k₂
    have := h (Y ⊔ Z) ⟨hY.1.trans le_sup_left, sup_le hY.2 hZ.2⟩ (by
      linarith [sub Y Z, low (Y := Y ⊓ Z) ⟨le_inf hY.1 hZ.1, inf_le_left.trans hY.2⟩, min_le_left (η / 2) (ε / 4)])
    rw [MetricLattice.dist_eq]
    linarith [val_sup_add_val_inf Y Z, min_le_right (η / 2) (ε / 4)]
  choose u hu using fun n : ℕ => ne (1 / (n + 1)) (by positivity)
  have late {η} (pos : 0 < η) : ∀ᶠ n in .atTop, u n ∈ good η :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos).mono fun n h =>
      ⟨(hu n).1, show F (u n) ≤ m + η by linarith [(hu n).2.1.out],
        show v - η ≤ val (u n) by linarith [(hu n).2.2.out]⟩
  obtain ⟨X, mem, lim⟩ := cauchySeq_tendsto_of_isComplete (Bundle.Lat.isComplete_Icc A B) (fun n => (hu n).1) <|
    Metric.cauchySeq_iff.2 fun ε pos =>
      have ⟨η, hη, h⟩ := small ε pos
      (Filter.eventually_atTop.1 (late hη)).imp fun N k i hi j hj => h _ (k i hi) _ (k j hj)
  have best {η} (pos : 0 < η) : X ∈ good η :=
    (isClosed_Icc.inter ((isClosed_le cont continuous_const).inter
      (isClosed_le continuous_const continuous_val))).mem_of_tendsto lim (late pos)
  refine ⟨X, mem, fun Y hY => ⟨(le_of_forall_pos_le_add fun η pos => (best pos).2.1).trans (low hY),
    fun e₁ e₂ => eq_of_forall_dist_le fun ε pos => ?_⟩⟩
  obtain ⟨η, hη, h⟩ := small ε pos
  exact (h Y ⟨hY, e₁.trans_le (best hη).2.1, le_trans (best hη).2.2 e₂.ge⟩ X (best hη)).le

variable {Λ : DepthSpace} {G : Ground Λ}

variable (G) in
abbrev NewLat : Type := Frac (Scalar G) G.Lat

namespace NewLat

variable (S T : G.Sub) (a b : Scalar G) (Y Z : G.Lat) (σ : Embedding G.toBundle G.toBundle)

attribute [local simp] IsTwist.val_add IsTwist.val_zero

variable (G) in
def o : NewLat G := mk 0 G.o

def cut (x y : NewLat G) : NewLat G := lift₂ S.cut x y

def vol (x : NewLat G) : ℝ := weigh (fun Y : G.Lat => Y.vol S) (val S) x

def deg (x : NewLat G) (S : G.Sub) : ℝ := S.deg + vol S x

def map (x : NewLat G) : NewLat G := lift₂ (fun Y _ => σ.lat Y) x x

def mul (x y : NewLat G) : NewLat G := map₂ G.tensor.lat x y

@[fun_prop] theorem continuous_cut : Continuous fun p : NewLat G × NewLat G => cut S p.1 p.2 := continuous_lift₂ _

@[fun_prop] theorem continuous_vol : Continuous (vol S) := continuous_weigh _ _

@[fun_prop] theorem continuous_deg : Continuous fun x => deg x S := by unfold deg; fun_prop

@[fun_prop] theorem continuous_map : Continuous (map σ) := by unfold map; fun_prop

@[fun_prop] theorem continuous_mul : Continuous fun p : NewLat G × NewLat G => mul p.1 p.2 := continuous_extend _

@[simp] theorem cut_mk : cut S (mk a Y) (mk a Z) = mk a (S.cut Y Z) :=
  lift₂_mk (scalar_vadd_cut · · · S) (fun _ _ _ _ => S.dist_cut_cut_le ..) a Y Z

@[simp] theorem vol_mk : vol S (mk a Y) = Y.vol S - val a * val S :=
  weigh_mk (scalar_vadd_vol · · S) (Bundle.Lat.abs_vol_sub_vol_le · · S) a Y

@[simp] theorem deg_mk : deg (mk a Y) S = Y.deg S - val a * val S := by
  rw [deg, vol_mk, Bundle.Lat.deg, add_sub_assoc]

@[simp] theorem map_mk [KeepsScalars σ] : map σ (mk a Y) = mk a (σ.lat Y) :=
  lift₂_mk (fun a Y _ => (KeepsScalars.lat_vadd a Y).symm)
    (fun _ _ _ _ => le_add_of_le_of_nonneg ((isShift_lat σ).dist_eq ..).le dist_nonneg) a Y Y

@[simp] theorem mul_mk : mul (mk a Y) (mk b Z) = mk (a + b) (G.tensor.lat Y Z) :=
  map₂_mk scalar_vadd_lat lat_scalar_vadd (isShift_left G) (isShift_right G) a b Y Z

@[simp] theorem val_o : val (o G) = 0 := by simp [o, G.val_o]

@[simp] theorem vol_o : vol S (o G) = 0 := by simp [o]

theorem le_cut : ∀ x y, y ≤ cut S x y := induction₂ fun _ _ _ => by simp [S.le_cut]

theorem cut_le_sup : ∀ x y, cut S x y ≤ x ⊔ y := induction₂ fun _ _ _ => by simp [S.cut_le_sup]

theorem cut_mono {S T : G.Sub} (h : S ≤ T) : ∀ x y, cut S x y ≤ cut T x y :=
  induction₂ fun _ _ _ => by simp [Bundle.Sub.cut_mono_left h]

theorem cut_eq {x y x₀ y₀ : NewLat G} (h₁ : y₀ ≤ x) (h₂ : x ≤ x₀) (h₃ : y₀ ≤ y) :
    cut S x y = cut S x₀ y₀ ⊓ x ⊔ y := by
  have sup : ∀ x y z, cut S x y ⊔ z = cut S x (y ⊔ z) := induction₃ fun _ _ _ _ => by simp [S.cut_sup]
  have inf : ∀ x y z, cut S x y ⊓ (z ⊔ y) = cut S (x ⊓ (z ⊔ y)) y :=
    induction₃ fun _ _ _ _ => by simp [S.cut_inf]
  have := inf x₀ y₀ x
  rw [sup_eq_left.2 h₁, inf_eq_right.2 h₂] at this
  rw [this, sup, sup_eq_right.2 h₃]

theorem twist_cut : ∀ δ x y, twist δ (cut S x y) = cut S (twist δ x) (twist δ y) :=
  induction₃ fun _ _ _ _ => by simp [scalar_vadd_cut]

theorem val_cut : ∀ x y, val (cut S x y) = val y + vol S x - vol S (x ⊓ y) :=
  induction₂ fun _ _ _ => by simp only [cut_mk, val_mk, vol_mk, mk_inf, S.val_cut]; ring

theorem vol_twist : ∀ δ x, vol S (twist δ x) = vol S x + val δ * val S :=
  induction₂ fun _ _ _ => by simp only [twist_mk, vol_mk, val_mk, scalar_vadd_vol, IsTwist.val_add]; ring

theorem vol_eq (x) : val (cut S x (o G)) - val (cut S (o G) x) + val x = vol S x := by
  rw [val_cut, val_cut, inf_comm, val_o, vol_o]; ring

theorem val_cut_o {δ : NewDepth G} (h : 0 ≤ δ) : val (cut S (twist δ (o G)) (o G)) = val δ * val S := by
  rw [val_cut, inf_eq_right.2 (by simpa using twist_mono h (le_refl (o G))), vol_twist]; simp

theorem liouville {S T : G.Sub} (hS : S.FinDeg) (hT : T.FinDeg) {δ : NewDepth G} (h : 0 ≤ δ) :
    S.deg + T.deg + (val δ * relVal S T -
      relVal (cut S (o G) (twist (-δ) (o G))) (cut T (o G) (twist (-δ) (o G)))) ≤ (S ⊔ T).deg + (S ⊓ T).deg := by
  have key : ∀ x y, deg x S + deg y T ≤ deg x (S ⊓ T) + deg y (S ⊔ T) + relVal (cut S x y) (cut T (x ⊔ y) y) := by
    refine induction₂ (fun a Y Z => ?_) (isClosed_le (by fun_prop) (by unfold relVal; fun_prop))
    have := Bundle.Lat.deg_add_deg_le_mapLength Y Z hS hT
    simp only [deg_mk, mk_sup, cut_mk, relVal_mk]
    rw [mapLength] at this
    linarith [congrArg (val a * ·) (val_sup_add_val_inf S T)]
  have := key (o G) (twist (-δ) (o G))
  rw [sup_eq_left.2 (show twist (-δ) (o G) ≤ o G by simpa using twist_mono (neg_nonpos.2 h) (le_refl (o G)))] at this
  simp only [deg, vol_twist, vol_o, show val (-δ) = -val δ from map_neg (valHom _) δ] at this
  rw [relVal_eq_val_sup_sub S]; linarith

theorem slopeExcess_le_dist {x : NewLat G} {S' S : G.Sub} {t : ℝ} (h : SlopesLE (deg x) S' S t) (a : Scalar G)
    (Y : G.Lat) : slopeExcess Y.deg S' S (t + val a) ≤ 2 * dist (mk a Y) x := by
  have near (S : G.Sub) : ∀ x y, |deg x S - deg y S| ≤ dist x y :=
    induction₂ fun _ Y Z => by simpa [Bundle.Lat.deg] using Bundle.Lat.abs_vol_sub_vol_le Y Z S
  refine slopeExcess_le h.finLE fun X fin ge le => ?_
  have h₁ := (abs_le.1 (near X (mk a Y) x)).2
  have h₂ := (abs_le.1 (near S' (mk a Y) x)).1
  rw [deg_mk] at h₁ h₂
  linarith [h.bound fin ge le]

section

variable [KeepsScalars σ]

theorem val_map : ∀ x, val (map σ x) = val x := induction₁ fun _ _ => by simp

theorem isShift_map : IsShift (map σ) := ⟨induction₂ fun _ _ _ => by simp, by simp [val_map]⟩

@[simp] theorem map_o : map σ (o G) = o G := by simp [o]

@[simp] theorem map_twist : ∀ δ x, map σ (twist δ x) = twist δ (map σ x) :=
  induction₂ fun _ _ _ => by simp [KeepsScalars.lat_vadd]

theorem map_cut : ∀ x y, map σ (cut S x y) = cut (σ.sub S) (map σ x) (map σ y) :=
  induction₂ fun _ _ _ => by simp [σ.lat_cut]

theorem slopesLE_map {x : NewLat G} {S' S : G.Sub} {t : ℝ} (h : SlopesLE (deg x) S' S t) :
    SlopesLE (deg (map σ x)) (σ.sub S') (σ.sub S) t := by
  have ends := σ.finLE h.finLE
  refine ⟨ends.1, ends.2, ends.3, fun {X} fin ge le => ?_⟩
  have key : ∀ y, deg (map σ y) X - deg (map σ y) (σ.sub S') ≤ t * (val X - val (σ.sub S')) + 2 * dist y x :=
    induction₁ fun a Y => by
      simp only [map_mk, deg_mk]
      linarith [le_slopeExcess (σ.lat Y).deg (t + val a) fin ge le, σ.slopeExcess_sub Y.deg h.finLE (t + val a),
        slopeExcess_le_dist h a Y]
  simpa using key x

end

theorem exists_twist_eq {x : NewLat G} (h : ∀ f, map (G.rename f) x = x) : ∃ δ, twist δ (o G) = x := by
  refine (isShift_twist_left (o G)).isometry.isClosedEmbedding.isClosed_range.closure_subset <|
    Metric.mem_closure_iff.2 fun r pos => ?_
  obtain ⟨⟨a, Y⟩, near⟩ := denseRange_mk.exists_dist_lt x pos
  obtain ⟨δ, hδ⟩ := Y.exists_boundedBy
  obtain ⟨X, mem, best⟩ := exists_largest_minimiser (hδ.ge.trans hδ.le) (F := fun Z => dist x (mk a Z))
    (continuous_const.dist (isShift_mk a).isometry.continuous) (fun _ => dist_nonneg)
    fun Y Z => by simpa using dist_sup_add_dist_inf_le x (mk a Y) x (mk a Z)
  have scalar : X ∈ scalarSet G := fun f =>
    have mono := (isShift_lat (G.rename f)).mono
    (best _ ⟨by simpa only [Embedding.lat_vadd, Embedding.lat_o] using mono mem.1,
      by simpa only [Embedding.lat_vadd, Embedding.lat_o] using mono mem.2⟩).2
      (by simpa [h f] using (isShift_map (G.rename f)).dist_eq x (mk a X)) (by simp)
  exact ⟨mk a X, ⟨mk a ⟨X, scalar⟩, by simp [o]⟩, (best Y ⟨hδ.ge, hδ.le⟩).1.trans_lt near⟩

@[simp] theorem mul_o : mul (o G) (o G) = o G := by simp [o]

theorem inf_mul : ∀ x y z : NewLat G, mul (x ⊓ y) z = mul x z ⊓ mul y z :=
  induction₃ fun _ _ _ _ => by simp [Tensor.inf_lat]

theorem mul_inf : ∀ x y z : NewLat G, mul x (y ⊓ z) = mul x y ⊓ mul x z :=
  induction₃ fun _ _ _ _ => by simp [Tensor.lat_inf]

theorem mul_mono {x x' y y' : NewLat G} (h : x ≤ x') (k : y ≤ y') : mul x y ≤ mul x' y' :=
  (Monotone.of_map_inf (mul_inf x) k).trans (Monotone.of_map_inf (f := (mul · y')) (inf_mul · · y') h)

theorem twist_mul : ∀ δ (x y : NewLat G), mul (twist δ x) y = twist δ (mul x y) :=
  induction₃ fun _ _ _ _ => by simp [scalar_vadd_lat, add_assoc]

theorem mul_twist : ∀ δ (x y : NewLat G), mul x (twist δ y) = twist δ (mul x y) :=
  induction₃ fun _ _ _ _ => by simp [lat_scalar_vadd]

theorem val_mul : ∀ x y : NewLat G, val (mul x y) = G.dim * val x + G.dim * val y :=
  induction₂ fun _ _ _ => by simp only [mul_mk, val_mk, Tensor.val_lat, G.dim_eq, IsTwist.val_add]; ring

theorem cut_left : ∀ x y z, cut (G.tensor.left S) (mul x z) (mul y z) = mul (cut S x y) z :=
  induction₃ fun _ _ _ _ => by simp [Tensor.cut_left]

theorem cut_right : ∀ x y z, cut (G.tensor.right S) (mul x y) (mul x z) = mul x (cut S y z) :=
  induction₃ fun _ _ _ _ => by simp [Tensor.cut_right]

variable {S T}

theorem deg_mul_inf (hS : S.FinDeg) (hT : T.FinDeg) :
    ∀ x y, deg (mul x y) (G.tensor.left S ⊓ G.tensor.right T) = val T * deg x S + val S * deg y T :=
  induction₂ fun _ Y Z => by
    simp only [mul_mk, deg_mk, G.tensor.lat_deg_inf Y Z hS hT, Tensor.val_inf, IsTwist.val_add]; ring

theorem deg_mul_sup (hS : S.FinDeg) (hT : T.FinDeg) :
    ∀ x y, deg (mul x y) (G.tensor.left S ⊔ G.tensor.right T) + deg (mul x y) (G.tensor.left S ⊓ G.tensor.right T) =
      deg (mul x y) (G.tensor.left S) + deg (mul x y) (G.tensor.right T) :=
  induction₂ fun a Y Z => by
    simp only [mul_mk, deg_mk]
    linear_combination G.tensor.lat_deg_sup Y Z hS hT -
      val (a + a) * val_sup_add_val_inf (G.tensor.left S) (G.tensor.right T)

theorem slopesLE_mul {x y : NewLat G} {S' T' : G.Sub} {s t : ℝ} (h : SlopesLE (deg x) S' S s)
    (k : SlopesLE (deg y) T' T t) :
    SlopesLE (deg (mul x y)) (G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T')
      (G.tensor.left S ⊓ G.tensor.right T) (s + t) := by
  have ends := G.tensor.finLE h.finLE k.finLE
  refine ⟨ends.1, ends.2, ends.3, fun {X} fin ge le => ?_⟩
  have excess (Y Z : G.Lat) := G.tensor.slopeExcess_le Y.deg Z.deg h.finLE k.finLE
  generalize G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T' = N at ge excess ⊢
  have key : ∀ x' y', deg (mul x' y') X - deg (mul x' y') N ≤ (s + t) * (val X - val N) +
      ((val T - val T') * (2 * dist x' x) + (val S - val S') * (2 * dist y' y)) :=
    induction₂ fun a Y Z => by
      simp only [mul_mk, deg_mk, IsTwist.val_add]
      linarith [le_slopeExcess (G.tensor.lat Y Z).deg (s + val a + (t + val a)) fin ge le,
        excess Y Z (s + val a) (t + val a),
        mul_le_mul_of_nonneg_left (slopeExcess_le_dist h a Y) (sub_nonneg.2 (val_mono k.le)),
        mul_le_mul_of_nonneg_left (slopeExcess_le_dist k a Z) (sub_nonneg.2 (val_mono h.le))]
  simpa using key x y

variable (G) in
def bounded : Sublattice (NewLat G) where
  carrier := {x | ∃ α β, twist α (o G) ≤ x ∧ x ≤ twist β (o G)}
  supClosed' := fun _ ⟨α, β, h₁, h₂⟩ _ ⟨_, β', _, k₂⟩ =>
    ⟨α, β ⊔ β', h₁.trans le_sup_left, (sup_le_sup h₂ k₂).trans ((isShift_twist_left _).sup ..).ge⟩
  infClosed' := fun _ ⟨α, β, h₁, h₂⟩ _ ⟨α', _, k₁, _⟩ =>
    ⟨α ⊓ α', β, (inf_twist ..).trans_le (inf_le_inf h₁ k₁), inf_le_left.trans h₂⟩

variable {x y z : NewLat G}

theorem mem_of_between (hx : x ∈ bounded G) (hy : y ∈ bounded G) (ge : x ≤ z) (le : z ≤ y) : z ∈ bounded G :=
  have ⟨α, _, h, _⟩ := hx
  have ⟨_, β, _, k⟩ := hy
  ⟨α, β, h.trans ge, le.trans k⟩

theorem mk_mem : mk 0 Y ∈ bounded G :=
  have ⟨δ, h⟩ := Y.exists_boundedBy
  ⟨mk 0 (ofDepth G (-δ)), mk 0 (ofDepth G δ), by simpa [o] using h.ge, by simpa [o] using h.le⟩

theorem twist_mem (δ) (hx : x ∈ bounded G) : twist δ x ∈ bounded G :=
  have ⟨α, β, ge, le⟩ := hx
  ⟨δ + α, δ + β, by rw [add_twist, add_twist]; exact ⟨twist_mono le_rfl ge, twist_mono le_rfl le⟩⟩

theorem map_mem [KeepsScalars σ] (hx : x ∈ bounded G) : map σ x ∈ bounded G :=
  have ⟨α, β, ge, le⟩ := hx
  ⟨α, β, by simpa using (isShift_map σ).mono ge, by simpa using (isShift_map σ).mono le⟩

theorem mul_mem (hx : x ∈ bounded G) (hy : y ∈ bounded G) : mul x y ∈ bounded G := by
  obtain ⟨α, β, h₁, h₂⟩ := hx
  obtain ⟨α', β', k₁, k₂⟩ := hy
  have e (δ η) : twist (δ + η) (o G) = mul (twist δ (o G)) (twist η (o G)) := by
    rw [twist_mul, mul_twist, mul_o, add_twist]
  exact ⟨α + α', β + β', (e ..).trans_le (mul_mono h₁ k₁), (mul_mono h₂ k₂).trans (e ..).ge⟩

theorem exists_bound (hx : x ∈ bounded G) : ∃ δ : NewDepth G, 0 ≤ δ ∧ twist (-δ) (o G) ≤ x ∧ x ≤ twist δ (o G) :=
  have ⟨α, β, ge, le⟩ := hx
  ⟨0 ⊔ (-α ⊔ β), le_sup_left, (twist_mono (neg_le.1 (le_sup_left.trans le_sup_right)) le_rfl).trans ge,
    le.trans (twist_mono (le_sup_right.trans le_sup_right) le_rfl)⟩

theorem isComplete_Icc (Y Z : bounded G) : IsComplete (Icc Y Z) := by
  rw [← isComplete_image_iff isUniformEmbedding_subtype_val.isUniformInducing]
  convert (isClosed_Icc (a := Y.1) (b := Z.1)).isComplete
  exact Subset.antisymm (image_subset_iff.2 fun _ h => h) fun x h => ⟨⟨x, mem_of_between Y.2 Z.2 h.1 h.2⟩, h, rfl⟩

end NewLat

end FontaineMazurTheory.Scalars
