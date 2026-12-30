import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.NewtonPotential

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin
open Subgroup (normalizer)

abbrev Spin.units (H : Subgroup S3) : Subgroup ℍˣ := H.map (unitSphereToUnits ℍ)

abbrev Spin.Nor (H : Subgroup S3) : Subgroup ℍˣ := normalizer (Spin.units H)

namespace Shape
variable {D D' : Type*} [Group D] [TopologicalSpace D] [Group D'] [TopologicalSpace D'] (S : Shape D) {σ τ : D} {g p q : S3} {N M : Subgroup D}

theorem mem_graph_of_mem (m : (σ, p) ∈ S.graph) : (σ, q) ∈ S.graph ↔ p⁻¹ * q ∈ S.H := by rw [← S.graph.mul_mem_cancel_left (inv_mem m)]; simp
theorem mem_graph : (σ, q) ∈ S.graph ↔ (S.rot σ)⁻¹ * q ∈ S.H := S.mem_graph_of_mem (S.rot_mem σ)

theorem mem_normalizer (m : (σ, q) ∈ S.graph) : q ∈ normalizer S.H := Subgroup.mem_normalizer_iff.2 fun h => by
  rw [mem_H, ← S.graph.mul_mem_cancel_left m, ← S.graph.mul_mem_cancel_right (inv_mem m)]; simp

theorem rot_mem_normalizer (σ : D) : S.rot σ ∈ normalizer S.H := S.mem_normalizer (S.rot_mem σ)
theorem rot_one_mem : S.rot 1 ∈ S.H := S.rot_mem 1
theorem rot_mul_mem (σ τ : D) : (σ * τ, S.rot σ * S.rot τ) ∈ S.graph := S.graph.mul_mem (S.rot_mem σ) (S.rot_mem τ)
theorem rot_inv_mem (σ : D) : (σ⁻¹, (S.rot σ)⁻¹) ∈ S.graph := S.graph.inv_mem (S.rot_mem σ)
theorem rot_pow_mem (σ : D) (n : ℕ) : (σ ^ n, S.rot σ ^ n) ∈ S.graph := S.graph.pow_mem (S.rot_mem σ) n

theorem newton_rot_left (σ : D) (a b : ℍ) : newton S.H a (b * (S.rot σ).1⁻¹) = newton S.H (a * (S.rot σ).1) b :=
  newton_mul_inv (S.rot_mem_normalizer σ) a b

theorem newton_rot (m : (σ, q) ∈ S.graph) (a b : ℍ) : newton S.H a (b * (S.rot σ).1⁻¹) = newton S.H a (b * q.1⁻¹) := by
  rw [newton_rot_left, newton_mul_inv (S.mem_normalizer m), ← newton_mul_mem_left (S.mem_graph.1 m), mul_assoc, ← Metric.unitSphere.coe_mul, mul_inv_cancel_left]

@[simp] theorem newton_rot_one (a b : ℍ) : newton S.H a (b * (S.rot 1).1⁻¹) = newton S.H a b := by simp [S.newton_rot (σ := 1) (q := 1) S.graph.one_mem]

theorem newton_rot_mul (σ τ : D) (a b : ℍ) :
    newton S.H a (b * (S.rot (σ * τ)).1⁻¹) = newton S.H a (b * (S.rot τ).1⁻¹ * (S.rot σ).1⁻¹) := by simp [S.newton_rot (S.rot_mul_mem σ τ), mul_assoc]

theorem newton_rot_inv (σ : D) (a b : ℍ) : newton S.H a (b * (S.rot σ⁻¹).1⁻¹) = newton S.H b (a * (S.rot σ).1⁻¹) := by
  rw [S.newton_rot (S.rot_inv_mem σ), S.newton_rot_left σ, newton_comm]; simp

theorem continuous_comp_rot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → S3 → Y} {σ : X → D} (c : Continuous ↿f) (cσ : Continuous σ)
    (i : ∀ x q, (σ x, q) ∈ S.graph → f x q = f x (S.rot (σ x))) : Continuous fun x => f x (S.rot (σ x)) := continuous_iff_isClosed.2 fun C k => by
  convert isClosedMap_fst_of_compactSpace _ ((S.closed.preimage (cσ.prodMap continuous_id)).inter (k.preimage c))
  exact Set.ext fun x => ⟨fun m => ⟨(x, S.rot (σ x)), ⟨S.rot_mem _, m⟩, rfl⟩, by rintro ⟨x, ⟨a, b⟩, rfl⟩; exact mem_of_eq_of_mem (s := C) (i _ _ a).symm b⟩

theorem continuous_rot : Continuous fun σ => (S.rot σ : S3 ⧸ S.H) :=
  S.continuous_comp_rot (f := fun _ q => (q : S3 ⧸ S.H)) (QuotientGroup.continuous_mk.comp continuous_snd) continuous_id
    fun _ _ m => (QuotientGroup.eq.2 (S.mem_graph.1 m)).symm

def hom (e : S.H = ⊥) : D →* S3 := .mk' S.rot fun σ τ => by simpa [e, inv_mul_eq_one] using S.mem_graph.1 (S.rot_mul_mem σ τ)

@[simp] theorem coe_hom (e : S.H = ⊥) : ⇑(S.hom e) = S.rot := rfl
theorem mem_graph_of_bot (e : S.H = ⊥) : (σ, q) ∈ S.graph ↔ S.rot σ = q := by rw [mem_graph, e, Subgroup.mem_bot, inv_mul_eq_one]

theorem continuous_hom (e : S.H = ⊥) : Continuous (S.hom e) :=
  S.continuous_comp_rot (f := fun _ q => q) continuous_snd continuous_id fun _ _ m => ((S.mem_graph_of_bot e).1 m).symm

theorem image_of_bot (e : S.H = ⊥) (N : Subgroup D) : S.image N = N.map (S.hom e) := by ext; simp [mem_image, S.mem_graph_of_bot e]

def ofHom (f : D →* S3) (c : Continuous f) : Shape D := ⟨f.graph, isClosed_eq (c.comp continuous_fst) continuous_snd, fun σ => ⟨f σ, rfl⟩⟩

@[simp] theorem ofHom_H (f : D →* S3) (c : Continuous f) : (ofHom f c).H = ⊥ := by ext; rw [mem_H, Subgroup.mem_bot]; exact eq_comm.trans (by rw [map_one])
@[simp] theorem ofHom_rot (f : D →* S3) (c : Continuous f) : (ofHom f c).rot = f := funext fun σ => Eq.symm ((ofHom f c).rot_mem σ)

theorem H_le_image (N : Subgroup D) : S.H ≤ S.image N := fun _ m => S.mem_image.2 ⟨1, N.one_mem, m⟩
theorem image_le_normalizer (N : Subgroup D) : S.image N ≤ normalizer S.H := fun _ m => S.mem_normalizer (S.mem_image.1 m).choose_spec.2
theorem image_mono (l : N ≤ M) : S.image N ≤ S.image M := fun _ m => S.mem_image.2 ((S.mem_image.1 m).imp fun _ => .imp_left (l ·))
@[simp] theorem image_bot : S.image ⊥ = S.H := by ext; simp [mem_image]
theorem rot_mem_image (m : σ ∈ N) : S.rot σ ∈ S.image N := S.mem_image.2 ⟨σ, m, S.rot_mem σ⟩

theorem image_eq_H : S.image N = S.H ↔ ∀ σ ∈ N, S.rot σ ∈ S.H :=
  ⟨fun e _ m => e ▸ S.rot_mem_image m, fun h => (S.H_le_image N).antisymm' fun _ m =>
    have ⟨σ, n, m⟩ := S.mem_image.1 m
    (S.H.mul_mem_cancel_left (inv_mem (h σ n))).1 (S.mem_graph.1 m)⟩

theorem isClosed_image (c : IsCompact (N : Set D)) : IsClosed (S.image N : Set S3) :=
  (((c.prod isCompact_univ).inter_left S.closed).image continuous_snd).isClosed

instance isClosed_image' [CompactSpace N] : IsClosed (S.image N : Set S3) := S.isClosed_image (isCompact_iff_compactSpace.2 ‹_›)

theorem mem_normalizer_image [n : N.Normal] (m : (σ, q) ∈ S.graph) : q ∈ normalizer (S.image N) :=
  have k {σ q h} (m : (σ, q) ∈ S.graph) (k : h ∈ S.image N) : q * h * q⁻¹ ∈ S.image N :=
    have ⟨τ, a, b⟩ := S.mem_image.1 k
    S.mem_image.2 ⟨_, n.conj_mem τ a σ, by simpa only [Prod.inv_mk, Prod.mk_mul_mk] using mul_mem (mul_mem m b) (inv_mem m)⟩
  Subgroup.mem_normalizer_iff.2 fun _ => ⟨k m, fun h => by simpa [mul_assoc] using k (σ := σ⁻¹) (q := q⁻¹) (S.graph.inv_mem m) h⟩

theorem normal_H (e : S.image N = ⊤) : S.H.Normal := Subgroup.normalizer_eq_top_iff.1 (top_unique (e ▸ S.image_le_normalizer N))

def conj (g : S3) : Shape D where
  graph := S.graph.comap ((MonoidHom.id D).prodMap (MulAut.conj g⁻¹).toMonoidHom)
  closed := S.closed.preimage (continuous_id.prodMap (IsTopologicalGroup.continuous_conj g⁻¹))
  onto σ := ⟨g * S.rot σ * g⁻¹, by simp [mul_assoc]⟩

@[simp] theorem mem_conj : (σ, q) ∈ (S.conj g).graph ↔ (σ, g⁻¹ * q * g) ∈ S.graph := by simp [conj]
@[simp] theorem conj_H : (S.conj g).H = conjBy g S.H := by ext; simp
@[simp] theorem conj_image : (S.conj g).image N = conjBy g (S.image N) := by ext; simp [mem_image]

theorem newton_conj (g : S3) (σ : D) (a b : ℍ) :
    newton (S.conj g).H (a * g.1⁻¹) (b * g.1⁻¹ * ((S.conj g).rot σ).1⁻¹) = newton S.H a (b * (S.rot σ).1⁻¹) := by
  rw [newton_rot (q := g * S.rot σ * g⁻¹)] <;> simp [mul_assoc, newton_conjBy, ne_zero_of_mem_unit_sphere g]

def comap (π : D' →* D) (c : Continuous π) : Shape D' :=
  ⟨S.graph.comap (π.prodMap (.id S3)), S.closed.preimage (c.prodMap continuous_id), fun σ => S.onto (π σ)⟩

section
variable (π : D' →* D) (c : Continuous π)
@[simp] theorem mem_comap {σ : D'} : (σ, q) ∈ (S.comap π c).graph ↔ (π σ, q) ∈ S.graph := .rfl
@[simp] theorem comap_H : (S.comap π c).H = S.H := by ext; simp
@[simp] theorem comap_image (N : Subgroup D') : (S.comap π c).image N = S.image (N.map π) := by ext; simp [mem_image]

theorem newton_comap (σ : D') (a b : ℍ) :
    newton (S.comap π c).H a (b * ((S.comap π c).rot σ).1⁻¹) = newton S.H a (b * (S.rot (π σ)).1⁻¹) := by rw [newton_rot (q := S.rot (π σ))] <;> simp
end

def map (π : D →* D') (c : IsProperMap π) (s : Surjective π) : Shape D' :=
  ⟨S.graph.map (π.prodMap (.id S3)), (c.prodMap isProperMap_id).isClosedMap _ S.closed, s.forall.2 fun σ => ⟨_, _, S.rot_mem σ, rfl⟩⟩

section
variable (π : D →* D') (c : IsProperMap π) (s : Surjective π)
theorem mem_map {τ : D'} : (τ, q) ∈ (S.map π c s).graph ↔ ∃ σ, π σ = τ ∧ (σ, q) ∈ S.graph := by simp [map, -Subtype.exists, and_comm]
@[simp] theorem map_H : (S.map π c s).H = S.image π.ker := by ext; simp [mem_image, mem_map]
@[simp] theorem map_image (N : Subgroup D') : (S.map π c s).image N = S.image (N.comap π) := by ext; simp [mem_image, mem_map]

theorem newton_map (σ : D) (a b : ℍ) :
    newton (S.map π c s).H a (b * ((S.map π c s).rot (π σ)).1⁻¹) = newton (S.image π.ker) a (b * (S.rot σ).1⁻¹) := by
  rw [newton_rot _ ((S.mem_map π c s).2 ⟨σ, rfl, S.rot_mem σ⟩), map_H]
end

theorem exists_hom (ξ : D →* Multiplicative ℝ) (c : Continuous ξ) :
    ∃ u : D →* Nor S.H ⧸ (Spin.units S.H).subgroupOf (Nor S.H), Continuous u ∧
      (∀ σ, ∃ n : Nor S.H, n = u σ ∧ n.1.1 = Real.exp ((ξ σ).toAdd / 2) • (S.rot σ).1) ∧
      ∀ σ (n : Nor S.H), n = u σ ↔ ∃ q, (σ, q) ∈ S.graph ∧ n.1.1 = Real.exp ((ξ σ).toAdd / 2) • q.1 := by
  obtain ⟨w, e⟩ : ∃ w : D × S3 →* ℍˣ, ∀ x, (w x).1 = Real.exp ((ξ x.1).toAdd / 2) • x.2.1 :=
    ⟨MonoidHom.toHomUnits ⟨⟨fun x : D × S3 => Real.exp ((ξ x.1).toAdd / 2) • x.2.1, by simp⟩, fun x y => by
      simp [add_div, Real.exp_add, smul_smul, mul_comm]⟩, fun _ => rfl⟩
  have one q : unitSphereToUnits ℍ q = w (1, q) := Units.ext (by simp [e])
  have k {x h} (m : x ∈ S.graph) : h ∈ Spin.units S.H → w x * h * (w x)⁻¹ ∈ Spin.units S.H := by
    rintro ⟨h, n, rfl⟩
    refine ⟨_, (Subgroup.mem_normalizer_iff.1 (S.mem_normalizer m) h).1 n, ?_⟩
    rw [one, one, ← map_inv, ← map_mul, ← map_mul]; exact congrArg w (Prod.ext (by simp) rfl)
  let v : S.graph →* Nor S.H := (w.comp S.graph.subtype).codRestrict _ fun x =>
    Subgroup.mem_normalizer_iff.2 fun _ => ⟨k x.2, fun h => by simpa [mul_assoc] using k (inv_mem x.2) h⟩
  let u σ : Nor S.H ⧸ (Spin.units S.H).subgroupOf (Nor S.H) := v ⟨_, S.rot_mem σ⟩
  have key σ (n : Nor S.H) : n = u σ ↔ ∃ q, (σ, q) ∈ S.graph ∧ n.1 = w (σ, q) := by
    refine (eq_comm.trans QuotientGroup.eq).trans ((Equiv.mulLeft (S.rot σ)).exists_congr fun h => and_congr (by rw [mem_graph]; simp) ?_)
    change _ = (w (σ, S.rot σ))⁻¹ * n.1 ↔ _
    rw [eq_inv_mul_iff_mul_eq, one, ← map_mul, eq_comm]; simp
  have val (x : S.graph) : v x = u x.1.1 := (key _ _).2 ⟨_, x.2, rfl⟩
  have cw : Continuous w := Units.isEmbedding_val₀.continuous_iff.2 (by simp only [comp_def, e]; have := continuous_toAdd.comp c; fun_prop)
  refine ⟨.mk' u fun σ τ => (val (⟨_, S.rot_mem σ⟩ * ⟨_, S.rot_mem τ⟩)).symm.trans (by rw [map_mul]; rfl), ?_, fun σ => ⟨_, rfl, e _⟩,
    fun σ n => (key σ n).trans (by simp only [Units.ext_iff, e])⟩
  exact ((isClosedMap_fst_of_compactSpace.comp S.closed.isClosedMap_subtype_val).isQuotientMap (by fun_prop)
    fun σ => ⟨⟨_, S.rot_mem σ⟩, rfl⟩).continuous_iff.2 ((QuotientGroup.continuous_mk.comp ((cw.comp continuous_subtype_val).subtype_mk _)).congr val)

end Shape
end QuaternionForms
