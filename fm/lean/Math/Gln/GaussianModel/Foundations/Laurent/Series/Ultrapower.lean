import Gln.GaussianModel.Foundations.Laurent.Series.Completion

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology
variable {ι κ μ F F' F'' : Type} [Countable ι] [Countable κ] [Countable μ] [OpField F] [OpField F'] [OpField F''] (U : Ultrafilter ι)
  {γ : Type*} [MulAction Sym γ] {z : γ}

instance : MulSemiringAction Sym (ι → F) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g _ _

theorem UltraPower.tendsto_limUnder (x : ι → F) : Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U fun i => ‖x i‖)) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => ‖x i‖)
    (univ_mem' (f := U.1) fun i => ⟨norm_nonneg (x i), rank_le_one _⟩)).imp fun _ => And.right

open UltraPower in
variable (F) in
def UltraPower.preField : PreField (ι → F) where
  rank x := limUnder U fun i => ‖x i‖
  one := Tendsto.limUnder_eq (by simp)
  add_le x y := le_of_tendsto_of_tendsto' (tendsto_limUnder U _) ((tendsto_limUnder U x).add (tendsto_limUnder U y)) fun _ => norm_add_le ..
  mul_le_left _ _ := le_of_tendsto_of_tendsto' (tendsto_limUnder U _) (tendsto_limUnder U _) fun _ => rank_mul_le_left ..
  mul_le_right _ _ := le_of_tendsto_of_tendsto' (tendsto_limUnder U _) (tendsto_limUnder U _) fun _ => rank_mul_le_right ..
  add {e f} a b c d := (((tendsto_limUnder U e).add (tendsto_limUnder U f)).congr fun i =>
    (rank_add (congrFun a i) (congrFun b i) (congrFun c i) (congrFun d i)).symm).limUnder_eq
  regular x ε p := by
    choose y e using fun i => OpField.regular (x i)
    replace e : x * y * x = x := funext e
    exact ⟨y * x * y, by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y), (Tendsto.limUnder_eq (by simp [← mul_assoc, e])).trans_lt p⟩
  lies := Nominal.lies
  commute h := funext fun i => ((h.symm.apply i).symm.apply i).commute
  tensor {e f} _ _ h := (((tendsto_limUnder U e).mul (tendsto_limUnder U f)).congr fun i => ((h.symm.apply i).symm.apply i).rank_mul.symm).limUnder_eq
  exists_fraction := let ⟨x, h⟩ := OpField.exists_fraction (R := F); ⟨fun _ => x, by rwa [tendsto_const_nhds.limUnder_eq]⟩
  swaps g T x c f := by
    choose θ u l e using fun i => OpField.swaps g T (x · i) c f
    exact ⟨θ, Pi.isUnit_iff.2 u, lies_pi.2 l, fun n => funext fun i => e i n⟩

variable (F) in
def UltraPower : Type := (UltraPower.preField F U).Completion

namespace UltraPower

instance : OpField (UltraPower F U) := (preField F U).instOpFieldCompletion

def mk : (ι → F) →+* UltraPower F U := (preField F U).of

theorem tendsto_rank (x : ι → F) : Tendsto (fun i => ‖x i‖) U (𝓝 ‖mk U x‖) := by convert tendsto_limUnder U x using 2; exact (preField F U).rank_of x
@[simp] theorem smul_mk (g : Sym) (x : ι → F) : g • mk U x = mk U fun i => g • x i := ((preField F U).of_smul g x).symm
theorem denseRange_mk : DenseRange (mk (F := F) U) := (preField F U).denseRange_of

attribute [irreducible] mk UltraPower

theorem mk_eq_zero {x : ι → F} : mk U x = 0 ↔ Tendsto x U (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, ← norm_eq_zero]
  exact ⟨fun e => e ▸ tendsto_rank U x, tendsto_nhds_unique (tendsto_rank U x)⟩

theorem mk_eq_mk {x y : ι → F} : mk U x = mk U y ↔ Tendsto (fun i => ‖x i - y i‖) U (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero, tendsto_zero_iff_norm_tendsto_zero]; rfl

theorem mk_congr {x y : ι → F} (h : ∀ᶠ i in U, x i = y i) : mk U x = mk U y := (mk_eq_mk U).2 (tendsto_nhds_of_eventually_eq (h.mono (by simp +contextual)))

theorem mk_surjective : Surjective (mk (F := F) U) := fun w => by
  choose x d using fun n : ℕ => (denseRange_mk U).exists_dist_lt w (ε := 1 / 2 ^ n) (by positivity)
  let y (n : ℕ) : ι → F := n.rec (x 0) fun n y i => if dist (y i) (x (n + 1) i) ≤ 4 / 2 / 2 ^ n then x (n + 1) i else y i
  have s (n i) : y (n + 1) i = if dist (y n i) (x (n + 1) i) ≤ 4 / 2 / 2 ^ n then x (n + 1) i else y n i := rfl
  have t (x y : ι → F) : Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (mk U x) (mk U y))) := by simpa [dist_eq_norm] using tendsto_rank U (x - y)
  have e (n) : mk U (y n) = mk U (x n) := by
    induction n with
    | zero => rfl
    | succ n e =>
      refine mk_congr U (((t (y n) (x (n + 1))).eventually_le_const ?_).mono fun i h => (s n i).trans (ite_eq_left h))
      have := d (n + 1)
      grw [← n.le_add_right 1] at this
      · rw [e]; exact ((dist_triangle_left _ _ w).trans_lt (add_lt_add (d n) this)).trans_eq (by ring)
      · norm_num
  have c (i n) : dist (y n i) (y (n + 1) i) ≤ 4 / 2 / 2 ^ n := by rw [s]; split_ifs with h; exacts [h, by simp; positivity]
  choose v l using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (c i))
  refine ⟨v, dist_le_zero.1 (ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop 5) fun n => ?_)⟩
  have := le_of_tendsto' (t (y n) v) fun i => dist_le_of_le_geometric_two_of_tendsto (c i) (l i) n
  grw [dist_triangle_left _ _ (mk U (y n)), this, e, dist_comm, d]; exact le_of_eq (by ring)

theorem mk_apart {x : ι → F} (h : x ⫫ z) : mk U x ⫫ z := h.of fun g e => (smul_mk ..).trans (congrArg _ e)
theorem lies_mk {x : ι → F} {S} (h : ∀ i, Lies S (x i)) : Lies S (mk U x) := (lies_pi.2 h).of fun g e => (smul_mk ..).trans (congrArg _ e)

theorem exists_mk_apart {w : UltraPower F U} (h : w ⫫ z) : ∃ x, mk U x = w ∧ x ⫫ z := by
  obtain ⟨x, rfl⟩ := mk_surjective U w
  obtain ⟨g, e, a⟩ := h.exists_copy x
  exact ⟨g • x, (smul_mk ..).symm.trans e, a⟩

def diag : F →ₒ UltraPower F U :=
  ⟨(mk U).comp (Pi.constRingHom ι F), fun g _ => (smul_mk U g _).symm, fun _ => tendsto_nhds_unique (tendsto_rank U _) tendsto_const_nhds⟩

@[simp] theorem mk_const (x : F) : mk U (fun _ => x) = diag U x := rfl

variable {U} {V : Ultrafilter κ} {W : Ultrafilter μ}

theorem exists_hom (φ : F →ₒ F') {f : κ → ι} (h : Tendsto f V U) : ∃ ψ : UltraPower F U →ₒ UltraPower F' V, ∀ x, ψ (mk U x) = mk V fun k => φ (x (f k)) := by
  obtain ⟨Φ, e⟩ : ∃ Φ : (ι → F) →+* κ → F', ∀ x, Φ x = fun k => φ (x (f k)) := ⟨RingHom.pi fun k => φ.toRingHom.comp (Pi.evalRingHom _ (f k)), fun _ => rfl⟩
  simp only [← e]
  refine OpHom.exists_extension (A := ι → F) (i := mk U) (denseRange_mk U) (fun g x => (smul_mk U g x).symm) ((mk V).comp Φ) (by simp [e]) fun x => ?_
  exact tendsto_nhds_unique (tendsto_rank V (Φ x)) (((tendsto_rank U x).comp h).congr (by simp [e]))

variable (U) in
def map (φ : F →ₒ F') : UltraPower F U →ₒ UltraPower F' U := (exists_hom φ (tendsto_id (x := U.1))).choose

def reindex (f : κ → ι) (h : Tendsto f V U) : UltraPower F U →ₒ UltraPower F V := (exists_hom (.id F) h).choose

variable (φ : F →ₒ F') (ψ : F' →ₒ F'') {f : κ → ι} {h : Tendsto f V U}

@[simp] theorem map_mk (x : ι → F) : map U φ (mk U x) = mk U fun i => φ (x i) := (exists_hom φ (tendsto_id (x := U.1))).choose_spec x
@[simp] theorem reindex_mk (x : ι → F) : reindex f h (mk U x) = mk V fun k => x (f k) := (exists_hom (.id F) h).choose_spec x

attribute [irreducible] map reindex

theorem hom_ext {φ ψ : UltraPower F U →ₒ F'} (h : ∀ x, φ (mk U x) = ψ (mk U x)) : φ = ψ := OpHom.ext_dense (denseRange_mk U) h

@[simp] theorem map_diag (x : F) : map U φ (diag U x) = diag U (φ x) := map_mk ..
@[simp] theorem map_comp_diag : (map U φ).comp (diag U) = (diag U).comp φ := OpHom.ext (map_diag φ)
@[simp] theorem map_id : map U (.id F) = .id _ := hom_ext (by simp)
@[simp] theorem map_comp_map : (map U ψ).comp (map U φ) = map U (ψ.comp φ) := hom_ext (by simp)
@[simp] theorem reindex_diag (x : F) : reindex f h (diag U x) = diag V x := reindex_mk ..
@[simp] theorem reindex_comp_diag : (reindex f h).comp (diag U) = diag (F := F) V := OpHom.ext reindex_diag

@[simp] theorem reindex_comp_reindex {e : μ → κ} {k : Tendsto e W V} : (reindex e k).comp (reindex f h) = reindex (F := F) (f ∘ e) (h.comp k) :=
  hom_ext (by simp)

theorem map_comp_reindex : (map V φ).comp (reindex f h) = (reindex f h).comp (map U φ) := hom_ext (by simp)

instance {p : ℕ} [CharP (Scalar F) p] : CharP (Scalar (UltraPower F U)) p := ((diag U).scalar.charP_iff_charP p).1 ‹_›

end UltraPower
end GaussianFoundations.Laurent
