import Gln.GaussianModel.SteinbergForms.Canonical.Langton.LangtonLemma

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter Matrix Move Topology
open Fintype (card)
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G A B Z : Cx 𝔅} {w : σ → ℝ} {n : ℤ} {r : ℝ}

theorem pure_split (a : Pure A w n) (b : Pure B w n) (e : A.ι ↪ B.ι) : a.map b (submatrix 1 id e) ≫ b.map a (submatrix 1 e id) = 𝟙 A := by
  rw [Pure.map_comp, ← submatrix_mul _ _ _ _ _ Function.bijective_id]; simp

namespace Invariant
variable (δ : Invariant 𝔅)

theorem like (p : Like F G) : δ F = δ G := δ.iso (asIso p.map)
theorem comm : δ (F ⊠ A) = δ (A ⊠ F) := (δ.move ..).symm.trans (δ.like (Cx.swap F A))
theorem assoc : δ (F ⊠ A ⊠ B) = δ (F ⊠ (A ⊠ B)) := (δ.move ..).symm.trans (δ.like (Cx.assoc F A B))

@[simps] def tensor (Z : Cx 𝔅) : Invariant 𝔅 where
  val F := δ (F ⊠ Z)
  iso e := δ.iso ⟨e.hom ⊡ 𝟙 Z, e.inv ⊡ 𝟙 Z, by simp, by simp⟩
  move g F := by
    obtain ⟨k, l, r, -⟩ := exists_join (left * g) right (by simp)
    rw [← δ.move k (F ⊠ Z), eq_comm]
    exact δ.like { e := .refl _, line _ := by simp [smul_smul, l, r], deg _ := rfl, d i j := by entries [smul_smul, l, r] }
  copies F a := by intros; rw [δ.comm, ← δ.assoc, δ.copies, δ.comm]

instance : SMul ℝ≥0 (Invariant 𝔅) :=
  ⟨fun c δ => ⟨(c * δ ·), fun e => by rw [δ.iso e], by simp [δ.move], by simp [δ.copies, mul_left_comm]⟩⟩

@[simp] theorem smul_val (c : ℝ≥0) : (c • δ) F = c * δ F := rfl

def line (t : ℝ) : ℝ := δ (free (𝔅.O fun _ => t) Unit 0)

theorem pure' (a : Pure A w 0) : δ A = card A.ι * δ (free (𝔅.O w) Unit 0) := by
  have b : Pure (free (𝔅.O w) Unit 0 ⊠ free ⟨1, 𝔅.one_mem⟩ A.ι 0) w 0 := ⟨by simp, by simp⟩
  refine .trans (δ.iso ⟨_, _, pure_split a b (Equiv.punitProd _).symm.toEmbedding, ?_⟩) (δ.copies ..)
  rw [Pure.map_comp, ← b.map_one]; congr 1; ext; simp [mul_apply, one_apply, Prod.ext_iff]

theorem pure {t} (a : Pure A (fun _ => t) 0) : δ A = card A.ι * δ.line t := δ.pure' a

@[simp] theorem line_zero : (δ.tensor F).line 0 = δ F := by simpa [δ.comm (A := F)] using ((δ.tensor F).pure (t := 0) pure_unit).symm

end Invariant

variable {K K' : Theory 𝔅} {W : Window σ} {δ : Invariant 𝔅}

theorem size_tensor (f : F ⟶ G) : size (K.tensor Z) W f = size K W (f ⊡ 𝟙 Z) := by simp only [size, ← twist_tensor, tensor_ρ]
theorem defect_tensor : defect (K.tensor Z) W F = defect K W (F ⊠ Z) := by simp [defect, size_tensor]
theorem defect_comm : defect (K.tensor Z) W F = defect (K.tensor F) W Z := by simp only [defect, size_tensor]; simp only [size, Theory.comm _ (𝟙 F)]
@[simp] theorem size_smul (c : ℝ≥0) (f : F ⟶ G) : size (c • K) W f = c * size K W f := by simp [size, Finset.mul_sum]
@[simp] theorem defect_smul (c : ℝ≥0) : defect (c • K) W F = c * defect K W F := size_smul ..

namespace Adds
variable (h : Adds K W δ)
include h

theorem tensor (Z) : Adds (K.tensor Z) W (δ.tensor Z) where
  abs_le F := by simpa [size_tensor] using h.abs_le _
  cone f := by
    have : defect K W (Cx.cone f ⊠ Z) = defect K W _ := Finset.sum_congr rfl fun _ _ => h_like _ (coneLike f Z)
    simpa only [defect_tensor, Invariant.tensor_val, δ.like (coneLike f Z), this] using h.cone (f ⊡ 𝟙 Z)

theorem smul (c : ℝ≥0) : Adds (c • K) W (c • δ) where
  abs_le F := by simp; grw [h.abs_le]
  cone f := by simp [← mul_sub, ← mul_add]; grw [h.cone]

theorem fib (f : F ⟶ G) : |δ F - δ (fib f) - δ G| ≤ defect K W (fib f) + defect K W F + 3 * defect K W G := by
  obtain ⟨u, -, e⟩ := exists_factor (𝟙 (Cx.fib f))
  simp only [h_cone _ (𝟙 _), sub_self, add_zero] at e
  have z (W) : size K W (𝟙 (Cx.cone u)) = 0 := Finset.sum_eq_zero fun _ _ => e _
  have a := h.abs_le (Cx.cone u)
  have b := h.cone u
  have c := h.cone (𝟙 _ ≫ Cx.ker f)
  have d : defect K W (Cx.cone (𝟙 _ ≫ Cx.ker f)) ≤ defect K W G := Finset.sum_le_sum fun _ _ => (h_le_fibre _ u).trans (by simpa [e] using le_target ..)
  have : defect K W (Cx.cone u) = 0 := z _
  rw [z] at a; rw [_root_.abs_le] at a b c ⊢; constructor <;> linarith

theorem sec {t N} (s : Sec 𝔅 t N) (E) : |N * δ E - ((card s.B.ι : ℝ≥0)⁻¹ • δ.tensor (Cx.fib s.x)) E - (δ.tensor E).line t| ≤
    defect ((K.cut s).tw (-1) 0) W E + N * defect K W E + 3 * defect (K.tw 0 t) W E := by
  have := ((h.tensor E).smul (card s.B.ι)⁻¹).fib s.x
  simp only [Invariant.smul_val, (δ.tensor E).pure (t := 0) s.source, (δ.tensor E).pure s.target] at this
  simpa [defect_comm (Z := E), tensor_source, tensor_target, tensor_fib, cut, s.ratio', mul_assoc, δ.comm (A := E)] using this

end Adds

theorem level_tensor (j) (f : F ⟶ G) : level (K.tensor Z) W j f = level K W j (f ⊡ 𝟙 Z) := by simp only [level, ← twist_tensor, tensor_ρ]
@[simp] theorem level_smul (c : ℝ≥0) (j) (f : F ⟶ G) : level (c • K) W j f = c * level K W j f := by simp [level, Finset.mul_sum]

theorem Gauge.tensor {U C θ} (h : Gauge K W U C θ δ) (c : ℝ≥0) (Z) : Gauge (c • K.tensor Z) W U C θ (c • δ.tensor Z) := by
  refine ⟨fun F => ?_, fun f => ?_, fun f => ?_⟩ <;> simp [level_tensor, size_tensor, mul_left_comm _ (c : ℝ), ← mul_add] <;> gcongr
  · exact h.abs_le _
  · simpa only [level, h_like _ (coneLike f Z)] using h.sub (f ⊡ 𝟙 Z)
  · simpa only [size, h_like _ (coneLike f Z), δ.like (coneLike f Z)] using h.quot (f ⊡ 𝟙 Z)

theorem size_nonneg (K : Theory 𝔅) (W) (f : F ⟶ G) : 0 ≤ size K W f := Finset.sum_nonneg (by simp)

variable {I : Type} {l : Ultrafilter I}

section
variable {L : I → Theory 𝔅} (h : ∀ {F G : Cx 𝔅} (f : F ⟶ G), Tendsto (fun i => (L i).ρ f) l (𝓝 (K'.ρ f)))
include h
theorem tendsto_size (W) (f : F ⟶ G) : Tendsto (fun i => size (L i) W f) l (𝓝 (size K' W f)) := tendsto_finsetSum _ fun _ _ => h _
theorem tendsto_level (W j) (f : F ⟶ G) : Tendsto (fun i => level (L i) W j f) l (𝓝 (level K' W j f)) := tendsto_finsetSum _ fun _ _ => h _
end

theorem exists_tendsto {f : I → ℝ} {M} (h : ∀ᶠ i in l, |f i| ≤ M) : ∃ x, Tendsto f l (𝓝 x) :=
  (isCompact_Icc.ultrafilter_le_nhds' (l.map f) (h.mono fun _ => abs_le.1)).imp fun _ h => h.2

theorem Invariant.exists_limit {δ : I → Invariant 𝔅} {f : I → Cx 𝔅 → ℝ} {g : Cx 𝔅 → ℝ} (b : ∀ i F, |δ i F| ≤ f i F) (h : ∀ F, Tendsto (f · F) l (𝓝 (g F))) :
    ∃ δ' : Invariant 𝔅, ∀ F, Tendsto (δ · F) l (𝓝 (δ' F)) := by
  choose x t using fun F => exists_tendsto (((h F).eventually_le_const (lt_add_one _)).mono fun i => (b i F).trans)
  exact ⟨⟨x, fun e => tendsto_nhds_unique ((t _).congr fun _ => iso _ e) (t _), fun _ _ => tendsto_nhds_unique ((t _).congr fun _ => Invariant.move ..) (t _),
    fun _ _ => tendsto_nhds_unique ((t _).congr fun _ => copies ..) ((t _).const_mul _)⟩, t⟩

theorem Balanced.exists_limit {S : Sides 𝔅 r} (β : Balanced K W δ S) (c : I → ℝ≥0) (Z : I → Cx 𝔅) {w M : ℝ} (u : ∀ i j s, 𝔅.width ((Z i).line j) s ∈ Set.Icc 0 w)
    (v : ∀ᶠ i in l, c i * card (Z i).ι ≤ M) (h : ∀ {F G : Cx 𝔅} (f : F ⟶ G), Tendsto (fun i => (c i • K.tensor (Z i)).ρ f) l (𝓝 (K'.ρ f))) :
    ∃ δ', Balanced K' W δ' S ∧ ∀ F, Tendsto (fun i => (c i • δ.tensor (Z i)) F) l (𝓝 (δ' F)) := by
  have a i := (β.tensor (Z i)).smul (c i)
  have s {F G : Cx 𝔅} {W} {f : F ⟶ G} := tendsto_size h W f
  have e {F G : Cx 𝔅} {W j} {f : F ⟶ G} := tendsto_level h W j f
  obtain ⟨δ', t⟩ := Invariant.exists_limit (fun i => (a i).abs_le) fun _ => s
  refine ⟨δ', ⟨⟨fun F => le_of_tendsto_of_tendsto' (t F).abs s fun i => (a i).abs_le F,
    fun f => le_of_tendsto_of_tendsto' (((t _).sub (t _)).sub (t _)).abs ((s.add s).add s) fun i => (a i).cone f⟩, fun p R ε z => ?_⟩, t⟩
  obtain ⟨θ, ⟨o, le⟩, z⟩ : ∃ θ : ℝ≥0, (M * θ < ε ∧ θ ≤ ε) ∧ 0 < θ := (((((NNReal.continuous_coe.const_mul M).tendsto 0).eventually_lt_const (by simpa)).and
    (eventually_le_nhds z)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := .Ioi 0))).exists
  obtain ⟨b, U, C, ψ, m, g, x, y⟩ := β.side p (R + w) θ z
  replace g i := g.tensor (c i) (Z i)
  obtain ⟨ψ', q⟩ := Invariant.exists_limit (fun i => (g i).abs_le) fun _ => e.const_mul _
  refine ⟨b, U, C, ψ', m, ⟨fun F => le_of_tendsto_of_tendsto' (q F).abs (e.const_mul _) fun i => (g i).abs_le F,
    fun f => le_of_tendsto_of_tendsto' (q _) ((q _).add (e.const_mul _)) fun i => (g i).sub f,
    fun f => le_of_tendsto_of_tendsto' (q _) (((q _).add ((s.add s).const_mul _)).add (e.const_mul _)) fun i => ((g i).quot f).trans ?_⟩,
    fun F k => le_of_tendsto (q F) (v.mono fun i v => ?_),
    fun F => le_of_tendsto_of_tendsto' (t F).abs (((q F).add (s.const_mul _)).add ((s.add e).const_mul _)) fun i => ?_⟩
  · gcongr; exact add_nonneg (size_nonneg ..) (size_nonneg ..)
  · grw [Invariant.smul_val, Invariant.tensor_val, x _ fun j s => by have := k j.1 s; have := u i j.2 s; simp; grind, ← o, ← v]; simp; linarith
  · have := size_nonneg K W (𝟙 (F ⊠ Z i))
    simp [size_tensor, level_tensor, mul_left_comm _ (c i : ℝ), ← mul_add] at y ⊢; grw [y, le]
    simp only [defect, level, Theory.right_comm _ _ b.x, tensor_id, le_rfl]

end SteinbergForms.Canonical.Langton
