import Gln.GaussianModel.Ramanujan.Lattice.Embedding
import Gln.GaussianModel.Ramanujan.Lattice.Covering
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section

namespace RamanujanBound

open Pair MvPolynomial Variety
open scoped MatrixGroups

variable {F : Local} {k ι : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b e j : ℕ} {Γ : Subgroup SL(n, F.K)}

namespace Pair.Coordinates

theorem weight_int (d : ι →₀ ℕ) : d.weight (fun _ => (1 : ℤ)) = (d.weight 1 : ℕ) := by simp [Finsupp.weight_apply]

variable [Finite ι] {c : ι → Marked F k n → k} (h : Coordinates Γ a b e c) {G : MvPolynomial ι k}

theorem mem_deg : G ∈ (Variety.space k ι).deg (j • (1 : ℤ)) ↔ G.IsHomogeneous j :=
  forall₂_congr fun d _ => by change _ = j • (1 : ℤ) ↔ _; rw [weight_int]; simp

theorem aeval_apply (G : MvPolynomial ι k) (m) : aeval c G m = G.eval (c · m) := comp_aeval_apply c (Pi.evalAlgHom k _ m) G

include h in
theorem weight_pos : 0 < F.p ^ e * b := mul_pos (pow_pos F.p_pos e) h.pos

def ideal (_ : Coordinates Γ a b e c) : Ideal (Variety.space k ι).A := RingHom.ker (aeval (R := k) c)

instance : (Variety.space k ι).Homog h.ideal := .of_mod <| Mod.homog_of_le _ fun _ t G z => G.sum_homogeneousComponent ▸ sum_mem fun j _ =>
  t _ _ (mem_deg.2 (homogeneousComponent_isHomogeneous j G)) <| funext fun m => (aeval_apply ..).trans <|
    (eval_component (d := 0) (h.modular · |>.1) h.weight_pos .zero (fun m _ => aeval_apply G m ▸ congrFun z m) trivial j).trans (ite_self _)

abbrev variety : Variety k := (Variety.space k ι).cut h.ideal

def val : h.variety.A →ₐ[k] Marked F k n → k := Ideal.kerLiftAlg (aeval (R := k) c)

def x (i : ι) : h.variety.A := Ideal.Quotient.mkₐ k h.ideal (.X i)

theorem val_injective : Function.Injective h.val := Ideal.kerLiftAlg_injective _

theorem val_mk (G : MvPolynomial ι k) (m) : h.val (Ideal.Quotient.mkₐ k h.ideal G) m = G.eval (c · m) := by rw [← aeval_apply]; rfl

theorem val_x (i) : h.val (h.x i) = c i := aeval_X ..

theorem x_mem (i) : h.x i ∈ h.variety.deg (1 : ℤ) := ⟨_, (ordinary_space k ι).mem i, rfl⟩

theorem adjoin_x : Algebra.adjoin k (.range h.x) = ⊤ := by
  rw [show h.x = Ideal.Quotient.mkₐ k h.ideal ∘ .X from rfl, Set.range_comp, Algebra.adjoin_image, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

theorem polarises : h.variety.Polarises (1 : ℤ) := (ordinary_space k ι).polarises.cut h.ideal

theorem generated : h.variety.Generated (1 : ℤ) := (ordinary_space k ι).generated.comap (cutMap _ h.ideal)

def coords (m : Marked F k n) : h.variety.Coords k where
  eval := (Pi.evalAlgHom k _ m).comp h.val
  relevant l := let ⟨i, z, _⟩ := h.peak m
    z ((congrFun (h.val_x i) m).symm.trans ((RingHom.ker_isPrime _).radical_le_iff.2 l (h.polarises.mem_radical (h.x_mem i))))

theorem eval_coords (m f) : (h.coords m).eval f = h.val f m := rfl

theorem exists_deg (f : h.variety.Form) (z : f.val ≠ 0) : ∃ j : ℕ, f.deg = j • (1 : ℤ) := by
  obtain ⟨G, g, e⟩ := f.mem
  obtain ⟨d, z⟩ := exists_coeff_ne_zero (p := G) (by rintro rfl; exact z (e ▸ map_zero _))
  exact ⟨d.weight 1, (g z).symm.trans ((weight_int d).trans (by simp))⟩

theorem isForm {f} (m : f ∈ h.variety.deg (j • (1 : ℤ))) : IsForm .univ (j * F.p ^ e * a) (j * F.p ^ e * b) (h.val f) := by
  obtain ⟨G, g, rfl⟩ := m
  exact ((isForm_eval (h.modular · |>.1) (mem_deg.1 g)).congr fun m _ => (aeval_apply G m).symm).of_eq

theorem coords_smul {γ} (g : γ ∈ Γ) (m) : h.coords (γ • m) = h.coords m :=
  Coords.ext <| AlgHom.ext_of_adjoin_eq_top h.adjoin_x <| Set.forall_mem_range.2 fun i => by rw [eval_coords, eval_coords, val_x, (h.modular i).2 γ g]

theorem pt_mark (m : Marked F k n) : (h.coords m.pair.mark).pt = (h.coords m).pt := Point.ext_forms fun s => by
  rw [Coords.mem_pt _ s.mem, Coords.mem_pt _ s.mem]
  by_cases z : s.val = 0
  · rw [z, map_zero, map_zero]
  obtain ⟨j, e⟩ := h.exists_deg s z
  exact (h.isForm (e ▸ s.mem)).1.eq_zero trivial rfl

theorem exists_coords (φ : h.variety.A →ₐ[k] k) (z : ∃ f ∈ h.variety.deg (1 : ℤ), φ f ≠ 0) : ∃ m, (h.coords m).eval = φ := by
  have e (G) : φ (Ideal.Quotient.mkₐ k h.ideal G) = G.eval (φ ∘ h.x) := congr($(aeval_unique (φ.comp (Ideal.Quotient.mkₐ k h.ideal))) G)
  obtain ⟨_, ⟨G, g, rfl⟩, z⟩ := z
  refine (h.exists_marked (x := φ ∘ h.x) (fun o => z ((e G).trans ?_)) fun G o => ?_).imp fun m e =>
    AlgHom.ext_of_adjoin_eq_top h.adjoin_x (Set.forall_mem_range.2 fun i => by rw [eval_coords, val_x]; exact congrFun e i)
  · simpa [o, constantCoeff_eq] using ((mem_deg (j := 1)).1 g).coeff_eq_zero (d := 0) (by simp)
  · have : Ideal.Quotient.mkₐ k h.ideal G = 0 := h.val_injective (by ext m; rw [h.val_mk, o m, map_zero, Pi.zero_apply])
    rw [← e, this, map_zero]

def unif : Uniformisation Γ h.variety ⊥ where
  pt z := (h.coords z.mark).pt
  pt_eq {z w} := by
    refine ⟨fun e => ?_, fun ⟨γ, g, e⟩ => by
      rw [← e, ← h.coords_smul g z.mark, ← h.pt_mark (γ • z.mark), Marked.pair_smul, mark_pair]⟩
    obtain ⟨χ, p⟩ := Coords.pt_eq_iff.1 e.symm
    obtain ⟨m, u, s, q⟩ := z.mark.exists_rescale (χ.val_isUnit (1 : ℤ)).ne_zero h.weight_pos
    simpa only [s.pair, mark_pair] using h.inj (m := m) (m' := w.mark) fun i => by
      rw [s.eq (h.modular i).weight trivial, q, one_pow, div_one, ← h.val_x]; exact (p _ _ (h.x_mem i)).symm
  range := ⟨fun ⟨z, e⟩ => ⟨by simp, e ▸ Coords.isMax_pt _⟩, fun ⟨_, m⟩ => by
    obtain ⟨w, rfl⟩ := Point.exists_coords m
    obtain ⟨m, e⟩ := h.exists_coords w.eval ((h.generated w.pt).imp fun _ z => ⟨z.1, mt (w.mem_pt z.1).2 z.2⟩)
    exact ⟨m.pair, (h.pt_mark m).trans (congrArg _ (Coords.ext e))⟩⟩
  closed {A B} _ := by
    refine ⟨h.variety.zeros (.span (h.x '' {i | ∀ m, m.pair.Between A B → c i m = 0})), isClosed_zeros _, fun z => ?_⟩
    have e (i) : h.x i ∈ (h.coords z.mark).pt.ideal ↔ c i z.mark = 0 := by rw [Coords.mem_pt _ (h.x_mem i), eval_coords, val_x]
    rw [mem_zeros, Ideal.span_le, Set.image_subset_iff]
    exact ⟨fun o => h.exists_between (m := z.mark) fun i n => by simpa using mt (fun p => (e i).1 (o p)) n,
      fun ⟨γ, g, o⟩ i p => (e i).2 ((h.modular i).2 γ g _ ▸ p _ o)⟩

def locus (l : a < b ∧ b < F.q * a) : Locus k Γ a b where
  ample := l
  X := h.variety
  H := (1 : ℤ)
  polarises := h.polarises
  generated := h.generated
  exists_deg := h.exists_deg
  adjoin_eq := top_unique (h.adjoin_x.ge.trans (Algebra.adjoin_mono (Set.range_subset_iff.2 h.x_mem)))
  d := F.p ^ e
  pos := pow_pos F.p_pos e
  val := h.val
  injective := h.val_injective
  val_smul f _ g m := by rw [← eval_coords, h.coords_smul g, eval_coords]
  isForm := h.isForm
  exists_val {j s} l w i := by
    obtain ⟨r, _, g⟩ := h.exists_eval (mul_pos l (pow_pos F.p_pos e)) ⟨w, i⟩
    obtain ⟨G, d, g⟩ := exists_homogeneous (d := j * F.p ^ r) (h.modular · |>.1) h.weight_pos (w.pow (F.p ^ r)).of_eq fun m _ => g m
    exact ⟨r, Ideal.Quotient.mkₐ k h.ideal G, ⟨G, mem_deg.2 d, rfl⟩, by ext m; rw [h.val_mk, g m trivial]⟩
  exists_marked φ z := (h.exists_coords φ z).imp fun _ => AlgHom.congr_fun
  unif := h.unif
  mem_pt m d := by rw [← eval_coords, ← Coords.mem_pt _ d, ← pt_mark]; rfl
  parameters := let ⟨J, p⟩ := h.parameters
    ⟨1, one_pos, fun l => ∑ i ∈ J l, h.x i, fun _ => sum_mem fun i _ => h.x_mem i, by simpa only [map_sum, val_x, Finset.sum_apply] using p⟩

end Pair.Coordinates

variable (k Γ) in
theorem Locus.nonempty [IsSmallLattice Γ] (l : a < b) (l' : b < F.q * a) : Nonempty (Locus k Γ a b) :=
  let ⟨_, _, _, _, h⟩ := exists_coordinates k Γ l l'; ⟨h.locus ⟨l, l'⟩⟩

end RamanujanBound
