import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SmithNormalForm

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology Maass.Reduction.ValuationRanks.Valuations
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap ker map_mono comap_mono
open Maass.Adic (Scalars)

variable {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t : ℝ}

def coord (i : ι) : L.Map ι Unit := .ofMat (.pull fun _ => i)
def axis (i : ι) : L.Map Unit ι := .ofMat (.extend fun _ => i)

theorem sum_axis [Fintype ι] (a : L.Map ι κ) : ∑ i, (a.comp (axis i)).comp (coord i) = a := by
  ext1 u
  simp only [Lin.Map.sum_apply, Lin.Map.comp_apply, ← map_sum]; congr 1
  classical
  ext; simp [axis, coord, Function.extend_def]

theorem ext_axis {a b : L.Map ι κ} (h : ∀ i, a.comp (axis i) = b.comp (axis i)) : a = b := by
  have := Fintype.ofFinite ι
  rw [← sum_axis a]; simp only [h, sum_axis]

theorem exists_columns (c : ι → L.Map Unit κ) : ∃ a : L.Map ι κ, (fun i => a.comp (axis i)) = c := by
  have := Fintype.ofFinite ι
  refine ⟨∑ i, (c i).comp (coord i), funext fun i => Lin.Map.ext fun u => ?_⟩
  classical
  rw [Lin.Map.comp_apply, Lin.Map.sum_apply, Finset.sum_eq_single i (fun j _ n => by simp [axis, coord, n.symm]) (by simp)]
  simp [axis, coord, Function.extend_def]

variable [Tensor L] (ϖ : Prevaluation L)

def Integral (a : L.Map ι κ) : Prop := pol ϖ.val a ≤ 0

namespace Integral
variable {ϖ} {a a' : L.Map ι κ} {b : L.Map κ μ}

theorem of_value {g} (h : HasValue ϖ.val a g) : ϖ.Integral a := h.pol_eq.le
@[simp] theorem ofMat (f : Mat ι κ) : ϖ.Integral (.ofMat f) := of_value (.ofMat f)
@[simp] theorem one : ϖ.Integral (1 : L.Map ι ι) := of_value .one
@[simp] theorem zero : ϖ.Integral (0 : L.Map ι κ) := of_value .zero
theorem comp (h : ϖ.Integral b) (h' : ϖ.Integral a) : ϖ.Integral (b.comp a) := (pol_comp ..).trans (add_nonpos h h')
theorem add (h : ϖ.Integral a) (h' : ϖ.Integral a') : ϖ.Integral (a + a') := (pol_add ..).trans (add_nonpos h h')
theorem pair {b : L.Map ι μ} (h : ϖ.Integral a) (h' : ϖ.Integral b) : ϖ.Integral (a.pair b) := (pol_pair ..).trans (add_nonpos h h')
theorem sub (h : ϖ.Integral a) (h' : ϖ.Integral a') : ϖ.Integral (a - a') := of_value ((exists_value h).choose_spec.sub (exists_value h').choose_spec)
theorem neg (h : ϖ.Integral a) : ϖ.Integral (-a) := zero_sub a ▸ zero.sub h

theorem of_const (h : ϖ.const.HasMap a) : ϖ.Integral a := by
  have : ϖ.val (a.graph.comap .inr) = poles ϖ.val a.graph := ϖ.constants.emb.map_comap .inr h
  simp [Integral, pol, ← this]

theorem of_rows (h : ∀ k, ϖ.Integral ((coord k).comp a)) : ϖ.Integral a := by
  have := Fintype.ofFinite κ
  rw [show a = ∑ k, (axis k).comp ((coord k).comp a) from Lin.Map.ext fun u => by simpa using congr($(sum_axis (1 : L.Map κ κ)) (a u)).symm]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero fun k _ => (ofMat _).comp (h k)

end Integral

@[simp] theorem integral_perm (g) {a : L.Map ι κ} : ϖ.Integral ((perm g).onMap a) ↔ ϖ.Integral a := by simp [Integral]

variable [Complete L]

include ϖ in
theorem exists_section (R : L.Sub (ι ⊕ κ)) : ∃ b : L.Map ι κ, ∀ u w, R.Rel u w → R.Rel u (b u) := by
  have p := ϖ.isProj (R.map .fst); have q := ϖ.isProj (R.comap .inr)
  generalize ϖ.proj (R.map .fst) = e at p; generalize ϖ.proj (R.comap .inr) = d at q
  obtain ⟨b, h⟩ : ∃ b : L.Map ι κ, b.graph = R.relComp e.graph ⊓ d.ker.comap .snd := by
    refine ⟨.ofGraph _ (top_unique fun u _ => ?_) (le_bot_iff.1 fun w m => ?_), Lin.Map.graph_ofGraph ..⟩
    · obtain ⟨w, m⟩ := mem_map_fst.1 (p.mem u)
      exact mem_map_fst.2 ⟨w - d w, by simpa [q.fix (q.mem _)] using m.sub (mem_comap_inr.1 (q.mem w))⟩
    · obtain ⟨m, z⟩ : R.Rel 0 w ∧ d w = 0 := by simpa using mem_comap_inr.1 m
      rwa [q.fix (mem_comap_inr.2 m)] at z
  exact ⟨b, fun u w m => by simpa [p.fix (mem_map_fst.2 ⟨w, m⟩)] using rel_le_iff.1 (h.trans_le inf_le_left) u (b u) (by simp)⟩

include ϖ in
theorem exists_lift {f : Mat ι κ} {X : L.Sub ι} {a : L.Map μ κ} (h : ∀ w, a w ∈ X.map f) : ∃ b : L.Map μ ι, (∀ w, b w ∈ X) ∧ (Lin.Map.ofMat f).comp b = a := by
  obtain ⟨b, e⟩ := ϖ.exists_section (X.comap .fst ⊓ relOfMat f).relSymm
  simp only [rel_relSymm, rel_inf, rel_comap_fst, rel_relOfMat] at e
  have k (w) := (h w).elim (e (a w))
  exact ⟨b.comp a, fun w => (k w).1, Lin.Map.ext fun w => (k w).2⟩

variable {ϖ} in
theorem exists_left_inv {a : L.Map ι κ} {a'} {C} (h : HasValue ϖ.val a a') (d : Disjoint a'.ker (ϖ.val C)) :
    ∃ i : L.Map κ ι, ϖ.Integral i ∧ ∀ u ∈ C, i (a u) = u := by
  obtain ⟨b, e⟩ := ϖ.exists_section (C.comap .fst ⊓ a.graph).relSymm
  simp only [rel_relSymm, rel_inf, rel_comap_fst, Lin.Map.rel_graph] at e
  have p := ϖ.isProj (a.image C); generalize ϖ.proj (a.image C) = q at p
  have k (w) := (Lin.Map.mem_image.1 (p.mem w)).elim (e (q w))
  obtain ⟨q', hq⟩ := exists_value p.pol
  have z : a.ker ⊓ C = ⊥ := rk_eq_zero.1 (by
    rw [← ϖ.val.rk_eq, rk_eq_zero, ← le_bot_iff]; exact d ((ϖ.val.mono inf_le_left).trans (by simpa using ϖ.val.preimage_le h ⊥)) (ϖ.val.mono inf_le_right))
  refine ⟨b.comp q, (rk_eq_zero.2 (le_bot_iff.1 (d (fun u m => ?_) ?_))).le, fun u m => sub_eq_zero.1 (z.le (mem_inf.2 ⟨?_, sub_mem (k _).1 m⟩))⟩
  · simpa using (HasValue.one.rel.1 (hq.rel_map h (mem_poles.1 m) (1 : L.Map κ κ).graph (by simp [k]))).symm
  · exact (poles_le ..).trans (ϖ.val.mono (Lin.Map.image_le_iff.2 fun w _ => Lin.Map.mem_preimage.2 (k w).1))
  · exact Lin.Map.mem_preimage.2 (by rw [map_sub, Lin.Map.comp_apply, (k _).2, p.fix (Lin.Map.mem_image.2 ⟨u, m, rfl⟩)]; simp)

theorem exists_support (a : L.Map ι κ) : ∃ e : L.Map ι ι, ϖ.Integral e ∧ a.comp e = a ∧ rk e.range ≤ rk a.range := by
  have p := ϖ.isProj a.ker; generalize ϖ.proj a.ker = e at p
  refine ⟨1 - e, .sub .one p.pol, Lin.Map.ext fun u => by simpa using p.mem u, ?_⟩
  linarith [a.rk_ker_add_range, (1 - e).rk_ker_add_range, rk_mono (show a.ker ≤ (1 - e).ker from fun u m => by simp [p.fix m])]

theorem exists_square (a : L.Map κ ι) : ∃ (i : L.Map ι κ) (q : L.Map κ ι), ϖ.Integral i ∧ ϖ.Integral q ∧ ∀ u, a (i (q u)) = a u := by
  obtain ⟨e, he, ae, r⟩ := ϖ.exists_support a
  obtain ⟨q', ⟨G, -, (g : ϖ.val G = _)⟩, -, k⟩ := (ϖ.constants.rich.range ϖ.constants.emb).exists_general_map (F := (⊤ : ϖ.Ω.Sub ι))
    (fun _ : Unit => ϖ.constants.value_mem_overfield e.range) (Class.top _)
  have top : G.map .fst = ⊤ := eq_of_le_of_rk_le le_top (by simpa [g] using rk_mono (ϖ.val.map_le G .fst))
  have h : HasValue ϖ.val (.ofGraph G top (by simpa [top, ← ϖ.val.rk_eq G, g] using rk_map_fst_add G)) q' := by simpa [HasValue]
  replace k := k (); rw [min_eq_left (by simpa using r.trans (rk_le_card _))] at k
  obtain ⟨i, hi, l⟩ := exists_left_inv (C := e.range) h (disjoint_iff.2 (rk_eq_zero.1 (by linarith [q'.rk_exact (ϖ.val e.range)]))).symm
  exact ⟨i, _, hi, (Integral.of_value h).comp he, fun u => by rw [Lin.Map.comp_apply, l _ (by simp)]; exact congr($ae u)⟩

end RankTwoForms.Prevaluation
