import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.IntegralSolutions
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.Defs

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Generators
open Cover.Lengths (Reads value)
open SteinbergRankThree (Bop)
open Filling.Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {u v w : Fin 2 → ℝ} {ρ e : ℝ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {f : Y.Pt → K.Map ι κ} {φ φ' : K.Map ι κ} {Z : Y.Pt → K.Sub κ} {X : K.Sub κ}

theorem Valued.reads_graph (h : Valued Y f φ) : Reads Y (fun y => (f y).graph) φ.graph := by
  obtain ⟨-, g, a, b⟩ := (Valued.ofMat (1 : Mat ι ι)).pair h
  have e (f : K.Map ι κ) : f.graph = ((Lin.Map.ofMat (1 : Mat ι ι)).pair f).range := by
    ext x; rw [Lin.Map.mem_graph, Lin.Map.mem_image]
    exact ⟨fun e => ⟨fun i => x (.inl i), mem_top, by ext (i | i) <;> simp [e]⟩, by rintro ⟨_, -, rfl⟩; simp⟩
  simp only [e, ← a, ← b]; exact Cover.Lengths.reads_range g

theorem Valued.reads (h : Valued Y f φ) (r : Reads Y Z X) : Reads Y (fun y => (f y).preimage (Z y)) (φ.preimage X) := ((r.comap _).inf h.reads_graph).map _

theorem Valued.diagonal {c} (h : Y.Integral (std n v) c ∧ Off Y.sites c) : Valued Y (fun y => diag ι (Bop.val (c y))) (diag ι (Bop.val (Y.gauss.value c))) := by
  classical
  have e (c : Bop K) : Bop.toMap (.diagonal fun _ : ι => c) = diag ι (Bop.val c) := by
    ext x j; rw [Bop.toMap_apply, Fintype.sum_eq_single j fun i h => by simp [h.symm]]; simp [diag_apply]
  have k := (isMat_diagonal fun _ : ι => h).valued
  unfold valueAt at k; simpa [valueOf, ← e] using k

namespace Generators

variable (Y) in
def Lowers (X : K.Sub κ) (φ : K.Map ι κ) (u v : Fin 2 → ℝ) : Prop := ∃ ψ : K.Map _ _, ψ.act (ball 0) ≤ (lat (Y.frame (std n v))).right κ ∧
  ∀ E x, φ.left _ ((Y.gauss.jet (std n u) E).right ι x) - (Y.gauss.jet _ E).right κ (ψ x) ∈ X.left _

theorem _root_.SteinbergForms.Canonical.IsMat.lowers {a : Matrix κ ι _} (h : IsMat Y v a) (u) : Lowers Y ⊥ (valueOf Y a) u (u + v) :=
  ⟨_, h.act_le u, fun E x => by rw [← Lin.Map.comp_apply, ← h.jet, Lin.Map.comp_apply, sub_self]; exact zero_mem _⟩

theorem _root_.SteinbergForms.Canonical.Folding.Base.lowers {B c} (h : Folding.Base Y B v w c) (o : Off Y.sites c) (l : v ≤ u) :
    Lowers Y ((value Y B).pow ι) (diag ι (Bop.val (Y.gauss.value c))) (u + w) u := by
  obtain ⟨r, int, h⟩ := h
  obtain ⟨t, h, l₁, l₂⟩ := ((h u l).and ((eventually_ge_atTop u).and (eventually_ge_atTop (r + (u + w))))).exists
  obtain ⟨ψ, i, k⟩ := exists_solve (Y.act (std n (u + w)) (std n t) c) (Y.act (std n u) _ 1) (Cover.Lengths.sections Y _ B)
  rw [gens_of_le h] at k
  refine ⟨((Y.act (std n u) _ 1).comp ψ).right ι, by grw [← ball_right, act_right, act_comp, i, act_one_ball], fun E x => mem_left.2 fun j => mem_pow.2 fun i => ?_⟩
  have m := Lin.Map.mem_preimage.1 (((excess_eq_zero₂.1 (k.antisymm (exc_nonneg ..))).trans (inf_le_of_right_le (iInf_le _ E))) (Lin.Map.mem_image.2 ⟨fun j => x (i, j), mem_top, rfl⟩))
  have a := Y.gauss.jet_act (D := std n (u + w)) (E := std n t) E (Y.forms_mono (by simpa [le_sub_iff_add_le] using std_mono (n := n) l₂) int.1) o
  have b := Y.gauss.jet_one (std_mono (n := n) l₁) E
  have c := Y.gauss.jet_one (le_refl (std n u)) E
  simp only [Lin.Map.ext_iff, Lin.Map.comp_apply] at a b c
  rw [Lin.Map.sub_apply, _root_.map_sub, Lin.Map.comp_apply, a, b] at m
  simpa [c, diag_apply] using mem_pow.1 m j

namespace Lowers

theorem const (i : φ.act (ball 0) ≤ ball 0) (o : On Y.sitesᶜ φ.graph) : Lowers Y X φ u u :=
  ⟨((Y.act (std n u) _ 1).right κ).comp (φ.left _), by grw [act_comp, ← ball_left, act_left, i, ball_left, ← ball_right, act_right, act_one_ball], fun E x => by
    have c := Y.gauss.jet_one (le_refl (std n u)) E
    simp only [Lin.Map.ext_iff, Lin.Map.comp_apply] at c
    rw [← left_right φ _ (Y.gauss.on_jet ..) o]; simp [c, -mem_left]⟩

theorem ofMat (f : Mat ι κ) : Lowers Y ⊥ (.ofMat f) u u := const (by simpa using map_le_iff.2 (ball_le_comap ..)) (Class.HasMap.ofMat _)

theorem comp {X' : K.Sub μ} {χ} : Lowers Y X' χ v w → Lowers Y X φ u v → X ≤ χ.preimage X' → Lowers Y X' (χ.comp φ) u w := fun ⟨a, i, h⟩ ⟨b, j, k⟩ l =>
  ⟨a.comp b, by grw [act_comp, j, lat_le_ball (Y.frame (std n v)), ball_right, i], fun E x => by
    have m {z} (h : z ∈ X.left (Fin (Y.dim E))) : χ.left _ z ∈ X'.left _ := mem_left.2 fun j => by simpa using l (mem_left.1 h j)
    convert add_mem (m (k E x)) (h E (b x)) using 1
    rw [_root_.map_sub, sub_add_sub_cancel, Cover.Lengths.left_comp]; rfl⟩

theorem add : Lowers Y X φ u v → Lowers Y X φ' u v → Lowers Y X (φ + φ') u v := fun ⟨a, i, h⟩ ⟨b, j, k⟩ =>
  ⟨a + b, (act_add_le ..).trans (sup_le i j), fun E x => by
    convert add_mem (h E x) (k E x) using 1
    rw [Lin.Map.add_apply, _root_.map_add, ← add_sub_add_comm]; congr 1; ext; simp⟩

theorem hasFewSections_preimage (h : Lowers Y X φ u v) (vf : Valued Y f φ) (r : Reads Y Z X) (few : HasFewSections₂ Y ⊤ Z (std n v) ρ e) : HasFewSections₂ Y ⊤ (fun y => (f y).preimage (Z y)) (std n u) ρ e := by
  obtain ⟨ψ, i, h⟩ := h
  obtain ⟨B, X', Γ, b, out, rank, jets⟩ := few
  refine ⟨_, _, ψ.preimage Γ, vf.reads (b.sup r), (Y.gauss.mean.mono fun y => ((f y).excess_preimage_le₄ ..).trans PairedFactors.excess_sup_self₆.le).trans out, ?_,
    fun E => Lin.Map.image_le_iff.2 fun x m => ?_⟩
  · grw [le_top (a := tens _ _), ← excess_range₂, ← rank]; exact excess_mono₃ (by simpa [tens] using span.mono i) le_rfl
  have := add_mem (left_mono (le_sup_left (b := X)) (jets E (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 m, rfl⟩))) (left_mono le_sup_right (h E x))
  rw [add_sub_cancel] at this; generalize X' ⊔ X = A at this; simpa using this

end SteinbergForms.Canonical.Generators.Lowers
