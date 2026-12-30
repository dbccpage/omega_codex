import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs02
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.GeneratorsLengths
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling SteinbergForms.Pure
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply apply_diag)

section

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {X Y M N T : K.Mod ι} {s t : ℝ}

theorem gens_act_eq (f : K.Map ι κ) (M : K.Mod ι) (Z) : gens (f.act M) Z = gens M (f.submodulePreimage Z) := gens_eq_of_len fun t _ => by
  rw [SteinbergRankThree.len_act_eq .., ← act_twist]
  congr 1; ext x
  simp only [mem_preact, Lin.Sub.mem_sup, mem_act]
  exact ⟨fun ⟨z, m, _, ⟨y, k, rfl⟩, e⟩ => ⟨x - y, by simpa [← e], y, k, by simp⟩, fun ⟨z, m, y, k, e⟩ => ⟨_, m, _, ⟨y, k, rfl⟩, by simp [← e]⟩⟩

theorem gens_act_le (f : K.Map ι κ) (M : K.Mod ι) {Z} (l : f.act T ≤ Z) : gens (f.act M) Z ≤ gens M T :=
  (gens_act_eq ..).trans_le (gens_anti _ (act_le_iff.1 l))

theorem gens_split (X Y T : K.Mod ι) (w : X ⊔ Y ≲ ball 0 := by within) : gens X T ≤ gens X (Y ⊔ T) + gens Y T :=
  (gens_mono le_sup_left le_rfl (w.trans_le le_sup_right)).trans (gens_sup_le ..)

theorem gens_add_gens (x : X ≤ N) (y : Y ≤ N) (T) (w : N ≲ ball 0) : gens X (Y ⊔ T) + gens Y (X ⊔ T) ≤ gens N T := by
  refine le_trans (le_of_tendsto_of_tendsto ((tendsto_gens ..).add (tendsto_gens ..)) (tendsto_gens ..) <|
    eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_) (gens_mono (sup_le x y) (le_refl T))
  have := twist_le X p.le
  have := twist_le Y p.le
  dsimp only
  rw [← add_div, len_sup_eq X Y _, Hom.map_sup]
  exact div_le_div_of_nonneg_right (add_le_add (len_mono_right _ (by order)) (len_mono_right _ (by order))) p.le

def gap (T : K.Mod ι) (s : ℝ) (X Y : K.Mod ι) : ℝ := gens (twist s X) (Y ⊔ T)

theorem gap_act (f : K.Map ι κ) {Z} (l : f.act T ≤ Z) : gap Z s (f.act X) (f.act Y) ≤ gap T s X Y := by
  rw [gap, ← act_twist]; exact gens_act_le _ _ (by grw [act_sup, l])

theorem gap_le_len (y : Y ≤ X) (x : X ≤ N) (p : 0 ≤ s) (w : N ≲ ball 0) (T t) :
    s * gap T s X Y + len Y (twist t N ⊔ T) ≤ len X (twist t N ⊔ T) + s * gap T t N Y := by
  rw [len_eq_of_le_left y _, sup_left_comm, add_right_comm]
  grw [gap, gens_split _ (twist t N), mul_add, mul_gens_le_len _ _ p, gap]

theorem act_diag {ι : Type} [Finite ι] (f : K.Map Unit Unit) (M : K.Mod Unit) : (diag ι f).act (M.pow ι) = (f.act M).pow ι := by
  ext x
  simp only [mem_act, Lin.Sub.mem_pow, Reduction.ValuationRanks.Valuations.onMap_diag]
  refine ⟨fun ⟨z, m, e⟩ i => ⟨_, m i, by subst e; rw [diag_apply]⟩, fun h => ?_⟩
  choose z m e using h
  exact ⟨(z · ()), m, funext fun i => by rw [diag_apply]; exact congrFun (e i) ()⟩

theorem diag_eq_smul {c : Bop K} {U : Set Site} (o : c.On U) (m : Lies Uᶜ M) (w : M ≲ ball 0) : (diag ι (Bop.val c)).act M = c.lattice • M := by
  obtain ⟨U, le, u, o⟩ := o.exists_countable
  obtain ⟨W, l, k, m⟩ := Lies.exists_countable m
  obtain ⟨f, e⟩ := FilledFibreForms.exists_act_ball w
  obtain ⟨g, V, fix, -, -, d, on⟩ := exists_perm_fresh k u f.graph
  replace on : On Uᶜ ((perm g).onMap f).graph := by rw [← Hom.map_graph]; sites
  have h : (diag _ (Bop.val c)).comp ((perm g).onMap f) = ((perm g).onMap f).comp (diag _ (Bop.val c)) :=
    Lin.Map.ext fun x => (apply_diag (On.indep on o disjoint_compl_left) x).symm
  rw [← Lies.fixed m fix, ← e, move_act, move_ball, ← act_comp, h, act_comp, ← SteinbergRankThree.act_pow o.lattice on, ← ball_pow, Bop.lattice, act_diag]

end

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {a b : Y.Pt → Bop K} {s t u w x C S : ℝ}
  {U : Set Site}

abbrev Λ (t : ℝ) := lat (Y.frame (wt n t))

abbrev op (s t : ℝ) := Y.act (wt n s) (wt n t)

def im (s t : ℝ) (a : Y.Pt → Bop K) := (op Y s t a).act (Λ Y s)

structure Fits (w : ℝ) (a : Y.Pt → Bop K) : Prop where
  nonneg : 0 ≤ w
  integral : Y.gauss.Integral (wt n w) a
  off : Off Y.sites a

@[simp] theorem deg_wt (t k) : Divisor.deg (wt n t) k = t := by simp [wt]

theorem wt_mono (l : s ≤ t) : wt n s ≤ wt n t := smul_le_smul_of_nonneg_right l (Divisor.std_nonneg zero_le_one)

theorem ample_wt (l : 0 < t) : (wt n t).Ample := by simpa [Divisor.Ample]

@[simp] theorem height_wt (t) : Y.gauss.height (wt n t) = 0 := by simp [wt, Divisor.std_apply, Y.gauss_height, -smul_add]

variable {Y}

theorem integral_mono (h : Y.gauss.Integral (wt n s) a) (l : s ≤ t) : Y.gauss.Integral (wt n t) a :=
  (h.vanishes.change (Y.forms_mono (wt_mono l) h.mem) (by simp)).integral

theorem lies_Λ (le : Y.sites ⊆ U) (t) : Lies U (Λ Y t) := lies_lat.2 (On.mono (Y.on_frame _) le)

namespace Fits

theorem one : Fits Y 0 1 := ⟨le_rfl, by simpa using .one, .one⟩

theorem mul (h : Fits Y w a) (k : Fits Y x b) : Fits Y (w + x) (a * b) :=
  ⟨add_nonneg h.1 k.1, h.integral.mul k.integral (map_add ..).symm, h.off.mul k.off⟩

variable (h : Fits Y w a)
include h

theorem acts (s t) (l : w ≤ t - s := by linarith) : Y.Acts (wt n s) (wt n t) a := .of_mem (integral_mono h.integral l).mem h.off (map_sub ..)

theorem im_le (s t) (l : w ≤ t - s := by linarith) : im Y s t a ≤ Λ Y t := by
  simpa only [Y.gauss_lattice] using! Y.gauss.act_le_lattice (map_sub (wt n) t s ▸ integral_mono h.integral l) h.off

theorem bounded (s t) (l : w ≤ t - s := by linarith) : im Y s t a ≲ ball 0 := (h.im_le s t).trans_within (lat_within_ball ..)

theorem act_im (k : Fits Y x b) (s t u) (l : w ≤ u - t := by linarith) (l' : x ≤ t - s := by linarith) :
    (op Y t u a).act (im Y s t b) = im Y s u (a * b) := by rw [im, im, op, op, op, (h.acts t u).act_mul (k.acts s t), act_comp]

theorem mul_le (k : Fits Y x b) (s t u) (l : w ≤ u - t := by linarith) (l' : x ≤ t - s := by linarith) : im Y s u (a * b) ≤ im Y t u a :=
  (h.act_im k s t u).ge.trans (act_mono _ (k.im_le s t))

theorem im_mono (le : s ≤ t) (l : w ≤ u - t := by linarith) : im Y s u a ≤ im Y t u a := by simpa using h.mul_le .one s t u

theorem on (o : ∀ y, (a y).On U) (le : Y.sites ⊆ U) (s t) (l : w ≤ t - s := by linarith) : On U (op Y s t a).graph :=
  On.mono ((h.acts s t).on o) (Set.union_subset le le_rfl)

theorem lies (o : ∀ y, (a y).On U) (le : Y.sites ⊆ U) (s t) (l : w ≤ t - s := by linarith) : Lies U (im Y s t a) :=
  Lies.act (lies_Λ le s) (h.on o le s t)

end Fits

namespace Kernels

variable (𝒦 : Kernels Y) (ψ : 𝒦.Cell) (y : Y.Pt)

def deep (t S : ℝ) := twist S (Λ Y t) ⊔ sub (𝒦.Z y ψ t)

def ρ (s t S : ℝ) (a : Y.Pt → Bop K) : ℝ := gens (im Y s t a) (𝒦.deep ψ y t S)

def rank (s t : ℝ) (a : Y.Pt → Bop K) : ℝ := exc (op Y s t a).range (𝒦.Z y ψ t)

variable {𝒦 ψ y}

@[simp] theorem twist_deep : twist C (𝒦.deep ψ y t S) = 𝒦.deep ψ y t (C + S) := by simp [deep]

theorem lies_deep (le : Y.sites ⊆ U) : Lies U (𝒦.deep ψ y t S) := by unfold deep Λ; sites [𝒦.on y ψ t, Y.on_frame (wt n t)]

theorem deep_mono (l : C ≤ S) : 𝒦.deep ψ y t S ≤ 𝒦.deep ψ y t C := sup_le_sup_right (twist_le_twist l le_rfl) _

theorem twist_le_deep {M} (l : M ≤ Λ Y t) (h : C ≤ S) : twist S M ≤ 𝒦.deep ψ y t C := le_sup_of_le_left (twist_le_twist h l)

theorem act_deep (h : Fits Y w a) (s t) (p : 0 < s := by linarith) (l : w ≤ t - s := by linarith) :
    (op Y s t a).act (𝒦.deep ψ y s S) ≤ 𝒦.deep ψ y t S := by
  rw [deep, act_sup, act_twist, act_sub]
  exact sup_le_sup (twist_le_twist le_rfl (h.im_le s t)) (sub.mono (𝒦.stable y ψ p (by linarith [h.1]) (h.acts s t)))

end Kernels

end SteinbergForms.Tame
