import Gln.GaussianModel.RankTwo.Planes.Codes.ReducedPolynomials
import Gln.GaussianModel.RankTwo.Planes.Codes.SmallVariation

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Pascal Shadow Filter Matrix Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {T μ μ' : Type} [Finite μ] [Finite μ'] (α : Qbar) (s w : ℝ) {L K : Lin} [World L] {W : AllFields τ L} (F : Frame W (area τ)) {V : L.Div}

def coloured (c : μ → T) (X : T → K.Sub Unit) : K.Sub μ := .inter fun m => (X (c m)).comap (.pull fun _ => m)

@[simp] theorem mem_coloured {c : μ → T} {X : T → K.Sub Unit} {x} : x ∈ coloured c X ↔ ∀ m, (fun _ => x m) ∈ X (c m) := by simp [coloured]

theorem coloured_mono (c : μ → T) {J} : Monotone fun X : Marks T J V => coloured c X.1 :=
  fun _ _ l _ h => mem_coloured.2 fun m => l _ (mem_coloured.1 h m)

theorem vary_retract [Ranked K] {β : Type*} [Preorder β] {E : β → K.Sub μ} {E' : β → K.Sub μ'} {g : K.Map μ μ'} {g' : K.Map μ' μ} {C Z : K.Sub μ} {Z' : K.Sub μ'}
    (m : Monotone E) (m' : Monotone E') (a : ∀ X, ∀ x ∈ E X, g x ∈ E' X) (b : ∀ X, ∀ x ∈ E' X, g' x ∈ E X) (inv : ∀ y ∈ Z', g (g' y) = y)
    (z : ∀ y, g' y ∈ Z) (c : C ≤ Z) : Vary (rk Z - rk Z') (fun X => exc C (E X)) fun X => exc (g.image C) (E' X) := by
  have e X : exc (g.image C) X = exc C (g.preimage X) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← g.image_inf_preimage, g.rk_image, g.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (g.preimage_mono bot_le)]; ring
  simp only [e]
  refine (Vary.of_inf (N := g'.image Z') m (fun _ _ l => g.preimage_mono (m' l)) (fun X => ?_) C).weaken ?_
  · ext x; simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, and_congr_left_iff, Lin.Map.mem_image]
    rintro ⟨y, h, rfl⟩
    exact ⟨a X _, fun k => b X _ (inv y h ▸ k)⟩
  have l : g'.image Z' ≤ Z := Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (z _)
  have : Z' ≤ g.image (g'.image Z') := fun y h => Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨y, h, rfl⟩, inv y h⟩
  grw [c, excess_of_ge₂ l, ← (rk_mono this).trans (g.rk_image_le _)]

namespace Rows
variable {Λ : Submodule FldInt Pt} (R : Rows τ T μ Λ) (R' : Rows τ T μ' Λ)

def label (i) (u : R.ι i) : Pt × T := (R.pt i u, R.col (R.space.emb i u).1)

variable (V) in
def test (X : Marks T F.sites V) : ℝ := exc (R.low α s w F V) (coloured R.col X.1)

abbrev Has (r : ℝ) : Prop := (area τ).Ratio (fun i => Fintype.card (R.ι i)) r

open Classical in
def link (i) : Matrix (R'.ι i) (R.ι i) Qbar := .of fun v u => if R'.label i v = R.label i u then 1 else 0

omit [Finite μ] [Finite μ'] in
theorem entries_link {P} [RingClosed P] : Entries P (R.link R') := .of_zero_one fun _ _ _ => by rw [link, of_apply]; split <;> simp

theorem link_mem (X : Marks T F.sites V) {x} (h : x ∈ coloured R.col X.1) : (F.mod V).op R.space R'.space (R.link R') x ∈ coloured R'.col X.1 := by
  have := Fintype.ofFinite μ
  have z {ι μ} (A : Space (area τ) ι μ) : Entries (W.Integral V) A.mat := .of_zero_one fun _ _ _ => by rw [Space.mat, of_apply]; split <;> simp
  have E := ((z R'.space).mul (R.entries_link R') R'.space.poly).mul (z R.space).transpose R.space.poly
  rw [mem_coloured] at *; intro k'
  simp only [Acts.op, Acts.blocks, Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, Lin.Map.matrix_apply]
  rw [← Finset.sum_fn]; refine sum_mem fun k _ => ?_
  have E := E.submatrix (fun _ => (k', ·)) fun _ => (k, ·)
  by_cases e : R'.col k' = R.col k
  · exact F.stable_mod (X.2 _) _ E _ (e ▸ h k)
  have o : (F.mod V).act (fun _ => 0) = 0 := by simpa using (F.mod V).act_add Entries.zero Entries.zero
  rw [(F.mod V).act_congr E (b := fun _ => 0) (.of_forall fun i => ?_), o]; · simp
  ext p q
  simp only [submatrix_apply, mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  simp only [Space.mat, link, transpose_apply, of_apply, label]; grind

omit [Finite μ] [Finite μ'] in
theorem sum_link {i v} (e : ∃ u, R.label i u = R'.label i v) (f : Pt × T → Qbar) : ∑ u, R.link R' i v u * f (R.label i u) = f (R'.label i v) := by
  classical
  obtain ⟨u, e⟩ := e
  have : Function.Injective (R.label i) := R.inj i
  simp [link, ← e, this.eq_iff]

theorem link_link (e : ∀ᶠ i in τ.𝒰, ∀ v, ∃ u, R.label i u = R'.label i v) (y) (h : y ∈ (F.mod V).sub R'.space) :
    (F.mod V).op R.space R'.space (R.link R') ((F.mod V).op R'.space R.space (R'.link R) y) = y := by
  classical
  have : ∀ᶠ i in τ.𝒰, 1 = R.link R' i * R'.link R i := e.mono fun i e => by
    have : Function.Injective (R'.label i) := R'.inj i
    ext v v'; refine Eq.trans ?_ (R.sum_link R' (e v) fun l => if l = R'.label i v' then 1 else 0).symm
    simp [one_apply, this.eq_iff]
  rwa [Acts.op_op _ _ _ _ (R.entries_link R') (R'.entries_link R), ← Acts.op_congr _ _ _ Entries.one this, ← Acts.mem_sub]

theorem vary_subset (m : Modulus W V) {r r'} (h : R.Has r) (h' : R'.Has r') (e : ∀ᶠ i in τ.𝒰, ∀ v, ∃ u, R.label i u = R'.label i v) :
    Vary (r - r') (R.test α s w F V) (R'.test α s w F V) := by
  have := vary_retract (coloured_mono R.col) (coloured_mono R'.col) (fun X _ => R.link_mem F R' X) (fun X _ => R'.link_mem F R X) (R.link_link F R' e)
    ((F.mod V).op_mem _ _ (R'.entries_link R)) (R.low_le_sub (α := α) (s := s) (w := w) F m)
  rwa [R.image_low F R' m (R.entries_link R') (e.mono fun _ e f v => R.sum_link R' (e v) (f ·.1)), Acts.rk_sub _ _ h, Acts.rk_sub _ _ h'] at this

theorem test_le (m : Modulus W V) {r} (h : R.Has r) (X) : R.test α s w F V X ∈ Set.Icc 0 r :=
  ⟨exc_nonneg .., by grw [test, excess_le_rk₂, R.low_le_sub F m, Acts.rk_sub _ _ h]⟩

theorem antitone_test : Antitone (R.test α s w F V) := fun _ _ l => excess_mono₃ le_rfl (coloured_mono _ l)

theorem vary_dist (α' s' w') : Vary (dist (R.low α s w F V) (R.low α' s' w' F V)) (R.test α s w F V) (R.test α' s' w' F V) :=
  .of_dist (coloured_mono _) _ _

end Rows
end RankTwoForms.Planes.Codes
