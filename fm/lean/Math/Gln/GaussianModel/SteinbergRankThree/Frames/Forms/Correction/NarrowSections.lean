import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Defs

noncomputable section

namespace SteinbergRankThree.Correction
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Including
open Surface.Var (steps)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y Z A A' E U N N' : Ω.Sub Unit} {S : Set Site} {W W' : ℕ → Ω.Sub Unit} {d i m : ℕ}
  {F : ℕ → Ω.Map Unit Unit}

theorem Chain.form_steps (c : Chain k) (S) (o : On c.Rᶜ U) : ∀ a, c.Form S a U U fun i => steps c.q i a
  | 0 => (c.form_const (f := 1) (S := ∅) Class.HasMap.one Class.HasMap.one (by simp) (image_one U).le).mono (by simp) le_rfl le_rfl
  | a + 1 => (c.form_steps S o a).comp (c.form_scalar c.scalar_q o)

theorem Chain.Form.image_sup_le {c : Chain k} (h : c.Form S d ⊤ N F) (l : i + d ≤ c.n) (a : On (c.R ∪ S)ᶜ A) (x : X ≤ c.K i ⊔ A) :
    (F i).image X ≤ c.K (i + d) ⊔ A := by simpa using h.image_K l (by sites) a x

variable [Complete Ω]

theorem into_of_lift {f g : Ω.Map Unit Unit} {ε : ℝ} (r : k.Rich) (cf : k f.graph) (cg : k g.graph) (cy : k Y) (n : k N') (p : 0 < exc N' A')
    (e : exc N A = exc N' A') (l : f.image N ≤ g.image N' ⊔ Y) (y : Y ≤ Z) (a : f.image (N ⊓ A) ≤ Z) (a' : g.image (N' ⊓ A') ≤ Z)
    (big : (1 - ε) * exc N A ≤ exc (f.image N) Z) : Into k (2 * ε) (sys N A) (sys N' A') := by
  have rel x y : ((f.copair (-g)).preimage Y).Rel x y ↔ f x - g y ∈ Y := by simp [Lin.Sub.Rel, sub_eq_add_neg]
  refine (into_of_rel (η := 0) (ε := ε) (δ := 0) (Δ := (f.copair (-g)).preimage Y) r n p
    ((Class.HasMap.copair cf (Class.HasMap.neg cg)).preimage cy) ?_ ?_ (by simp [e]) le_rfl).mono (by simp)
  · refine (excess_eq_zero₂.2 fun x m => ?_).trans_le (by simp)
    obtain ⟨_, u, z, m, e⟩ := Lin.Sub.mem_sup.1 (l (mem_image.2 ⟨x, m, rfl⟩))
    obtain ⟨y, n, rfl⟩ := mem_image.1 u
    exact mem_relPreimage.2 ⟨y, n, by simpa [rel, ← e]⟩
  have : (f.copair (-g)).preimage Y |>.relPreimage (N' ⊓ A') |> (· ≤ f.preimage Z) := fun x m => by
    obtain ⟨z, n, h⟩ := mem_relPreimage.1 m
    simpa using add_mem (y ((rel ..).1 h)) (a' (mem_image.2 ⟨z, n, rfl⟩))
  refine (excess_mono₃ (inf_le_inf_left N this) (inf_le_right (a := N))).trans ?_
  rw [excess_of_ge₂ (le_inf inf_le_left (image_le_iff.1 a))]
  linarith [excess_image_eq_excess_preimage₄ f N Z, excess_eq_rank_sub_rank_inf₂ N (f.preimage Z), excess_eq_rank_sub_rank_inf₂ N A]

variable (k) in
def core (Z : Ω.Sub Unit) : Ω.Sub Unit := ⨆ Y : {Y : Ω.Sub Unit // k Y ∧ Y ≤ Z}, Y.1

theorem core_le : core k Z ≤ Z := iSup_le fun Y => Y.2.2
theorem const_core : k (core k Z) := k.iSup_mem fun Y => Y.2.1
theorem le_core (y : k Y) (l : Y ≤ Z) : Y ≤ core k Z := le_iSup_of_le ⟨Y, y, l⟩ le_rfl

namespace Chain
variable (c : Chain k)

def within (N : Ω.Sub Unit) (W : ℕ → Ω.Sub Unit) (i : ℕ) : Ω.Sub Unit := core k (c.T i ⊓ N ⊓ ⨅ m ≤ i, c.K i ⊔ W m)

def narrow (N : Ω.Sub Unit) (W : ℕ → Ω.Sub Unit) : ℕ → Ω.Sub Unit
  | 0 => c.within N W 0
  | i + 1 => (c.q i).image (narrow N W i) ⊔ c.within N W (i + 1)

variable {c}

theorem within_le : c.within N W i ≤ c.T i ⊓ N := core_le.trans inf_le_left
theorem within_le_word (l : m ≤ i) : c.within N W i ≤ c.K i ⊔ W m := core_le.trans (inf_le_of_right_le (iInf₂_le m l))
theorem within_le_narrow : c.within N W i ≤ c.narrow N W i := by cases i; exacts [le_rfl, le_sup_right]

theorem narrow_le (o : On c.Rᶜ N) (l : i ≤ c.n) : c.narrow N W i ≤ c.T i ⊓ N := by
  induction i with
  | zero => exact within_le
  | succ i h => exact sup_le ((image_mono _ (h (by omega))).trans ((c.form_scalar (S := ∅) c.scalar_q o).image_le l le_rfl)) within_le

theorem steps_narrow (a) : (steps c.q i a).image (c.narrow N W i) ≤ c.narrow N W (i + a) := by
  induction a with
  | zero => simp [steps]
  | succ a h => rw [steps, mul_eq_comp, image_comp]; exact le_sup_of_le_left (image_mono _ h)

theorem Form.image_narrow (h : c.Form S d ⊤ N' F) (s : Disjoint c.R S) (n : On (c.R ∪ S)ᶜ N) (w : ∀ m, On (c.R ∪ S)ᶜ (W m)) (o : On S E)
    (e : ∀ i, i + d ≤ c.n → (F i).image (c.T i) ≤ c.K (i + d) ⊔ E) (w' : ∀ m, W (m - d) ⊓ E ≤ W' m) (l : i + d ≤ c.n) :
    (F i).image (c.narrow N W i) ≤ c.narrow (N ⊓ N') W' (i + d) := by
  have key {i} (l : i + d ≤ c.n) : (F i).image (c.within N W i) ≤ c.narrow (N ⊓ N') W' (i + d) := by
    refine (le_core (Class.HasMap.image (h.const i) const_core) (le_inf ?_ (le_iInf₂ fun m b => ?_))).trans within_le_narrow
    · grw [← within, within_le, inf_comm N]; simpa only [top_inf_eq] using (h.times n).image_le l le_rfl
    have := w (m - d); have := c.on_K (i + d)
    grw [← w' m, ← sup_inf_sup (by sites) (by sites)]
    exact le_inf (h.image_sup_le l (w _) (within_le_word (by omega))) ((image_mono _ (within_le.trans inf_le_left)).trans (e i l))
  induction i with
  | zero => exact key l
  | succ i ih =>
    rw [narrow, image_sup, h.image_comm c.scalar_q l ((narrow_le (by sites) (by omega)).trans inf_le_left) le_top]
    refine sup_le ?_ (key l)
    rw [add_right_comm]; exact le_sup_of_le_left (image_mono _ (ih (by omega)))

theorem narrow_le_sup (n : On c.Rᶜ N) (w : On c.Rᶜ (W m)) (l : m + d ≤ c.n) :
    c.narrow N W (m + d) ≤ (steps c.q m d).image (c.T m ⊓ N) ⊔ core k (c.K (m + d) ⊔ W m) := by
  induction d with
  | zero => rw [steps, image_one]; exact le_sup_of_le_left (narrow_le n l)
  | succ d h =>
    refine sup_le ((image_mono _ (h (by omega))).trans ?_) (le_sup_of_le_right (le_core const_core (within_le_word (Nat.le_add_right m (d + 1)))))
    rw [steps, mul_eq_comp, image_comp, image_sup]
    exact sup_le_sup_left (le_core (Class.HasMap.image (c.const c.scalar_q _) const_core)
      ((c.form_scalar (S := ∅) c.scalar_q (by sites)).image_sup_le l (by sites) core_le)) _

end SteinbergRankThree.Correction.Chain
