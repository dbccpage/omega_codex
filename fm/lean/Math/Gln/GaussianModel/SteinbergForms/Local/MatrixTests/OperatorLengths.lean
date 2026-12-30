import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Defs
import Gln.GaussianModel.SteinbergForms.Theta.TensorProduct

noncomputable section

namespace SteinbergForms.Local.Lengths

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree Filter Topology Lin.Sub
open SteinbergRankThree.Datum (ℓ)

variable {K : Lin} [Tensor K] [ValuedField K] {J : Type} [Finite J] {s s' : J → Bop K} {Y : J → K.Sub Unit} {θ θ' D t : ℝ} {u v : Bop K} {S : Set Site}

theorem mem_opSol {x} : x ∈ opSol s Y θ ↔ ∀ j, sub.onMap (s j).val x ∈ sub (Y j) ⊔ ball θ := by simp [opSol, mem_preact]

theorem opSol_mul (u : Bop K) : opSol (s · * u) Y θ = u.val.submodulePreimage (opSol s Y θ) := by ext; simp [mem_opSol, mem_preact]

theorem twist_opSol : twist t (opSol s Y θ) = opSol s Y (t + θ) := by
  simp only [opSol, Hom.map_inter, ← preact_twist, Hom.map_sup, twist_sub, twist_ball]

def tuple (s : J → Bop K) : K.Map Unit (J × Unit) := (Lin.Map.pi fun j => (s j).val).comp (.ofMat (.pull Prod.snd))

@[simp] theorem tuple_apply (x) : tuple s x = fun p => (s p.1).val x p.2 := by ext; simp [tuple]

@[simp] theorem onMap_tuple_apply (x) : sub.onMap (tuple s) x = fun p => sub.onMap (s p.1).val x p.2 := by ext; simp [tuple]

theorem opSol_eq : opSol s Y θ = (tuple s).submodulePreimage (sub (.pi Y) ⊔ ball θ) := by
  have : sub (.pi Y) ⊔ ball θ = .pi fun j => sub (Y j) ⊔ ball θ := by rw [pi_sup]; simp
  ext; rw [this, mem_opSol, mem_preact, Lin.Sub.mem_pi, onMap_tuple_apply]

variable [SteinbergRankThree.Datum]

theorem act_le_mark {X : K.Sub Unit} (o : u.On S) (k : On Sᶜ X) (n : ‖u‖ ≤ (ℓ : ℝ) ^ (-t)) : u.val.act (sub X ⊔ ball θ) ≤ sub X ⊔ ball (θ + t) := by
  rw [act_sup, act_sub, Adic.image_of_indep ⟨S, o, k⟩]
  exact sup_le_sup (sub.mono inf_le_right) ((Bop.norm_le_iff.1 n).act_le θ)

section
variable (h : ∀ j, ‖s j‖ ≤ 1)
include h

theorem ball_le_opSol (Y θ) : ball θ ≤ opSol s Y θ := fun _ m => mem_opSol.2 fun j => le_sup_right (a := sub (Y j)) ((mem_preact _).1 (Bop.ball_le_preact (h j) θ m))

theorem within_opSol (Y θ) {M : K.Mod Unit} (w : M ≲ ball 0 := by within) : M ≲ opSol s Y θ := w.trans (ball_within (ball_le_opSol h Y θ) 0)

theorem opLength_mul (u : Bop K) : opLength (s · * u) Y θ = len u.lattice (opSol s Y θ) := by
  rw [opLength, opSol_mul, ← len_act_eq _ _ _ (within_opSol h Y θ u.lattice_within)]; rfl

theorem opLength_mul_le (n : ‖u‖ ≤ 1) : opLength (s · * u) Y θ ≤ opLength s Y θ :=
  (opLength_mul h u).trans_le (len_mono_left (Bop.norm_le_one_iff.1 n) _ (within_opSol h Y θ))

theorem opLength_mul_add_le (u v : Bop K) : opLength (s · * (u + v)) Y θ ≤ opLength (s · * u) Y θ + opLength (s · * v) Y θ := by
  have w := within_opSol h Y θ (u.lattice_within.sup v.lattice_within)
  simp only [opLength_mul h]
  exact (len_mono_left (Bop.lattice_add_le u v) _ w).trans (len_sup_le _ _ _ w)

theorem opLength_mul_le_rank (n : ‖u‖ ≤ 1) (p : 0 ≤ θ) : opLength (s · * u) Y θ ≤ θ * u.rank := by
  rw [opLength_mul h, Bop.rank, ← Bop.span_lattice]
  exact len_le_mul_rk p (((twist θ).mono (Bop.norm_le_one_iff.1 n)).trans (by simpa using ball_le_opSol h Y θ))

theorem opLength_add_le (p : 0 ≤ D) : opLength s Y (θ + D) ≤ opLength s Y θ + D := by
  have a := len_triangle (ball 0) (ball D) (opSol s Y (D + θ)) (by simp) (within_opSol h Y _)
  have b := len_twist D (ball 0) (opSol s Y θ) (within_opSol h Y _)
  rw [twist_opSol, twist_ball, add_zero] at b
  rw [b] at a
  simpa [opLength, len_ball_ball p, add_comm] using a

theorem opLength_idem (n : ‖u‖ ≤ 1) (e : u * u = u) (o : u.On S) (k : ∀ j, (s j).On Sᶜ) (y : ∀ j, On Sᶜ (Y j)) :
    opLength (s · * u) Y θ = u.rank * opLength s Y θ := by
  have l : Lies Sᶜ (opSol s Y θ) := Class.inter _ fun j => Lies.lies_submodulePreimage (Class.sup _ (lies_sub.2 (y j)) (lies_ball ..)) (k j)
  have := len_act_pow (α := Unit) (e := u.val) (lies_ball Sᶜ 0) l (within_opSol h Y θ) (by rwa [compl_compl]) (Bop.norm_le_one_iff.1 n) (by rw [← map_mul, e])
  rw [opLength_mul h]
  simpa [Bop.rank, Bop.lattice, opLength] using this

theorem opLength_add_mul_le (l : ball 0 ⊓ opSol s Y θ ≤ opSol s' Y θ') (n : ‖u‖ ≤ 1) (z : ∀ j, s' j * u = 0) :
    opLength s' Y θ' + opLength (s · * u) Y θ ≤ opLength s Y θ := by
  have w := within_opSol h Y θ (M := ball 0)
  have e := len_eq_of_le_right (ball 0) l (Within.rfl.inf w)
  rw [len_inf, inf_comm _ (opSol s Y θ), len_inf_of_le inf_le_left] at e
  rw [opLength_mul h, opLength, opLength, e, add_le_add_iff_left]
  refine len_mono_left (le_inf (Bop.norm_le_one_iff.1 n) (act_le_iff.2 fun x _ => ?_)) _ (inf_le_left.trans_within w)
  simp [← opSol_mul, mem_opSol, z]

theorem opLength_le (l : ball 0 ⊓ opSol s Y θ ≤ opSol s' Y θ') : opLength s' Y θ' ≤ opLength s Y θ :=
  (le_add_of_nonneg_right (len_nonneg ..)).trans (opLength_add_mul_le h l (u := 0) (by simp) (by simp))

theorem act_tuple_le : (tuple s).act (ball 0) ≤ ball 0 := act_le_iff.2 fun x m => by
  rw [mem_preact, ← pi_ball, Lin.Sub.mem_pi, onMap_tuple_apply]
  intro j
  have := (mem_preact _).1 (Bop.ball_le_preact (h j) 0 m)
  simpa only using this

theorem opLength_eq (p : 0 ≤ θ) : opLength s Y θ = len ((tuple s).act (ball 0)) (lat (.pi Y) ⊔ ball θ) := by
  have l := act_tuple_le h
  rw [opLength, opSol_eq, ← len_act_eq _ _ _ ((within_ball l θ).trans_le le_sup_right), ← len_inf_of_le l, sup_comm,
    sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm, lat]

theorem opLength_div (p : 0 < θ) : opLength s Y θ / θ = len ((tuple s).act (ball 0) ⊔ lat (.pi Y)) (ball θ) / θ - rk (Lin.Sub.pi Y) := by
  rw [opLength_eq h p.le, len_sup_eq _ _ _ (within_ball (sup_le (act_tuple_le h) (lat_le_ball _)) θ), len_lat_ball _ p.le]
  field_simp; ring

theorem opLength_div_mono (p : 0 < θ) (l : θ ≤ θ') : opLength s Y θ / θ ≤ opLength s Y θ' / θ' := by
  rw [opLength_div h p, opLength_div h (p.trans_le l)]
  exact sub_le_sub_right (len_div_mono (sup_le (act_tuple_le h) (lat_le_ball _)) p l) _

theorem tendsto_opLength (o : ∀ j, (s j).On S) (y : ∀ j, On Sᶜ (Y j)) :
    Tendsto (fun θ => opLength s Y θ / θ) atTop (𝓝 (1 - rk (inter fun j => (s j).val.ker ⊔ Y j))) := by
  have e : (inter fun j => (s j).val.ker ⊔ Y j) = (tuple s).preimage (.pi Y) := by
    have (j : J) : (s j).val.ker ⊔ Y j = (s j).val.preimage (Y j) := by
      simpa [sup_comm] using (Theta.preimage_pow (f := (s j).val) ⟨S, o j, y j⟩).symm
    ext; simp [this]
  have t := (tendsto_len_div_atTop ((tuple s).act (ball 0) ⊔ lat (.pi Y)) (sup_le (act_tuple_le h) (lat_le_ball _)).within).sub_const (rk (Lin.Sub.pi Y))
  convert t.congr' ((eventually_gt_atTop 0).mono fun θ p => (opLength_div h p).symm) using 2
  rw [e, Hom.map_sup, span_act, span_ball, span_lat, Lin.Map.rk_preimage, Nat.card_unique, Nat.cast_one, sub_sub_cancel]; rfl

end

theorem opSol_le (y : ∀ j, On Sᶜ (Y j)) (f : ∀ j, ∃ u : Bop K, u.On S ∧ ‖u‖ ≤ (ℓ : ℝ) ^ (-(θ' - θ)) ∧ ‖s' j - u * s j‖ ≤ (ℓ : ℝ) ^ (-θ')) :
    ball 0 ⊓ opSol s Y θ ≤ opSol s' Y θ' := fun x m => mem_opSol.2 fun j => by
  obtain ⟨u, o, n, d⟩ := f j
  have a := (mem_preact _).1 (act_le_iff.1 (act_le_mark o (y j) n) (mem_opSol.1 m.2 j))
  have b := le_sup_right (a := sub (Y j)) ((mem_preact _).1 (act_le_iff.1 (Bop.norm_le_iff.1 d) m.1))
  rw [add_sub_cancel] at a
  simpa using add_mem b a

end SteinbergForms.Local.Lengths
