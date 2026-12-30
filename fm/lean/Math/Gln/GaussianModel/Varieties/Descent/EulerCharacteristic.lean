import Gln.GaussianModel.Varieties.Descent.SpinStates.Defs
import Gln.GaussianModel.Varieties.Relation.ToricResolution
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology TensorProduct
open Omega (free turned euler)
open Fintype (card)
variable {F R κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {K : Heart.Bundle R S.width} {L p : ℕ} {a : ℤ}

theorem exists_euler {tw c} {K : Jets.Cx (Heart.toric R S.width) tw} (split : ∀ n, K.Split c n) {m : Matrix _ _ R} (e : m.map (· ⊗ₜ 1) = K.d (p + 1)) :
    ∃ (k : ℕ) (C : ℝ), ∀ (z : Heart.Stage R S.width) n (W : Problem S R Unit), (∀ c f, ∀ v ∈ Omega.solutions n id W, (v · * z.κ c ⊗ₜ f) ∈ Omega.solutions n id W) →
      ∀ ε ≥ 0, (∀ p ≤ k, ∀ q ≤ k, (W.map id).homology (S.units n) (S.degree n (tw p + (a + q))) ≤ ε) →
        |rdim R ↥(free (K.V 1) z n (Omega.solutions n id W) (tw 1 + a) ⊓ (turned Unit z n (K.d 0)).ker) -
          card z.μ * euler K p (mrank m) (fun d => rdim R ((W.map id).sol (S.units n) (S.degree n d))) a| ≤ C * (card z.μ * ε) := by
  have step {tw} {K : Jets.Cx (Heart.toric R S.width) tw} {z : Heart.Stage R S.width} {n X} (closed : ∀ c f, ∀ v ∈ (X : Submodule R (Unit → _)), (v · * z.κ c ⊗ₜ f) ∈ X) :
      Marked.exc (free (K.V 1) z n X (tw 1 + a) ⊓ (turned Unit z n (K.d 0)).ker) ((free (K.V 2) z n X (tw 2 + a)).map (turned Unit z n (K.d 1))) =
        rdim R ↥(free (K.V 1) z n X (tw 1 + a) ⊓ (turned Unit z n (K.d 0)).ker) + rdim R ↥(free (K.V 2) z n X (tw 2 + a) ⊓ (turned Unit z n (K.d 1)).ker) -
          card (K.V 2) * card z.μ * rdim R ↥(Omega.rows S R Unit (S.degree n (tw 2 + a)) ⊓ X) := by
    have all := Omega.rdim_free_inf_ker_turned (n := n) closed (0 : Matrix (K.V 2) Unit R) (tw 2 + a)
    rw [Matrix.map_zero _ (by simp), inf_of_le_left (a := free ..) fun v _ => Omega.turned_zero z n v, mrank_zero] at all
    rw [Marked.excess_of_ge₃ (by rintro _ ⟨v, m, rfl⟩; exact ⟨Omega.turned_mem closed (K.maps 1).cast m, (Omega.turned_mul ..).trans (by rw [K.d_d 0, Omega.turned_zero])⟩)]
    linarith [realModuleDim_inf_ker_add_map (turned Unit z n (K.d 1)) (free (K.V 2) z n X (tw 2 + a))]
  induction p generalizing tw with
  | zero =>
    refine (Omega.exists_exact (α := Unit) split).imp fun k => .imp fun C h z n W closed ε pos le => ?_
    refine le_of_eq_of_le (.trans (congrArg _ ?_) (abs_of_nonneg Marked.excess_nonneg₅)) (h z n _ a ε pos closed (by simpa only [Omega.homology_eq] using le))
    rw [step closed, ← e, Omega.rdim_free_inf_ker_turned closed, Omega.rows_inf]; simp [euler]; ring
  | succ p ih =>
    obtain ⟨k, C, h⟩ := Omega.exists_exact (α := Unit) split
    obtain ⟨k', C', ih⟩ := ih (K := K.tail) (fun n => (split (n + 1)).tail) e
    refine ⟨k + k' + 1, C + C', fun z n W closed ε pos le => ?_⟩
    replace h := (abs_of_nonneg Marked.excess_nonneg₅).trans_le (h z n _ a ε pos closed fun p _ q _ => (Omega.homology_eq ..).ge.trans (le p (by omega) q (by omega)))
    refine le_of_eq_of_le (congrArg _ ?_) (((abs_sub ..).trans (add_le_add h (ih z n W closed ε pos fun p _ q _ => le (p + 1) (by omega) q (by omega)))).trans (add_mul ..).ge)
    rw [step closed, Omega.rows_inf, show ∀ r τ, euler K (p + 1) r τ a = card (K.V 2) * τ (tw 2 + a) - euler K.tail p r τ a from fun r τ => by
      simp [euler, Finset.sum_range_succ', pow_succ, Jets.Cx.tail]; ring]
    change _ = _ - (rdim R ↥(free (K.V 2) z n _ (tw 2 + a) ⊓ (turned Unit z n (K.d 1)).ker) - _); ring

namespace Probe
variable [Nonempty S.ι] (P : Probe K γ.n L) (mem : a ∈ Finset.Icc (0 : ℤ) L)
include mem

theorem rdim_sol_eq_mul_rdim_marksAt {H} (h : Adapted R P.sites H) (m : κ → S.Mark) {c : κ → R} (l : ∀ k, Lies P.sitesᶜ (c k)) (i) :
    rdim R ↥(free (K.cx.V 1) (stage S (γ.n i) H) (γ.n i) (Omega.solutions (γ.n i) id (.range fun k => (m k, fun _ : Unit => c k))) (K.tw 1 + a) ⊓
      (turned Unit (stage S (γ.n i) H) (γ.n i) (K.cx.d 0)).ker) = (P.v.C * S.volume (γ.n i) * (P.C * card (Marked.turn S.width (γ.n i)).μ) : ℕ) *
        rdim R ↥(P.marksAt a none i ⊓ ⨅ k, pre ((P.v.real i).cond (markSpace (m k) (γ.n i))) (c k)) := by
  have s := P.shows (i := i) h mem
  let Y := (Submodule.pi .univ fun _ : K.cx.V 1 × (Marked.turn S.width (γ.n i)).μ => ⨅ k, ((markSpace (m k) (γ.n i)).baseChange R).comap (Real.right (c k))).comap spread.toLinearMap
  have y t : t ∈ Y ↔ ∀ r k, spread t r * c k ⊗ₜ 1 ∈ (markSpace (m k) (γ.n i)).baseChange R := by simp [Y, right_eq, -Prod.forall]
  have push := (P.real i).push_comap (Y := Y) fun x o t h => (y _).2 fun r k => by
    rw [spread_right, ((commute_lies (o.mono Set.subset_union_left) (l k) disjoint_compl_right).tmul (.refl 1)).right_comm]; exact Blocks.mul_mem_baseChange _ ((y t).1 h r k)
  have e : P.marksAt a none i ⊓ ⨅ k, pre ((P.v.real i).cond (markSpace (m k) (γ.n i))) (c k) = P.marksAt a none i ⊓ ((R ∙ (P.real i).top) ⊓ Y.comap (P.real i).vector) :=
    Submodule.ext fun x => and_congr_right fun o => .symm <| (and_iff_right (s.le _ o)).trans <| (y _).trans <| forall_comm.trans <| .trans (forall_congr' fun k => by
      rw [mem_pre, ← P.rows_mem ((P.off_keeps (l k)).1 x o.1.1).1.2, P.rows_off (l k)]; rfl) (Submodule.mem_iInf _).symm
  have top := (P.real i).push_comap (Y := ⊤) fun _ _ _ => id
  rw [Submodule.comap_top, inf_top_eq, inf_top_eq] at top
  rw [e, ← (P.real i).unfolds.rdim_push_eq_mul (inf_le_left.trans (s.le _)), Unfolds.push_inf _ (s.le _) inf_le_left, push, ← inf_assoc, ← top, inf_of_le_left (Unfolds.push_mono _ (s.le _)),
    ← Marked.realDim_map_eq₂ (g := (spread ≪≫ₗ (LinearEquiv.funUnique Unit ..).symm).toLinearMap) (A := _ ⊓ Y) (by simp), Submodule.map_equiv_eq_comap_symm]
  refine congrArg (fun X : Submodule R _ => rdim R X) (Submodule.ext fun t => ?_)
  have := SetLike.ext_iff.1 ((Submodule.map_equiv_eq_comap_symm ..).symm.trans ((Unfolds.push_trans ..).symm.trans (s.push none))) (t ())
  refine .trans ?_ (and_congr this (y _)).symm
  refine (and_congr_left' Omega.mem_cross).trans (and_right_comm.trans (and_congr (and_congr Unique.forall_iff (funext_iff.trans Unique.forall_iff)) (forall_congr' fun r => ?_)))
  rw [Omega.mem_solutions, Set.forall_mem_range]; simp

set_option maxHeartbeats 400000 in
theorem euler_eq {m : Matrix _ _ R} (e : m.map (· ⊗ₜ 1) = K.cx.d (p + 1)) {W : Problem S (UltraPower R γ.filter) Unit} (l : W.LiesOn P.sitesᶜ)
    (reg : ∀ p (q : ℕ), γ.all.defect W (fun _ => (K.tw p + (a + q) : ℤ)) = 0) :
    P.v.C * P.C * rdim (UltraPower R γ.filter) ↥(P.marks γ.filter a none ⊓ P.v.sol id W) = euler K.cx p (mrank m) (fun d => γ.all.dim W fun _ => d) a := by
  obtain ⟨k, C, h⟩ := exists_euler (a := a) K.split.choose_spec e
  have cont {ι : Type} {l : Filter ι} {x : ι → ℤ → ℝ} {y} (t : ∀ d, Tendsto (x · d) l (𝓝 (y d))) : Tendsto (fun i => euler K.cx p (mrank m) (x i) a) l (𝓝 (euler K.cx p (mrank m) y a)) :=
    (tendsto_finsetSum _ fun _ _ => (t _).const_mul _).add ((t _).const_mul _)
  suffices ∀ W : Problem S (UltraPower R γ.filter) Unit, W.Finite → W.LiesOn P.sitesᶜ → |P.v.C * P.C * rdim (UltraPower R γ.filter) ↥(P.marks γ.filter a none ⊓ P.v.sol id W) -
      euler K.cx p (mrank m) (fun d => γ.all.dim W fun _ => d) a| ≤ C * ∑ q ∈ .Iic (k, k), γ.all.defect W fun _ => (K.tw q.1 + (a + q.2) : ℤ) by
    have x := ((Model.tendsto_part (γ := γ.all) (W := W) P.v.1 (P.marks γ.filter a none)).const_mul (P.v.C * P.C : ℝ)).sub (cont fun d => γ.all.tendsto_dim_part W fun _ => d)
    have y := (tendsto_finsetSum (.Iic (k, k)) fun q _ => γ.all.tendsto_defect_part W fun _ => (K.tw q.1 + (a + q.2) : ℤ)).const_mul C
    simp only [reg, Finset.sum_const_zero, mul_zero] at y
    have := le_of_tendsto_of_tendsto' x.abs y fun s => this (W.part s) (W.part_finite s) fun c m => l c (W.part_subset s m)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  clear! W
  intro W fin l
  have := fin.to_subtype
  choose x e o using fun c : W => exists_lift P.countable (l c c.2 ())
  obtain ⟨D, d, cD, lD⟩ := Lies.exists_countable (show Lies P.sitesᶜ x by simpa only [lies_pi] using! o)
  obtain ⟨H, ad, fix⟩ := exists_adapted R P.countable cD (Set.subset_compl_iff_disjoint_left.1 d)
  have t := γ.all.tendsto_dim (fun c : W => c.1.1) (·.1.2) (fun c _ => x c) fun c _ => e c
  have t' := γ.all.tendsto_defect (fun c : W => c.1.1) (·.1.2) (fun c _ => x c) fun c _ => e c
  simp only [Prod.mk.eta, Subtype.range_coe] at t t'
  rw [show P.marks γ.filter a none ⊓ P.v.sol id W = lim γ.filter fun i => P.marksAt a none i ⊓ ⨅ c : W, pre ((P.v.real i).cond (markSpace c.1.1 (γ.n i))) (x c i) by
    simp only [Model.sol, id, ← e, ← lim_pre, ← lim_iInf, ← lim_inf]]
  replace t := ((tendsto_realDim γ.filter fun i => P.marksAt a none i ⊓ ⨅ c : W, pre ((P.v.real i).cond (markSpace c.1.1 (γ.n i))) (x c i)).const_mul (P.v.C * P.C : ℝ)).sub
    (cont fun d => t fun _ => d)
  replace t' := (tendsto_finsetSum (.Iic (k, k)) fun q _ => t' fun _ => (K.tw q.1 + (a + q.2) : ℤ)).const_mul C
  refine le_of_tendsto_of_tendsto' t.abs t' fun i => ?_
  clear t t'
  have eq := P.rdim_sol_eq_mul_rdim_marksAt mem ad (fun c : W => c.1.1) (o · i) i
  have closed c f v (m : v ∈ Omega.solutions (γ.n i) id (.range fun c : W => (c.1.1, fun _ : Unit => x c i))) :
      (v · * (stage S (γ.n i) H).κ c ⊗ₜ f) ∈ Omega.solutions (γ.n i) id (.range fun c : W => (c.1.1, fun _ : Unit => x c i)) := by
    rw [Omega.mem_solutions, Set.forall_mem_range] at m ⊢
    simp only [Fintype.sum_unique, id] at m ⊢
    intro k
    have com : Commute (x k i ⊗ₜ[Qbar] (1 : S.Ring)) ((stage S (γ.n i) H).κ c ⊗ₜ f) := (fix _ ((lD.apply k).apply i) ▸ Heart.commute_odd (moveBy H) (x k i) c).tmul (.one_left f)
    rw [← com.right_comm]; exact Omega.mul_mem_mark (m k) _
  simp only [Germs.scaled, Problem.size]
  generalize (Set.range fun c : W => (c.1.1, fun _ : Unit => x c i) : Problem S R Unit) = V at eq closed ⊢
  have pos (q : ℕ × ℕ) (_ : q ∈ Finset.Iic (k, k)) : 0 ≤ (Problem.map id V).homology (S.units (γ.n i)) (S.degree (γ.n i) (K.tw q.1 + (a + q.2))) := Problem.homology_nonneg ..
  replace h := h (stage S (γ.n i) H) (γ.n i) V closed _ (Finset.sum_nonneg pos) fun p x q y => Finset.single_le_sum pos (a := (p, q)) (by simp [x, y])
  have deg (d : ℤ) : (fun k => ⌈(d : ℝ) * (S.units (γ.all.n i) k : ℕ)⌉) = S.degree (γ.n i) d := funext fun _ => .trans (congrArg Int.ceil (by rw [Int.cast_mul]; rfl)) (Int.ceil_intCast (R := ℝ) _)
  have μ : (0 : ℝ) < card (Marked.turn S.width (γ.n i)).μ := by rw [Marked.card_turn]; positivity
  have vol := γ.volume_pos S i
  rw [eq, show Problem.map id V = V from Set.image_id' V] at h
  simp only [deg, ← Finset.sum_div, show ∀ (τ : ℤ → ℝ) v, euler K.cx p (mrank m) (τ · / v) a = euler K.cx p (mrank m) τ a / v by simp [euler, Finset.sum_div, add_div, mul_div_assoc], ← S.cast_volume]
  have cancel {v μ c c' r e s : ℝ} (_ : 0 < v) (_ : 0 < μ) (h : |c * v * (c' * μ) * r - μ * e| ≤ C * (μ * s)) : |c * c' * r - e / v| ≤ C * (s / v) := by
    rw [abs_le] at h ⊢; field_simp; constructor <;> nlinarith only [h.1, h.2, ‹0 < μ›]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
  replace h := cancel vol μ h
  refine le_of_eq_of_le (congrArg (fun τ => |_ - euler K.cx p (mrank m) τ a / _|) (funext fun d => ?_)) h
  exact congrArg (fun g => rdim R (Problem.sol V (S.units (γ.n i)) g)) (deg d)
end Probe
end GaussianVarieties.Descent
