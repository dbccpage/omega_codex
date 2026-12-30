import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Basic
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.FibreRanks
import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations.Points.LPoint
open Lin.Sub Module Filter
variable {k : Type} [Field k] {ι κ T X : Type} [Finite ι] [Finite κ] [Finite T]

private theorem exists_generic (A : T → Matrix κ ι k) (N : ℕ) : ∃ G : Matrix ((T → Fin (N + 1)) × κ) ((T → Fin N) × ι) k,
    ∀ (S : Submodule k (ι → k)) (t), (∀ v ∈ S, act (A t) v = 0 → v = 0) → ∀ x ∈ familySum₂ fun _ => S, act G x = 0 → x = 0 := by
  classical
  have := Fintype.ofFinite T
  refine ⟨scalarMatrixOf k fun x q => ∑ p : T × (T → Fin N) with ∀ s, (q.1 s : ℕ) = p.2 s + if s = p.1 then 1 else 0, act (A p.1) (fun i => x (p.2, i)) q.2,
    fun S t h x m n => ?_⟩
  suffices ∀ a b, b t = a → (fun i => x (b, i)) = 0 from funext fun q => congrFun (this _ q.1 rfl) q.2
  intro a
  induction a using WellFoundedGT.induction with | _ a ih => ?_
  rintro b rfl
  refine h _ (mem_piSubmodule.1 m b) (funext fun c => .trans ?_ (congrFun n (fun s => ⟨b s + if s = t then 1 else 0, by split <;> omega⟩, c)))
  rw [act_scalarMatrix_of_formula, Finset.sum_eq_single_of_mem (t, b) (by simp)]
  rintro ⟨t', b'⟩ e ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e
  obtain rfl | d := eq_or_ne t t'
  · exact (ne (congrArg _ (funext fun s => Fin.ext (by have := e s; omega)))).elim
  · have := e t
    simp only [d, ite_true, ite_false] at this
    simp [ih (b' t) (by omega) b' rfl]

private theorem exists_coords (S : Submodule k (ι → k)) {r : ℕ} (h : finrank k S = r) : ∃ e : Fin r → ι, ∀ v ∈ S, (∀ l, v (e l) = 0) → v = 0 := by
  let c (i : ι) : Dual k S := LinearMap.proj i ∘ₗ S.subtype
  have s : Submodule.span k (.range c) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v n => by
    by_contra! z; exact n (Subtype.ext (funext fun i => z _ ⟨i, rfl⟩))
  obtain rfl : finrank k (Submodule.span k (.range c)) = r := by rw [s, finrank_top, Subspace.dual_finrank_eq, h]
  obtain ⟨f, m, t, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k (.range c)
  choose e m using m
  refine ⟨e, fun v n z => funext fun i => ?_⟩
  have : Dual.eval k S ⟨v, n⟩ = 0 := LinearMap.ext_on_range (t.trans s) fun l => by rw [← m]; exact z l
  exact LinearMap.congr_fun this (c i)

private theorem le_of_pow {a b : ℝ} {d : ℕ} (h : ∀ N : ℕ, N ^ d * a ≤ (N + 1) ^ d * b) : a ≤ b := by
  simpa using le_of_tendsto' (((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d).mul_const a) (b := b) fun N => by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]; exact h N

private theorem exists_injective {E : X → Submodule k (ι → k)} {r : ℕ} (h : ∀ p, finrank k (E p) = r) (N : ℕ) :
    ∃ G : Matrix (((Fin r → ι) → Fin (N + 1)) × Fin r) (((Fin r → ι) → Fin N) × ι) k, ∀ p, ∀ x ∈ familySum₂ fun _ => E p, act G x = 0 → x = 0 :=
  (exists_generic (fun e : Fin r → ι => (Mat.pull e).toK k) N).imp fun _ g p =>
    let ⟨e, i⟩ := exists_coords (E p) (h p)
    g _ e fun v m z => i v m (by simpa [funext_iff] using z)

variable [Ground k] [Variety k X] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] (P : LPoint X L) {E : X → Submodule k (ι → k)}

theorem rk_eq (h : Subbundle E) (p : X) : rk (P E) = finrank k (E p) * rk P.base := by
  classical
  have := Fintype.ofFinite ι
  apply le_antisymm
  · refine le_of_pow (d := Fintype.card ι ^ finrank k (E p)) fun N => ?_
    obtain ⟨G, g⟩ := exists_injective (h.rank_eq · p) N
    have e := P.ker_eq G (.subbundle_familySum fun _ => h) (.const ⊥) fun p v => ⟨by rintro rfl; exact ⟨zero_mem _, act_zero G⟩, fun m => g p v m.1 m.2⟩
    have l := rk_mono (scalarMap_le_iff_le_scalarComap.2 ((P.le_base (E := fun p => familySum₂ fun _ => E p)).trans (pow_le_scalarComap G _)))
    rw [rk_scalarMap_eq_exc_scalarKer, excess_eq_rank_sub_rank_inf₂, ← e, P.apply_dpi_eq_pi fun _ => h] at l
    simpa [rk_bot, mul_assoc] using l
  suffices Nat.card ι * rk P.base - rk (P E) ≤ finrank k (perp (E p)) * rk P.base by
    rw [← finrank_add_perp (E p)] at this; push_cast at this; linarith
  refine le_of_pow (d := Fintype.card ι ^ finrank k (perp (E p))) fun N => ?_
  obtain ⟨G, g⟩ := exists_injective (h.perp.rank_eq · p) N
  have e q : (familySum₂ fun _ => E q) ⊔ Submodule.map (actₗ k G.transpose) ⊤ = ⊤ := top_unique fun v _ => mem_iff_perp.2 fun w m => by
    rw [mem_perp] at m
    rw [g q w (mem_piSubmodule.2 fun a => mem_perp.2 fun u n => ?_) (funext fun c => ?_), zero_dotProduct]
    · simpa [dotProduct, Fintype.sum_prod_type] using m (fun c => if c.1 = a then u c.2 else 0)
        (Submodule.mem_sup_left (mem_piSubmodule.2 fun b => by by_cases e : b = a <;> simp [e, n, ← Pi.zero_def]))
    · rw [act_apply]
      exact m (G c) (Submodule.mem_sup_right ⟨Pi.single c 1, trivial, by simp [act_eq, Pi.single_apply]⟩)
  have s := P.sup_eq (.subbundle_familySum fun _ => h) (.const _) ((Subbundle.const ⊤).congr fun q => (e q).symm)
  rw [funext e, P.apply_dpi_eq_pi fun _ => h, P.image G.transpose (.const ⊤) (.const _) fun _ => rfl] at s
  have l := (congrArg rk s).le
  grw [rk_sup_le, rank_scalarMap_le] at l
  simp at l ⊢; linarith

end GaussianFoundations.Points.LPoint
