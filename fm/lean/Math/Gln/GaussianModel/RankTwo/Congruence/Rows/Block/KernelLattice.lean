import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.SlopeCoordinate
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.KernelSpan

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block.Polys
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} {n m : ℕ} (𝒜 : Polys τ K p) {s t e ε v ϱ b : ℝ} {a : Fld} {x : Fin n → ℕ} {A : Fin n → K.Sub Unit}

def rankOn (e s ε : ℝ) (x : Fin n → ℕ) (A : Fin n → K.Sub Unit) : ℝ :=
  exc (redMod e (𝒜.polys Unit s)) (univ.inf fun i => redMod e (𝒜.kernel Unit 1 (x i) ε ⊔ A i))

variable (oA : ∀ i, On 𝒜.sitesᶜ (A i)) (rA : ∀ i, rk (A i) = 1 - v)
include oA rA

theorem excess_inf_redMod_kernel_le (c : Fin n → Qbar) (X) (z : 0 ≤ ε) (l : ε ≤ 1) : exc X (univ.inf fun i => redMod e (𝒜.kernel Unit 1 (c i) ε ⊔ A i)) ≤ n * (ε * v) := by
  grw [le_top (a := X), excess_inf_le_sum_unit]; simp [exc, 𝒜.rk_sup (oA _) z l, rA]

theorem exists_kernel {M : Matrix (Fin 2) (Fin 2) FldInt} {name : Fld → ℕ} {u : Fin n → Fld} (det : M.det ∉ p.asIdeal) (ha : p.abv a ≤ 1)
    (same : ∀ u w, p.abv u ≤ 1 → p.abv w ≤ 1 → if name u = name w then p.abv (u - w) ≤ (p : ℝ)⁻¹ else p.abv (u - w) = 1)
    (hu : ∀ i, p.abv (u i) ≤ 1) (hx : ∀ i, M 0 0 * u i + M 0 1 = x i * (M 1 0 * u i + M 1 1))
    (hε : 0 < ε) (thin : ε ≤ e) (hϱ : 0 < ϱ) (fit : ϱ + (e + ϱ) ≤ 1) (hs : 0 ≤ s) (mass : s + m * ϱ ≤ t) (ht : t ≤ 1)
    (onto : n * ((ϱ + (e + ϱ)) * v) < 𝒜.rankOn e s ε x A + m * b) :
    ∃ Y ≤ (ball 0 : K.Mod Unit), ∃ S : Finset ℕ, #S ≤ m ∧ ∀ w, p.abv w ≤ 1 →
      let Z := 𝒜.kernel Unit 1 (datum.emb (a + p.gen * w)) ϱ
      Y ≤ ball t ⊔ sub Z ∧ ((∀ i, name (u i) ≠ name w) → name w ∉ S → len (ball t) (Y ⊔ ball (e + t) ⊔ sub Z) ≤ ϱ * ϱ + e * b) ∧
      ∀ i I, On 𝒜.sitesᶜ I → name w = name (u i) → len Y (ball (e + t) ⊔ sub (I ⊔ Z)) ≤ e * ϱ * excMod e (A i) I := by
  have he := hε.trans_le thin
  have st i := 𝒜.stable_mod (θ := e) (oA i)
  have pu i := 𝒜.powers (hu i)
  have one : ϱ ≤ 1 := by linarith
  have low : s ≤ t := le_of_add_le_of_nonneg_left mass (by positivity)
  let V := (𝒜.mod e).polys Unit t ⊓ conds (𝒜.mod e) (ϱ + (e + ϱ)) (fun i => datum.emb (u i)) fun i => redMod e (A i)
  let bad := {w | p.abv w ≤ 1 ∧ (∀ i, name (u i) ≠ name w) ∧ b ≤ exc ⊤ (V ⊔ (𝒜.mod e).kernel Unit 1 (datum.emb w) ϱ)}
  have few (S : Finset ℕ) (sub : ↑S ⊆ name '' bad) (card : #S = m) : False := by
    choose! w k eq using sub
    have apart {u w} (k l) (n : name u ≠ name w) := 𝒜.distinct (by simpa only [ite_eq_right n] using same u w k l)
    have a := rankModulo_polys_moebius_le (𝒜.mod e) st (c := fun i => x i) (fun _ => .nat _) hε.le hs (g := M.map intEmb) (fun _ _ => 𝒜.powers (p.norm_int_le _))
      (by simpa [Matrix.det_fin_two, intEmb] using 𝒜.distinct (a := M.det) (b := 0) (by rw [sub_zero]; exact p.notMem_iff_norm.1 det)) pu (low.trans ht)
      fun i => by simpa [intEmb] using congrArg datum.emb (hx i)
    have b := excess_add_sum_excess_le (𝒜.mod e) st pu (e := ϱ + (e + ϱ)) (by positivity) hs (S := S) (fun j m => 𝒜.powers (k m).1)
      (fun _ m _ m' n => apart (k m).1 (k m').1 (by rwa [eq m, eq m'])) (fun i j m => apart (hu i) (k m).1 ((k m).2.1 i)) hϱ.le one (card ▸ mass) ht
    have c := 𝒜.excess_inf_redMod_kernel_le oA rA (fun i => datum.emb (u i)) ((𝒜.mod e).polys Unit t) (by positivity) fit
    have d := card_nsmul_le_sum S _ _ fun j m => (k m).2.2
    simp only [rankOn, 𝒜.red_polys hs, 𝒜.red_sup (oA _) (.nat _) hε.le (by linarith), 𝒜.red_sup (oA _) (pu _) (by positivity) fit] at onto c
    replace a := a.trans (excess_mono₃ le_rfl (conds_anti _ st pu (t := ϱ + (e + ϱ)) (by linarith)))
    simp only [V, conds, card, nsmul_eq_mul] at a b d; linarith
  obtain ⟨S, hS⟩ := (Set.not_infinite.1 fun h : (name '' bad).Infinite => have ⟨S, a, b⟩ := h.exists_subset_card_eq m; few S a b).exists_finset_coe
  obtain ⟨Y, int, H⟩ := 𝒜.exists_lift ha (V := V) (inf_le_left.trans (𝒜.red_polys (hs.trans low)).ge) he (hs.trans low) hϱ.le one
  refine ⟨Y, int, S, le_of_not_ge fun l => have ⟨T, a, b⟩ := exists_subset_card_eq l; few T (hS ▸ a) b, fun w k => ?_⟩
  obtain ⟨value, spans, vanishes⟩ := H w k
  refine ⟨value, fun out n => spans.trans ?_, fun i I o eq => vanishes _ I (oA i) o ?_⟩
  · rw [𝒜.red_kernel (𝒜.powers k) hϱ.le one]; gcongr; exact le_of_not_ge fun l => n (hS.ge ⟨w, ⟨k, out, l⟩, rfl⟩)
  rw [𝒜.red_sup (oA i) (𝒜.powers k) hϱ.le one]
  intro f m
  have kill := 𝒜.kills (q := datum.emb w - datum.emb (u i)) (by simpa only [ite_eq_left eq, ← 𝒜.abs_emb, _root_.map_sub] using same w _ k (hu i)) he (lt_add_of_pos_right e hϱ)
  rw [Lin.Map.mem_preimage, ← (𝒜.mod e).jet_jet (pu i) (𝒜.powers k) hϱ.le (θ := e + ϱ) (by positivity) kill]
  simpa using (𝒜.mod e).jet_mem (κ := Unit) ((𝒜.powers k).sub (pu i)) ϱ (st i) (by simpa using mem_finsetInf.1 m.2 i (mem_univ i))

end RankTwoForms.Congruence.Rows.Block.Polys
