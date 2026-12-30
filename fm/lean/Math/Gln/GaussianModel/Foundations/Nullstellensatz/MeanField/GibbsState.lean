import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.Specialisation
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.DeFinetti

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv
open scoped BigOperators

variable {K L : Lin} [Tensor K] [Tensor L] {m d : ℕ} {a b β : ℝ} {C σ : RankOneConstantFlag K}

theorem Mean.sum_perm (f : Fin m → ℝ) (v : Fin m) : m * ∑ π : Perm (Fin m), f (π⁻¹ v) = m.factorial * ∑ n, f n := by
  have e w : ∑ π : Perm (Fin m), f (π⁻¹ w) = ∑ π : Perm (Fin m), f (π⁻¹ v) := Fintype.sum_equiv (.mulLeft (swap v w)) _ _ (by simp)
  have := Finset.sum_comm (s := .univ) (t := .univ) (f := fun w (π : Perm (Fin m)) => f (π⁻¹ w))
  simp only [e, Equiv.sum_comp] at this; simpa [Fintype.card_perm] using this

theorem Mean.eq_of_le_integral {P : Spins} (M : Mixture P K) {f : M.T → ℝ} (c : Continuous f) (l : ∀ t, f t ≤ a) (h : a ≤ ∫ t, f t ∂M.μ) (t) : f t = a :=
  have i : Integrable f M.μ := c.integrable_of_hasCompactSupport (.of_compactSpace f)
  congrFun ((c.ae_eq_iff_eq M.μ continuous_const).1 ((integral_eq_iff_of_ae_le i (integrable_const a) (.of_forall l)).1
    ((integral_mono i (integrable_const a) l).antisymm (by simpa)))) t

namespace Spins
variable (P : Spins)

variable {P} in
protected theorem IsTest.img (h : P.IsTest d C) (j : SitedFieldEmbedding K L) : P.IsTest d (img j.toEmb C) :=
  ⟨fun t => j.on (h.on t), let ⟨a, b, k⟩ := h.bounded; ⟨a, b, k.map _⟩⟩

theorem isTest_ind {Z : K.Sub Unit} (o : On (P.sites (Ici d))ᶜ Z) : P.IsTest d (ind Z) := ⟨(isLat_class (On _)).ind o, _, IsWeight.ind Z⟩

theorem Φs_eq_gain (m) (C : RankOneConstantFlag K) : P.Φs m C = gain .univ (fun _ => m / m.factorial) fun π : Perm (Fin m) => img (P.shuffle π) C := by
  ext σ; simp only [Φs, gain, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, Fintype.card_perm, Fintype.card_fin]; ring

theorem terms (h : C.LawSupportedIn (Icc a b)) (m : ℕ) :
    Terms .univ (fun _ => m / m.factorial) (fun π : Perm (Fin m) => img (P.shuffle π) C) (fun _ => a) fun _ => b :=
  ⟨fun _ _ => by positivity, fun _ _ => h.map _⟩

theorem Φs_of_symmetric (h : ∀ π : Perm (Fin m), img (P.shuffle π) σ = σ) : P.Φs m C σ = entropy σ + m * pair σ C := by
  have e (π : Perm (Fin m)) : pair σ (img (P.shuffle π) C) = pair σ C := (congrArg (pair · _) (h π).symm).trans ((Map.isEmb_ofEmb _).pair σ C)
  simp [Φs, e]

def gibbsState (C : RankOneConstantFlag K) (m : ℕ) : RankOneConstantFlag K :=
  gibbs (P.sites (Iio m)) .univ (fun _ => m / m.factorial) fun π : Perm (Fin m) => img (P.shuffle π) C

variable [Complete K] [Complete L]

theorem freeEnergy_eq (h : C.LawSupportedIn (Icc a b)) (m) : P.freeEnergy C m = P.Φs m C (P.gibbsState C m) / m := by
  rw [freeEnergy, Φs_eq_gain, ((P.terms h m).isGreatest _).csSup_eq]; rfl

theorem Φs_le_freeEnergy (h : C.LawSupportedIn (Icc a b)) (j : SitedFieldEmbedding K L) {σ : RankOneConstantFlag L} (s : IsState (P.sites (Iio m)) σ) :
    P.Φs m (img j.toEmb C) σ / m ≤ P.freeEnergy C m := by
  rw [P.freeEnergy_eq h, Φs_eq_gain, Φs_eq_gain]; gcongr ?_ / _
  refine le_trans (le_of_eq ?_) (((P.terms h m).gain_le_img j (fun _ _ _ => on_univ _) s inter_subset_left).trans (sub_le_self _ (by positivity)))
  congr 1; ext π : 2; simp

theorem Φ_le_freeEnergy (h : P.IsTest d C) (j : SitedFieldEmbedding K L) {ρ : RankOneConstantFlag L} (s : IsState (P.sites {0}) ρ) (l : d < m) :
    P.Φ d (img j.toEmb C) ρ ≤ P.freeEnergy C m := by
  obtain ⟨a, b, k⟩ := h.bounded
  refine le_trans (le_of_eq ?_) (P.Φs_le_freeEnergy k j (P.isState_statePower s m))
  have : (m : ℝ) ≠ 0 := by norm_cast; omega
  rw [P.Φs_of_symmetric (P.shuffle_statePower s), P.entropy_statePower s, P.pair_statePower s (h.img j) l.le, Φ]; field_simp

theorem exchangeable_gibbs (h : P.IsTest d C) (k : C.LawSupportedIn (Icc a (a + β))) (l : d < m) :
    P.Exchangeable (Real.exp (-(d * β))) (Real.exp (d * β)) m (P.gibbsState C m) := by
  have T := P.terms k m
  refine ⟨T.isState _, ⟨_, Real.exp_pos _, (T.lawSupportedIn_gibbs _ le_rfl).mono Icc_subset_Ici_self⟩, fun π => T.gibbs_perm ?_ fun ρ => ?_, ?_⟩
  · rw [image_move]; exact P.sites_mono (image_subset_iff.2 fun n => (ofFin_lt π).2)
  · exact congrArg _ (Fintype.sum_equiv (.mulLeft π) _ _ fun π' => by congr 2; ext1; exact P.shuffle_shuffle ..)
  let v : Fin m := ⟨d, l⟩
  let F : Finset (Perm (Fin m)) := {π | ¬(π⁻¹ v : ℕ) < d}
  refine ⟨d, l, _, (T.subset F.subset_univ).isState_of_on (T := P.sites (Iio m)) (U := (P.sites {d})ᶜ) (fun π f t => P.off_move (h.on t) fun n e => ?_)
    (P.sites_diff ..).ge, T.gibbs_drop F.subset_univ (le_of_eq ?_) _⟩
  · rw [show n = π⁻¹ v from (ofFin π).injective (e.trans (by simp [v]))]; simpa [F] using f
  have := Mean.sum_perm (fun n => if n.1 < d then 1 else 0) v
  simp only [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right l.le] at this
  simp only [F, ← Finset.filter_not, not_not, Finset.sum_const, nsmul_eq_mul]; field_simp; linear_combination β * this

end Spins

theorem theorem62_of (H : DeFinettiForSubspaces) : FlatVariationalPrinciple := by
  intro K _ _ rich P d C a β h k
  have β0 : 0 ≤ β := by simpa using k.mean_mem.1.trans k.mean_mem.2
  have key (𝒰 : Ultrafilter ℕ) (u : ↑𝒰 ≤ (atTop : Filter ℕ)) : ∃ (E : Extension K) (ρ : RankOneConstantFlag E.Ω), FlatExt E.j ∧ P.Maximises d C E.j ρ ∧
      ρ.LawSupportedIn (Icc 0 (Real.exp (d * β))) ∧ Tendsto (P.freeEnergy C) 𝒰 (𝓝 (P.Φ d (img E.j.toEmb C) ρ)) := by
    have large := (eventually_gt_atTop d).filter_mono u
    obtain ⟨M, -, -, ⟨e, le, te⟩, p, r, i, s, lr⟩ := H K rich P _ _ _ 𝒰 (Real.exp_pos _) (Real.exp_le_exp.2 (neg_le_self (by positivity))) u
      (large.mono fun m => P.exchangeable_gibbs h k)
    obtain ⟨c, lc, tc⟩ := p d C h
    have lim : Tendsto (P.freeEnergy C) 𝒰 (𝓝 (e + c)) := (te.add tc).congr' <| large.mono fun m l => by
      have : (m : ℝ) ≠ 0 := by norm_cast; omega
      rw [P.freeEnergy_eq k, P.Φs_of_symmetric (P.exchangeable_gibbs h k l).symmetric]; field_simp
    have max (E : Extension K) ρ (s : IsState (P.sites {0}) ρ) := ge_of_tendsto lim (large.mono fun m => P.Φ_le_freeEnergy h E.j s)
    obtain ⟨t, l⟩ := exists_le_integral i
    have q : P.Φ d _ (M.ρ t) = _ := Mean.eq_of_le_integral M (M.continuous_entropy.add (M.continuous_pair h)) (fun t => max _ _ (M.state t))
      ((add_le_add le lc).trans (integral_add (M.continuous_entropy.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((M.continuous_pair h).integrable_of_hasCompactSupport (.of_compactSpace _))).ge) t
    rw [← q] at lim max
    exact ⟨_, M.ρ t, M.flat t, ⟨M.state t, max⟩, (s t).mono (Icc_subset_Icc_right (l.trans lr)), lim⟩
  obtain ⟨E, ρ, f, m, s, -⟩ := key _ (Ultrafilter.of_le _)
  obtain ⟨F, σ, y, e, same, x, b, ent, p⟩ := Constants.exists_state rich E.j m.1
  replace m : P.Maximises d C F.j y := ⟨x, fun E' ρ' h => (m.2 E' ρ' h).trans (add_le_add ent (p d C))⟩
  refine ⟨F, y, ⟨.of_comp σ (e ▸ f), same⟩, m, b _ _ s, (tendsto_iff_ultrafilter ..).2 fun 𝒰 u => ?_⟩
  obtain ⟨E', ρ', -, m', -, t⟩ := key 𝒰 u
  rwa [← (m.2 E' ρ' m'.1).antisymm (m'.2 F y m.1)]

end GaussianFoundations.Nullstellensatz
