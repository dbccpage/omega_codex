import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.HighlyRamifiedCharacter
import Gln.GaussianModel.Foundations.Hecke.CompactDual
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Standard
open NumberField GaussianFoundations.Ideles
variable {F : Type} [Field F] [NumberField F]

theorem exists_char {c : Class F} (z : pos c = 0) (n : c ≠ 1) : ∃ χ : Class F →ₜ* Circle, χ c ≠ 1 := by
  let K : Subgroup (Class F) := ⟨⟨⟨{c | pos c = 0}, by simp +contextual⟩, pos_one⟩, by simp⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_ker
  obtain ⟨χ, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (G := K) (a := ⟨c, z⟩) (mt (congrArg Subtype.val) n)
  have m (c) : c / real F (pos c) ∈ K := by simp [K]
  let r : Class F →ₜ* K := ⟨.mk' (fun c => ⟨_, m c⟩) fun _ _ => by simp [real_add, div_mul_div_comm], (continuous_id.div' (continuous_real.comp continuous_pos)).subtype_mk m⟩
  have e : r c = ⟨c, z⟩ := Subtype.ext (div_eq_self.2 (by simp [z]))
  exact ⟨χ.comp r, (congrArg χ e).trans_ne h⟩

theorem exists_ramified (S : Finset (Place F)) {r : Place F → ℝ} (p : ∀ v, 0 < r v) : ∃ χ : Class F →ₜ* Circle, ∀ v ∈ S,
    ∃ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 ∧ ‖u.1 - 1‖ < r v ∧ χ (atFin v u) ≠ 1 := by
  classical
  induction S using Finset.induction generalizing r with
  | empty => simp
  | insert v S _ ih =>
    obtain ⟨N, n, l⟩ := exists_nat_small {v} fun v => lt_min (p v) one_pos
    replace l := lt_min_iff.1 (l v (by simp))
    have e : ‖(1 + N : v.adicCompletion F)‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (norm_one.trans_ne l.2.ne'), norm_one, max_eq_left l.2.le]
    let u := Units.mk0 _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one e))
    obtain ⟨χ, ne⟩ := exists_char (near_atFin (u := u) (𝔠 := ⊤) e (by simpa [u] using l.2.le)).pos_eq fun h => by
      obtain ⟨a, (h : diag a = _)⟩ := (QuotientGroup.eq_one_iff _).1 h
      have : a.1 = 1 := mixedEmbedding_injective F (by simpa only [diag_val, arch_algebraMap, arch_atFin, map_one] using congr(arch ($h).1))
      replace h := congr(ev v ($h).1)
      rw [diag_val, this, ev_atFin] at h; simp [u, n] at h
    choose ρ q triv using exists_radius (GaussianFoundations.HeckeCharacters₂.pull χ)
    obtain ⟨χ', h⟩ := ih fun v => lt_min (p v) (q v)
    simp only [Finset.forall_mem_insert, lt_min_iff] at h ⊢
    by_cases k : χ' (atFin v u) = 1
    · exact ⟨χ * χ', ⟨u, e, by simpa [u] using l.1, by simpa [k]⟩, fun v m => (h v m).imp fun u ⟨e, l, n⟩ => ⟨e, l.1, by
        simpa [show χ (atFin v u) = 1 from (triv v u l.2).1]⟩⟩
    exact ⟨χ', ⟨u, e, by simpa [u] using l.1, k⟩, fun v m => (h v m).imp fun u ⟨e, l, n⟩ => ⟨e, l.1, n⟩⟩

theorem absAt_self (v : Place F) : absAt v v.asIdeal = (pnorm v : ℝ)⁻¹ := by simpa [absAt] using congrArg ((pnorm v : ℝ)⁻¹ ^ ·) (mult_pow v 1)

theorem exists_deep (f : Eigenform F) : ∃ X : Twist f, X.Deep := by
  obtain ⟨χ, ram⟩ := exists_ramified (primeFactors f.level) fun v => pow_pos (absAt_pos v f.level) 2
  obtain ⟨N, n, ker⟩ := exists_U_le_ker χ
  obtain ⟨𝔠, ⟨ne, kills⟩, max⟩ := wellFounded_gt.has_min {𝔠 | 𝔠 ≠ ⊥ ∧ ∀ {u : Idele F}, Near 𝔠 u → χ u = 1}
    ⟨.span {(N : 𝓞 F)}, by simpa, fun {u} h => ker _ ⟨u, mem_level.2 (by simpa [Near, absAt_span, n] using h), rfl⟩⟩
  have deep (v : Place F) (d : v.asIdeal ∣ f.level) : pnorm v * absAt v 𝔠 ≤ absAt v f.level ^ 2 := by
    obtain ⟨u, e, l, n⟩ := ram v ((mem_primeFactors f.level_ne_bot).2 d)
    replace l := (not_le.1 fun l => n (kills (near_atFin e l))).trans l
    rw [absAt, absAt, ← pow_mul] at l ⊢
    rw [← le_inv_mul_iff₀ (pnorm_pos v), ← pow_succ']
    exact (strictAnti_inv_pnorm v).antitone ((strictAnti_inv_pnorm v).lt_iff_gt.1 l)
  refine ⟨⟨𝔠, ne, fun v => (em _).elim (fun d => (le_mul_of_one_le_left (absAt_pos ..).le (one_lt_pnorm' v).le).trans ((deep v d).trans Twist.sq_level_le))
    fun d => absAt_eq_one d ▸ absAt_le_one .., χ, kills⟩, fun v m => ?_⟩
  obtain ⟨𝔡, rfl⟩ := (mem_primeFactors ne).1 m
  have z : 𝔡 ≠ ⊥ := right_ne_zero_of_mul ne
  have e : pnorm v * absAt v (v.asIdeal * 𝔡) = absAt v 𝔡 := by rw [absAt_mul v.ne_bot z, absAt_self, mul_inv_cancel_left₀ (pnorm_pos v).ne']
  refine ⟨(em _).elim (deep v) fun d => by simpa [e, absAt_eq_one d] using absAt_le_one v 𝔡, ?_⟩
  by_contra! h
  refine max 𝔡 ⟨z, fun {u} k => (div_eq_one.1 ?_).trans (h (fin v u) (k.2 v).1 ((k.2 v).2.trans e.ge))⟩
    (Ideal.dvdNotUnit_iff_lt.1 ⟨z, _, v.prime.not_isUnit, mul_comm ..⟩)
  rw [← map_div, ← QuotientGroup.mk_div, div_eq_mul_inv, ← map_inv]
  refine kills ⟨by rw [Units.val_mul, map_mul, arch_atFin, k.1, mul_one], fun w => ?_⟩
  rw [Units.val_mul, map_mul]
  obtain rfl | n := eq_or_ne w v
  · rw [ev_atFin, ← fin_eq_ev, Units.mul_inv]; simp [(absAt_pos ..).le]
  rw [ev_atFin_ne n, mul_one, absAt_mul v.ne_bot z, absAt_eq_one (mt place_dvd_iff.1 n), one_mul]; exact k.2 w

end Automorphic.Standard
