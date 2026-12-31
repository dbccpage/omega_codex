import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.ProjectionFormula

namespace RankTwoForms.Hybrid.BallRoof
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology NS Finset
open scoped Nat
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {s : Finset ι}
  {ξ η : NS 𝓕} {δ : ℝ}

theorem hasDerivAt_pow {R : Type*} [CommRing R] [Algebra ℝ R] (f : R →ₗ[ℝ] ℝ) (a b c : R) (m : ℕ) :
    HasDerivAt (fun t : ℝ => f ((a + t • b) ^ m * c)) (m * f (a ^ (m - 1) * b * c)) 0 := by
  induction m generalizing c with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (f c)
  | succ m ih =>
    convert! (ih (a * c)).fun_add ((hasDerivAt_id' 0).fun_mul (ih (b * c))) using 1
    · simp [pow_succ, mul_assoc, mul_add, add_mul]
    · obtain _ | m := m
      · simp
      · simp [show a ^ m * b * (a * c) = a ^ (m + 1) * (b * c) by ring, mul_assoc _ b c, add_mul]

theorem vol_add_rest (x : Along s ξ) (p : 0 ≤ δ) : (ξ + δ • ∑ i ∈ sᶜ, ruling 𝓕 i).vol = δ ^ #sᶜ / (#s)! * Cyc.deg 𝓕 (ξ ^ #s * ∏ i ∈ sᶜ, (ruling 𝓕 i).cyc) := by
  have w := (Along.rulings 𝓕 sᶜ).smul p
  have := s.card_add_card_compl
  rw [NS.vol_add, sum_eq_single_of_mem #s (mem_range.2 (by omega)), ← card_compl, NS.coe_smul, smul_pow, rulings_pow]
  · simp only [mul_smul_comm, map_smul, smul_eq_mul]; field_simp
  intro m _ n
  obtain l | l := n.lt_or_gt
  · rw [mul_comm, w.deg_of_lt x.nef (by omega), zero_div]
  · rw [x.deg_of_lt w.nef l, zero_div]

variable (x : Along s ξ) (y : Along s η)
  (h : #s * Cyc.deg 𝓕 (η ^ (#s - 1) * ξ * ∏ i ∈ sᶜ, (ruling 𝓕 i).cyc) < Cyc.deg 𝓕 (η ^ #s * ∏ i ∈ sᶜ, (ruling 𝓕 i).cyc))
include x y h

theorem siu_inequality_along_axes (p : 0 < δ) : letI ζ := (η + δ • ∑ i ∈ sᶜ, ruling 𝓕 i).cyc
    Fintype.card ι * Cyc.deg 𝓕 (ζ ^ (Fintype.card ι - 1) * ξ) < Cyc.deg 𝓕 (ζ ^ Fintype.card ι) := by
  have a := (hasDerivAt_pow (Cyc.deg 𝓕) (η + δ • ∑ i ∈ sᶜ, ruling 𝓕 i).cyc ξ 1 (Fintype.card ι)).div_const ((Fintype.card ι)! : ℝ)
  have b := (hasDerivAt_pow (Cyc.deg 𝓕) η ξ (∏ i ∈ sᶜ, (ruling 𝓕 i).cyc) #s).const_mul (δ ^ #sᶜ / (#s)!)
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ a.hasDerivWithinAt <| b.hasDerivWithinAt.congr_of_mem (fun t l => by
    rw [mul_one, ← NS.coe_smul, ← NS.coe_add, ← NS.coe_add, add_right_comm]; exact vol_add_rest (y.add (x.smul l)) p.le) Set.self_mem_Ici
  rw [mul_one] at this
  rw [← div_lt_div_iff_of_pos_right (c := ((Fintype.card ι)! : ℝ)) (by positivity), this, ← NS.vol, vol_add_rest y p.le]
  gcongr

theorem exists_precedes {α β : Type*} {S : α → _} {T : β → _} (r : ∀ a, 𝓕.Rational (S a)) (r' : ∀ b, 𝓕.Rational (T b))
    (a : ξ ∈ closure (.range fun a => cls 𝓕 (S a))) (b : ∀ δ > (0 : ℝ), η + δ • ∑ i ∈ sᶜ, ruling 𝓕 i ∈ closure (.range fun b => cls 𝓕 (T b))) :
    ∃ (a : ℕ → α) (b : ℕ → β), (∀ m, 𝓕.Precedes (S (a m)) (T (b m))) ∧
      Tendsto (fun m => cls 𝓕 (S (a m))) atTop (𝓝 ξ) ∧ Tendsto (fun m => cls 𝓕 (T (b m))) atTop (𝓝 η) := by
  suffices (ξ, η) ∈ closure {p | ∃ a b, 𝓕.Precedes (S a) (T b) ∧ p = (cls 𝓕 (S a), cls 𝓕 (T b))} by
    obtain ⟨f, m, t⟩ := mem_closure_iff_seq_limit.1 this
    choose a b c e using m
    obtain rfl := funext e
    exact ⟨a, b, c, t.fst_nhds, t.snd_nhds⟩
  refine isClosed_closure.mem_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun δ => (ξ, η + δ • ∑ i ∈ sᶜ, ruling 𝓕 i))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun δ p => ?_)
  obtain ⟨a, n, t⟩ := mem_closure_iff_seq_limit.1 a
  obtain ⟨b, n', t'⟩ := mem_closure_iff_seq_limit.1 (b δ p)
  have k := Cyc.Tends.of (.of_forall fun m => (n' m).choose_spec ▸ nef_cls _) t'
  refine mem_closure_of_tendsto (t.prodMk_nhds t') ?_
  filter_upwards [(((k.pow _).mul (.of (.of_forall fun m => (n m).choose_spec ▸ nef_cls _) t)).deg.const_mul _).eventually_lt (k.pow _).deg (siu_inequality_along_axes x y h p)] with m l
  obtain ⟨⟨X, e⟩, Y, e'⟩ := And.intro (n m) (n' m)
  simp only [← e, ← e', NS.coe_mk, ← map_pow, ← map_mul, Cyc.deg_mk] at l ⊢
  exact ⟨X, Y, (Varieties.siu_theorem (r X) (r' Y) (sub_pos.2 l) le_rfl).1, rfl⟩

end RankTwoForms.Hybrid.BallRoof
