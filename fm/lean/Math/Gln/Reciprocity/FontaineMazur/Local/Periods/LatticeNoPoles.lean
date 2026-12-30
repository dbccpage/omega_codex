import Gln.Reciprocity.FontaineMazur.Local.Periods.LatticeCoordinates
import Gln.Reciprocity.FontaineMazur.Local.Periods.Finite
import Gln.Reciprocity.FontaineMazur.Local.Periods.Family
import Gln.Reciprocity.FontaineMazur.Local.Transport.Main
import Gln.Reciprocity.FontaineMazur.Local.Transport.FarBoxes
import Gln.Reciprocity.FontaineMazur.Local.Transport.RegularFamilies
import Gln.Reciprocity.FontaineMazur.Local.Towers.Windows

open PeriodRingTheory Module Filter MeasureTheory FontaineMazurTheory.Character FontaineMazurTheory.Fine FontaineMazurTheory.Local.Transport

namespace FontaineMazurTheory.Local.Periods

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ}
  {bad : Finset ℕ} {m r w N : ℕ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {n : Type} [Fintype n] [DecidableEq n]

theorem hasRate_div (S : Scale ℕ) (L : ℕ) : HasRate S (· / L) (L : ℝ)⁻¹ := S.small_one.mono fun k => by
  have h := Nat.floor_le (a := (k : ℝ) / L) (by positivity)
  have h' := Nat.lt_floor_add_one ((k : ℝ) / L)
  rw [Nat.floor_div_eq_div] at h h'
  rw [inv_mul_eq_div, abs_le]
  constructor <;> linarith

theorem exists_transported {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G}
    (rank : T.rank = 0) (Z : FarBoxes T ℓ w R) {ι : Type} [Finite ι] {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
    [∀ s : Situation T.toSites ℓ, s.scale.Moderate C] {L : ℕ → Level Ω}
    {y : ι → ∀ k, Pt K → G.points.Point (C k × AdicReg B.toBase r k)} (mild : T.IsMild ℓ L)
    (regular : ∀ i, T.IsRegularFamily L 1 (y i)) {P : Situation T.toSites ℓ → Prop} (generic : ∀ᶠ s in T.generic ℓ, P s)
    (period : ∀ s, P s → ∀ i 𝔔, T.IsPeriod s (fun k => acts k R) 𝔔 (y i)) {j e : ℕ → ℕ} {ε η : ℝ} (hj : ∀ S, HasRate S j ε)
    (he : ∀ S, HasRate S e η) (hε : 0 ≤ ε) (hη : 0 < η) (room : η * B.unit + ε * degree (growth ℓ B.toBase w) < B.unit)
    (killed : ∀ s, P s → ∀ (E : s.Model G) i (φ : ℕ → Pt K) x, (∀ k, (φ k).u = j k * Real.log ℓ) →
      (E.pair 0 x ∈ E.group fun k => y i k (s.point k * φ k)) →
      (fun k => B.gen ^ e k) • move E R (fun k => T.gal (φ k).sheet) x = 0) :
    ∃ (s : _) (φ : ℕ → Pt K), P s ∧ (∀ k, (φ k).u = j k * Real.log ℓ) ∧ ∀ E : s.Model G, ∃ X, E.IsDef X ∧
      E.entropy (AdicReg B.toBase r) ≤ E.dim X + len E (r ^ 2 * (η * B.unit + ε * degree (growth ℓ B.toBase w))) ∧
      ∀ i c x, (E.pair c x ∈ E.group fun k => y i k (s.point k)) → x ∈ X →
        ∃ x', E.pair c x' ∈ E.group fun k => y i k (s.point k * φ k) := by
  have prime : ℓ.Prime := Fact.out
  have pos := B.unit_pos
  have grows : 0 ≤ ε * degree (growth ℓ B.toBase w) := by rw [degree_apply]; unfold growth; positivity
  have := mul_pos hη pos
  obtain ⟨D, hD⟩ : ∃ D : Radii B.toBase, degree D = B.unit - (η * B.unit + ε * degree (growth ℓ B.toBase w)) :=
    ⟨(_ / B.unit) • logs B.ϖ, by rw [map_smul, degree_logs_ϖ, smul_eq_mul]; exact div_mul_cancel₀ _ pos.ne'⟩
  have hD' : degree (D + ε • growth ℓ B.toBase w) = B.unit - η * B.unit := by rw [map_add, map_smul, hD, smul_eq_mul]; ring
  have fits : Fits D := by constructor <;> linarith
  have fits' : Fits (D + ε • growth ℓ B.toBase w) := by constructor <;> linarith
  have stable := T.ae_frequently_stable prime (mild.inf Z.mild)
    (generic.and ((T.generic_le ℓ Z.start).and (Z.eventually_good fits'))) (good := fun _ => True) (by simp [atTop_neBot])
  obtain ⟨v, hv, stable, centre⟩ := ((frequently_ae_iff.2 (by
    rw [T.volume_prime prime]; simpa using prime.log_pos) : ∃ᵐ v, T.prime v = ℓ).and_eventually
      (stable.and (T.ae_exists_isCentre prime))).exists
  obtain ⟨𝔔, centre⟩ := centre hv
  choose φ mem deg using fun k => centre.isPrimeKernel.exists_mem (j k)
  have moved (i) := centre.transport_coarse (N := fun k => L k ⊓ Z.level k)
    (P := fun s => P s ∧ (∀ k, Z.start k ≤ s.u k) ∧ ∀ far (E : s.Model G), (Z.system far E).Good (D + ε • growth ℓ B.toBase w))
    (.inl rank) (fun k => bijective_acts k R) ((regular i).mono (fun _ => inf_le_left) fun _ => le_rfl)
    ((Z.regular fits).mono (fun _ => inf_le_right) fun _ => le_rfl) φ mem (fun k => by rw [deg]; positivity)
    (fun s h => period s h.1 i 𝔔) (fun s h => Z.isBoxFamily h.2.1 fits) fun s ⟨h, far, good⟩ E x z hx box =>
      ⟨move_injective E R _ ((good far E (he _) (by linarith) _ (Z.acts_mem_box far E fits fits' (hj _) deg box)
        (killed s h E i φ x deg hx)).trans (map_zero _).symm), noDigits_eq E z⟩
  obtain ⟨s, -, moved, h, far, -⟩ := ((stable hv).and_eventually ((eventually_all.2 moved).and (T.stable_self ..))).exists
  refine ⟨s, φ, h, deg, fun E => ⟨(Z.system far E).box D, inferInstance, ?_, fun i c x hx box => ?_⟩⟩
  · rw [(Z.system far E).dim_box fits, ← len_add, hD, ← mul_add, sub_add_cancel]
    exact (Z.system far E).entropy_le
  · obtain ⟨_, x', h, -⟩ := moved i E c x 0 hx ((Z.mem_box far E).1 box)
    exact ⟨x', h⟩

theorem ev_eq_zero (form : IsIntegralForm B bad w R) (step : HasStep B m) (b : Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic))
    (e : Ω →+* PadicAlgCl ℓ) {Ψ : n → Bmax ℓ} (period : IsPeriod (leftRep R b ∘ restrict e) (N + 1) Ψ)
    (le : ∀ a, ‖Ψ a‖ ≤ 1) (a : n) : ev ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) 0 (Ψ a) = 0 := by
  by_contra ne
  have : NeZero r := ⟨by rintro rfl; exact b.ne_zero a (Subsingleton.elim ..)⟩
  obtain ⟨d, hd, bez⟩ := (period.isRecurrent a).exists_isBezout (le a) ne
  choose x y z bez using bez
  obtain ⟨Λ, G, _, _, K, _, _, T, _, rank, -, windows⟩ := exists_galoisTower_hasWindows Ω
  obtain ⟨Z⟩ := form.nonempty_farBoxes T ℓ
  obtain ⟨c, hc⟩ : ∃ c, c = d * ((N + 2 : ℕ) * B.unit + degree (growth ℓ B.toBase w)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (r ^ 2 * c / Real.log ℓ)
  obtain ⟨L, fit, room⟩ := ((eventually_gt_atTop (M + d)).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (c / B.unit))).exists
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have loss : (N + 2 : ℕ) * (d * (L : ℝ)⁻¹) * B.unit + d * (L : ℝ)⁻¹ * degree (growth ℓ B.toBase w) = c / L := by rw [hc]; ring
  obtain ⟨_, Y, mild, regular, generic⟩ := exists_solves T step b (fun k => (AddEquiv.funUnique Unit (ZMod (ℓ ^ (m * k)))).symm)
    windows form e (N + 2) (fun (i : Fin (M + 1)) k _ a => (ℓ : Bmax ℓ) ^ (i.1 * (k / L)) * (twoPiI ℓ * Ψ a))
    (fun _ _ _ => ((isPeriod_twoPiI_mul (ℓ := ℓ)).2 period).ell_pow_mul _)
    (fun _ _ _ a => by
      have : ‖(ℓ : Bmax ℓ)‖ ≤ 1 := norm_p_tiltCompletion_lt_one.le
      rw [mul_left_comm]
      exact isSmall_twoPiI_mul (ℓ := ℓ) (by grw [norm_mul, norm_pow, le, this, one_pow, one_mul]))
    (fun k => {x (k / L), y (k / L), twoPiI ℓ * z (k / L)}) (fun _ => Set.toFinite _) (by
      rintro k _ (rfl | rfl | rfl)
      exacts [isSmall_of_root_dvd (bez _).norm_a (bez _).dvd_a, isSmall_of_root_dvd (bez _).norm_y (bez _).dvd_y,
        isSmall_twoPiI_mul (bez _).norm_z])
  obtain ⟨s, φ, ⟨-, models⟩, deg, boxes⟩ := exists_transported rank Z mild regular generic (fun _ h => h.1)
    (fun S => (hasRate_div S L).const_mul d) (fun S => ((hasRate_div S L).const_mul d).const_mul (N + 2)) (by positivity)
    (by positivity) (by rwa [loss, div_lt_comm₀ hL B.unit_pos]) fun s h E i φ x deg mem => by
      obtain ⟨O, γ, -, sol⟩ := h.2 E
      refine smul_eq_zero_of_dvd E (fun _ => pow_dvd_pow_of_dvd ((dvd_pow_self _ step.pos.ne').trans step.associated.symm.dvd) _) <|
        move_injective E R γ <| coord_ext E (step.regCoords b) fun a => ?_
      rw [move_smul, coord_pow_smul _ O, map_zero, map_zero]
      exact ((sol i).obeys deg mem).pow_eq_zero (sol i).mem (fun _ => map_zero _) a
  obtain ⟨E, exact⟩ := s.exists_model G
  obtain ⟨O, γ, sub, sol⟩ := models E
  obtain ⟨X, _, codim, moved⟩ := boxes E
  have zero (k : ℕ) : ((fun _ => 1 : ℕ → Pt K) k).u = ((fun _ => 0 : ℕ → ℕ) k) * Real.log ℓ := by simp
  have single (i c) : coord E (fun k => (AddEquiv.funUnique Unit (ZMod (ℓ ^ (m * k)))).symm) i c = c :=
    (coord_eq ..).trans (E.id_map c)
  have one : (fun _ : ℕ => T.gal (1 : Pt K).sheet) = 1 := funext fun _ => T.gal.map_one
  have count := O.le_codim (N := N) (M := M) (.id _) Function.bijective_id (fun a => (coord E (step.regCoords b) a).comp (move E R γ))
    (fun x h => move_injective E R γ (coord_ext E _ fun a => (h a).trans (by simp only [map_zero]))) (fun k => bez (k / L))
    (fun a k => by simpa using (sol 0).mem k () a) (fun k => by simpa [Set.insert_subset_iff] using sub k)
    (fun k => by grw [← add_mul, fit.le, Nat.mul_div_le]; exact Nat.le_mul_of_pos_left k step.pos)
    (fun i => E.group fun k => Y i k (s.point k * 1))
    (fun i => (E.group fun k => Y i k (s.point k * φ k)).map (E.both E.fst ((move E R fun k => T.gal (φ k).sheet).comp E.snd)))
    (fun i => have := (sol i).isCrudePointMul zero; inferInstance) (fun i => ((sol i).dim_eq zero).ge)
    (fun i c x h => by simpa only [single, one, move_one, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using (sol i).obeys zero h)
    (fun i c x h => by
      obtain ⟨c', x', mem, same⟩ := E.exists_pair.1 h
      obtain ⟨rfl, rfl⟩ : c' = c ∧ move E R (fun k => T.gal (φ k).sheet) x' = x := by simpa using same
      simpa only [single, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using (sol i).obeys deg mem) X
    fun i _ c x h mem => by
      obtain ⟨x', h'⟩ := moved i c x (by simpa only [mul_one] using h) mem
      exact ⟨move E R (fun k => T.gal (φ k).sheet) x', _, h', by simp⟩
  have rate : (E.value fun k => (M * (k / L) : ℕ) * Real.log ℓ) = len E (M * Real.log ℓ / L) := by
    rw [E.value_mul_const, E.value_eq ((hasRate_div s.scale L).const_mul M) fun _ => le_rfl, ← E.value_mul_const]
    exact congrArg _ (funext fun _ => by ring)
  have pos : 0 < E.value fun k => k := not_le.1 fun h => by
    obtain ⟨k, h, h'⟩ := ((s.small_iff.1 ((exact _).1 h) _ one_half_pos).and (s.le_atTop (eventually_gt_atTop 0))).exists
    linarith [Nat.cast_pos (α := ℝ).2 h']
  have := len_lt E pos (div_lt_div_of_pos_right ((div_lt_iff₀ (Fact.out : ℓ.Prime).log_pos).1 hM) hL)
  rw [loss, ← mul_div_assoc] at codim
  linarith

end FontaineMazurTheory.Local.Periods
