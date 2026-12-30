import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.ShtukaTranslate
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.OutgoingMorphisms
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Fibre

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [Shtuka.HasCross W]
  {φ : W.Fibre I} {τ : ℝ} {s δ Δ : I → ℝ} {ω : I → W.Place}

open GalRep Shtuka in
theorem spreadFlag_mor_local_window {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {Y' : ∀ i, W.Flag (X i)}
    {f : ∀ i, Res ℤ_[2] (m.O ⊗[ℤ_[2]] ℤ_[2]) (S.n i) →+ X i} (hs : ∀ i, 0 < s i) (hΔ : ∀ i, s i * I.U i ^ 4 / S.x i ≤ Δ i)
    (hY : (W.generic I).State Y') (l : W.Light Y' s)
    (mor : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ Galois.window m.V.S (S.x i)) → HoldsAtPlacesOverPrimeSequence W (fun _ => m.V) p fun ω =>
      (W.fibre I ω Δ).Mor (S.β τ) Y' fun i => (f i).comp (markHom ℤ_[2] ℤ_[2] (S.n i) (m.V.ρ (W.frob (ω i))))) :
    (W.generic I).Mor (spreadFlag W (fun _ => m.V) (fun _ => m.V.frame) (fun i => S.x i) s (S.β τ))
      (fun i => ((Module.finrank ℤ_[2] m.O : ℝ) • Y' i)) f := by
  have hV := m.small I
  have h := hV.frames
  have hx := S.large_x
  have hy := S.state_β (W.generic I) τ
  have pos (i) : 0 ≤ Δ i := le_trans (by have := hs i; positivity) (hΔ i)
  let c : ℝ := Module.finrank ℤ_[2] m.O
  let C (i : I) (ω : W.Place) := W.oplus ((c : ℝ) • GalRep.mark W (m.V.ρ (W.frob ω)) (S.β τ i)) ((c : ℝ) • Y' i)
  have key : ∀ᶠ ω in I.nearly fun i => W.weighted (m.V.weight m.V.frame (S.x i)),
      W.SameAt ω (fun i => Δ i / I.U i) (fun i => W.move (shear (f i)) (C i (ω i))) fun i => C i (ω i) := by
    unfold HeightedPlaceSystem.SameAt
    refine Index.nearly_forall_gt (fun ε ε' ω _ le e => e.mono fun i e =>
      e.trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))) fun ε hε => ?_
    refine h.nearly_of_at hV hx .empty (q := fun i ω => dist ((W.red ω (Δ i / I.U i)).flag (W.move (shear (f i)) (C i ω)))
      ((W.red ω (Δ i / I.U i)).flag (C i ω)) ≤ ε * √(I.U i)) fun p hp =>
        Eventually.mono (mor p (hp.mono fun _ h => h.1)) fun ω k d => ?_
    have g := W.generic_finer (W.fibre I ω Δ)
    have k := ((g.state hy).mark_mor (z := fun i => m.V.ρ (W.frob (ω i))) (f := f) S.modulus
      (Eventually.mono d fun i d => m.V.isUnit d) (g.state hY) (k d)).smul c
    refine W.sameAt_of_same (Δ' := fun i => Δ i / I.U i) k (fun a ha => ?_) ε hε
    filter_upwards [I.eventually_ge a⁻¹] with i u
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ ha u) (pos i)
  refine ((h.marking hV hx hy.tame c).mor_avg_local (s := s) (Δ := fun i => Δ i / I.U i) (f := f)
    (marking_const (hY.tame.dil (t := fun _ => c) (B := c) (.of_forall fun _ => le_rfl)) _) ?_ ?_).congr
    (h.same_average_avgMarks hV hx _ s _).symm ((l.dil c).avg_const (.of_forall hs))
  · obtain ⟨B, hB, w⟩ := h.weight_le hV hx
    obtain ⟨a, ha, lg⟩ := S.size_x.moderate.exists_log_le
    filter_upwards [w, lg, I.eventually_ge (B * (1 + a))] with i w lg big
    refine ⟨hs i, fun v => ?_⟩
    have u := I.U_pos i
    have := hs i
    have : B * (1 + Real.log (S.x i)) ≤ I.U i ^ 2 := by
      have := I.one_le i
      calc _ ≤ B * (1 + a) * I.U i := by rw [mul_assoc]; gcongr; linarith
        _ ≤ _ := by rw [sq]; gcongr
    calc _ ≤ s i * (I.U i ^ 2 / S.x i) * I.U i := by gcongr; exact (w v).trans (by rw [← mul_div_assoc]; gcongr)
      _ = s i * I.U i ^ 4 / S.x i / I.U i := by field_simp
      _ ≤ _ := by gcongr; exact hΔ i
  · filter_upwards [key, (W.tendsto_prime_weighted _).eventually (h.nearly hV hx .empty)] with ω a b
    have k : (W.fibre I ω fun i => Δ i / I.U i).Mor (fun i => ((c : ℝ) • GalRep.mark W (m.V.ρ (W.frob (ω i))) (S.β τ i)))
      (fun i => ((c : ℝ) • Y' i)) f := a.same
    refine k.congr (.of_eq ?_) (.refl _)
    filter_upwards [b, h.sub] with i ⟨b, _, e⟩ sub
    rw [W.underlyingPrime_p_eq_char, Galois.mem_window] at b
    rw [m.V.place_eq b.1 b.2.1 ((m.V.place_mem b.1 b.2.1).1 (sub _ e))]

theorem generic_mor_average_shtuka (h : S.flags.Near δ s) (h0 : 0 ≤ τ) (le : τ + S.a ≤ 100 * S.top) :
    (W.generic I).Mor (S.RescaledSpreadFlag s τ) (S.Z δ (τ + S.a)) fun _ => .id _ := by
  have r := rank_pos m
  have l := (zFacts W I m).low h.pos
  let Δ i := max (δ i) (s i / Module.finrank ℤ_[2] m.O * I.U i ^ 4 / S.x i)
  have hΔ : I.HasSize (Δ / δ) 0 := by
    have := (((h.ge.mul S.size_x.inv.sizeLE).mul_negligible ((Index.hasSize_U (I := I)).pow₀ 4).sizeLE).const_mul
      (Module.finrank ℤ_[2] m.O : ℝ)⁻¹).mono (b := 0) (by simp)
    refine Index.Negligible.hasSize (((Index.SizeLE.const 1).max this).congr (.of_forall fun i => ?_))
      (.of_forall fun i => (one_le_div (h.pos i)).2 (le_max_left _ _))
    simp only [Pi.div_apply, Δ, ← max_div_div_right (h.pos i).le, div_self (h.pos i).ne']
    congr 1
    ring
  have k := S.spreadFlag_mor_local_window (τ := τ) (Δ := Δ) (f := fun i => Res.map (S.n i) (TensorProduct.rid ℤ_[2] m.O).toLinearMap)
    (fun i => div_pos (h.pos' i) r) (fun i => le_max_right _ _) (S.state_box l.toIsLattice (τ + S.a))
    ((l.low _ _ S.modulus (S.t_le _)).mono (.of_forall fun i => div_pos (h.pos' i) r)
      ((h.le.const_mul (Module.finrank ℤ_[2] m.O)).congr (.of_forall fun i => by simp only [Pi.div_apply]; field_simp))).light
    fun p hp => Eventually.mono (Shtuka.Z_frob W (m.small I) h.pos (Shtuka.window_good hp S.size_x.moderate)
      (Shtuka.window_sizeLE hp S.size_x.sizeLE) zero_le_one hΔ (Adic.traces I m)) fun ω k d =>
        (S.mor_of_bdd (k d) h0 (by simp) (by simpa)).of_eq <| .of_forall fun i => by
          rw [← Res.map_comp]; exact congrArg _ (LinearMap.ext_ring (by simp))
  have st := S.state_spreadFlag_frame (fun i => div_pos (h.pos' i) r) τ
  let e i := Res.congr (S.n i) (TensorProduct.rid ℤ_[2] m.O)
  obtain ⟨D, b⟩ := S.box_wide h.pos' h0 (by linarith [S.a.cast_nonneg (α := ℝ)])
  refine (b.mor_of_smul (l.box _ _ S.modulus (S.t_le _)) one_pos r ?_).smul _
  simp only [GaussianFoundations.Flag.one_smul]
  exact (k.comp (st.move_mor e) (st.move e) st ((S.state_box l.toIsLattice _).smul r.le)).of_eq
    (.of_forall fun i => AddMonoidHom.ext (e i).apply_symm_apply)

theorem map_Lo (h : ∀ i, 0 < δ i) (φ : W.Fibre I) (τ : ℝ) :
    (φ.N (S.Lo δ τ)).map (φ.hom S.flags.y₂) = φ.N (S.Z δ (τ + S.a - 3)) := by
  rw [S.N_Lo h, AddSubgroup.map_map]
  refine .trans (congrArg (AddSubgroup.map · _) (AddMonoidHom.ext fun y => ?_)) (AddSubgroup.map_id _)
  exact (hom_hom _ _ y).trans ((hom_ext (fun i x => by simp [Flags.y₂, Res.map_map]) y).trans (hom_id y))

theorem Z_mono {τ' : ℝ} (h : ∀ i, 0 < δ i) (φ : W.Fibre I) (h0 : 0 ≤ τ) (le : τ ≤ τ') (hi : τ ≤ 100 * S.top) :
    φ.N (S.Z δ τ) ≤ φ.N (S.Z δ τ') := ((S.state_Z h φ τ).N_le_iff (S.state_Z h φ τ')).2 <| by
  simpa using S.mor_Z h φ (c := fun _ => 1) (b := 0) (τ' := τ') (.const _) h0 (by simpa) (by simpa)

theorem basic_le_Z {τ : ℕ} (φ : W.Fibre I) (h : S.flags.Near δ s) (le : τ ≤ 4 * S.top) :
    φ.N (S.flags.Zx s τ) ⊔ (φ.N (S.flags.Lo δ τ) ⊔ φ.N (S.flags.Un τ)).map (φ.hom S.flags.y₂) ≤ φ.N (S.flags.Z δ τ) := by
  have le : (τ : ℝ) ≤ 4 * S.top := by exact_mod_cast le
  have : (12 : ℝ) ≤ S.a := by exact_mod_cast S.twelve_le
  have := S.le_top
  have h0 := τ.cast_nonneg (α := ℝ)
  rw [AddSubgroup.map_sup]
  refine sup_le (((S.state_rescaledSpreadFlag h.pos' φ τ).N_le_iff (S.state_Z h.pos φ _)).2
    ((W.generic_finer φ).mor (S.generic_mor_average_shtuka h h0 (by linarith))))
    (sup_le ((S.map_Lo h.pos φ τ).le.trans (S.Z_mono h.pos φ (by linarith) (by linarith) (by linarith))) ?_)
  rintro _ ⟨_, mem, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (S.N_Un_eq_map φ τ).le mem
  have k := (Shtuka.Z_one (W := W) (m.small I) h.pos).zsmul (m := fun i => S.x i) ((zFacts W I m).low h.pos).toIsLattice
    (b := S.a) (by simpa using S.size_x.sizeLE)
  rw [hom_hom]
  refine (((S.state_β φ τ).smul (inv_nonneg.2 (rank_pos m).le)).mor_iff (S.state_Z h.pos φ (τ + S.a))).1
    ((W.generic_finer φ).mor (((S.mor_of_bdd k h0 (by simp) (by linarith)).smul _).of_eq (.of_forall fun i => ?_))) y hy
  rw [dir_rid]
  exact .trans (congrArg (Res.map (S.n i)) (LinearMap.ext_ring (by simp [one]))) (Res.map_comp _ _)

namespace Adic

theorem d_one (m : Motive) : m.d 1 = 1 := by simpa [m.d_d] using (m.d_mul (m.d 1) 1).symm

theorem d_pow (m : Motive) (x : m.O) (k : ℕ) : m.d (x ^ k) = m.d x ^ k := by
  induction k with
  | zero => simpa using d_one m
  | succ k ih => rw [pow_succ, m.d_mul, ih, pow_succ']

end Adic

theorem frob_mul {ω : W.Place} (hp : W.char ω = S.p) (d : W.frob ω ∈ m.V.G) (k : ℕ) :
    m.V.ρ (W.frob ω) ^ k * m.d (m.V.ρ (W.frob ω) ^ k) = (((S.p : ℤ) ^ k) ^ 2 : ℤ) ∧
    m.d (m.V.ρ (W.frob ω) ^ k) * m.V.ρ (W.frob ω) ^ k = (((S.p : ℤ) ^ k) ^ 2 : ℤ) := by
  have pr : (W.char ω).Prime := by rw [hp]; exact S.prime
  have nm : W.char ω ∉ m.V.S := by rw [hp]; exact S.notMem
  have a := m.frob (W.pri ω) (by rwa [W.underlyingPrime_p_eq_char]) (by rwa [W.underlyingPrime_p_eq_char]) ((m.V.place_mem pr nm).2 d)
  rw [m.V.place_eq pr nm d, W.underlyingPrime_p_eq_char, hp] at a
  have b : m.d (m.V.ρ (W.frob ω)) * m.V.ρ (W.frob ω) = (S.p : m.O) ^ 2 := (m.V.isUnit d).mul_left_cancel <| by
    rw [← mul_assoc, a]; exact ((Nat.cast_commute _ _).pow_left 2).eq
  have c : Commute (m.V.ρ (W.frob ω)) (m.d (m.V.ρ (W.frob ω))) := a.trans b.symm
  rw [Adic.d_pow, ← c.mul_pow, ← c.symm.mul_pow, a, b, and_self]
  push_cast
  exact pow_right_comm _ _ _

theorem adjoint_bdd {k : I → ℕ} {b : ℝ} (h : ∀ i, 0 < δ i) (hk : I.HasSize (fun i => (S.p : ℝ) ^ k i) b) :
    S.flags.At S.p fun ω => let Y := Shtuka.Z W (fun _ => m.V) δ
    (W.fibre I ω 0).Bdd Y Y (fun i => .mulLeft ℤ_[2] (m.d (m.V.ρ (W.frob (ω i)) ^ k i))) b ∧
    (W.fibre I ω 0).Bdd Y Y (fun i => .mulRight ℤ_[2] (m.d (m.V.ρ (W.frob (ω i)) ^ k i))) b := by
  have hV := m.small I
  have one : ∀ᶠ i in I.𝒰, 1 ≤ (S.p : ℝ) ^ k i := .of_forall fun _ => one_le_pow₀ (Nat.one_le_cast.2 S.prime.pos)
  have st := Shtuka.standard_self h
  filter_upwards [(HeightedPlaceSystem.HasShtukas.facts hV h (Shtuka.lowLattice_β W _ δ)).form m.tr (fun _ => S.p) k _ δ b S.good hk.moderate
    S.admissible (Index.HasSize.one.le hk one) (by
      simpa using Shtuka.smallOn_of_rpow (V := fun _ => m.V) (S.admissible.toLarge.mul_left one)
        (hk.sizeLE.mul_negligible S.admissible.negligible) zero_le_one (Adic.traces I m)) st.sizeLE,
    Shtuka.Z_tfae (W := W) hV h S.good st, Shtuka.HoldsAtPlacesOverPrimeSequence.goodPlace W S.good] with ω a t g d
  have l := (zFacts W I m).lattice δ h (g d).1
  have v := ((t (fun i => m.V.ρ (W.frob (ω i)) ^ k i) b).out 4 1).1 (Shtuka.covec_Z.2 (a d))
  have v := (((W.generic_finer _).bdd (Adic.dagger W m h)).vec v l l).mono (b := b) (by simp)
  exact ⟨(Adic.finer_zero ω δ).bdd (((t _ b).out 1 2).1 v), (Adic.finer_zero ω δ).bdd (((t _ b).out 1 3).1 v)⟩

theorem exists_between (h : S.flags.Near δ s) : ∃ k : I → ℕ, k ≤ S.j₀ ∧
    I.HasSize ((fun i => (S.p : ℝ) ^ k i * (s i / S.p ^ S.j₀ i)) / δ) 0 := by
  have p1 : (1 : ℝ) < S.p := Nat.one_lt_cast.2 S.prime.one_lt
  let y i := δ i / s i * S.p ^ S.j₀ i
  have ypos (i) : 0 < y i := by have := h.pos i; have := h.pos' i; positivity
  choose k lo hi using fun i => exists_nat_pow_near (x := max (y i) 1) (le_max_right _ _) p1
  have inv : I.Negligible fun i => (y i)⁻¹ := (h.ge.mul S.size_pow.inv.sizeLE).cast (fun i => by simp [y, mul_comm]) (by simp)
  refine ⟨fun i => min (k i) (S.j₀ i), fun _ => min_le_right _ _, ?_⟩
  suffices I.HasSize (fun i => (S.p : ℝ) ^ min (k i) (S.j₀ i) / y i) 0 from
    this.cast (fun i => by simp only [Pi.div_apply, y]; field_simp) rfl
  have up : I.Negligible fun i => (S.p : ℝ) ^ min (k i) (S.j₀ i) / y i :=
    ((Index.SizeLE.const 1).max inv).of_le <| .of_forall fun i => by
      have := ypos i
      rw [abs_of_pos (by positivity), ← one_div, ← div_self this.ne', max_div_div_right this.le, div_self this.ne']
      gcongr
      exact (pow_le_pow_right₀ p1.le (min_le_left _ _)).trans (lo i)
  refine (Index.Negligible.hasSize ((Index.SizeLE.const S.p).max h.le)
    (.of_forall fun _ => le_max_of_le_left p1.le)).inv₀.squeeze (.of_forall fun i => ?_) up
  have := ypos i
  rw [inv_le_comm₀ (lt_max_of_lt_left (by positivity)) (by positivity), inv_div]
  rcases min_choice (k i) (S.j₀ i) with e | e <;> rw [e]
  · exact le_max_of_le_left ((div_le_iff₀ (by positivity)).2 (((le_max_left _ _).trans (hi i).le).trans_eq (pow_succ' _ _)))
  · exact le_max_of_le_right (mul_div_cancel_right₀ _ (by positivity)).le

theorem basic_fill {τ : ℕ} (h : S.flags.Near δ s) (ge : 2 * S.a + 3 ≤ τ) (le : τ ≤ 3 * S.top) :
    S.flags.At S.p fun ω => ∀ Δ, let φ := W.fibre I ω Δ
    φ.N (S.flags.Z δ τ) ≤ φ.N (S.flags.Zx s τ) ⊔ (φ.N (S.flags.Lo δ τ)).map (φ.hom S.flags.y₂) := by
  have le' : (τ : ℝ) ≤ 3 * S.top := by exact_mod_cast le
  have ge : 2 * S.a + 3 ≤ (τ : ℝ) := by exact_mod_cast ge
  have a0 := S.a.cast_nonneg (α := ℝ)
  have := S.le_top
  obtain ⟨k, hk, near⟩ := S.exists_between h
  have p1 : (1 : ℝ) < S.p := Nat.one_lt_cast.2 S.prime.one_lt
  have pos₀ := S.scale_pos h.pos' S.j₀
  have pos (i) : 0 < (S.p : ℝ) ^ k i * (s i / S.p ^ S.j₀ i) := mul_pos (by positivity) (pos₀ i)
  obtain ⟨b, -, hb⟩ := (S.size_pow.moderate.of_le (m := fun i => (S.p : ℝ) ^ k i) (.of_forall fun i => by
    rw [abs_of_pos (by positivity)]; exact pow_le_pow_right₀ p1.le (hk i))).exists_hasSize (.of_forall fun _ => one_le_pow₀ p1.le)
  have hb' : I.HasSize (fun i => (S.p : ℝ) ^ (S.j₀ i - k i)) (S.a - b) :=
    (S.size_pow.div hb).cast (fun i => (pow_sub₀ _ (by positivity) (hk i)).symm) rfl
  filter_upwards [S.cross_zero h.pos' τ, S.adjoint_bdd pos hb, S.adjoint_bdd pos hb', Shtuka.HoldsAtPlacesOverPrimeSequence.goodPlace W S.good]
    with ω cr al ar g d Δ
  intro φ
  obtain ⟨g, hp⟩ := g d
  set δ' := fun i => (S.p : ℝ) ^ k i * (s i / S.p ^ S.j₀ i)
  let ψ := W.fibre I ω 0
  let Y := Shtuka.Z W (fun _ => m.V) δ'
  have l : ψ.IsLattice Y := (zFacts W I m).lattice 0 pos g
  have l₀ := (zFacts W I m).lattice 0 pos₀ g
  have sw := S.state_wide h.pos' ψ τ
  have sl := S.state_box l (τ + S.a - 3)
  have key : ψ.N (S.box Y (τ + S.a)) ≤ ψ.N (S.wide s τ) ⊔ ψ.N (S.box Y (τ + S.a - 3)) := by
    rw [S.N_box l (by linarith) (by linarith), S.N_box l (by linarith) (by linarith)]
    rintro _ ⟨y, mem, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := l.balls.divide (m := fun i => ((S.p : ℤ) ^ S.j₀ i) ^ 2) (a := 2 * S.a) (τ := τ - S.a)
      ((S.size_pow.pow 2).cast (by simp) (by simp)) (l.mem_of_le mem (by linarith))
    rw [map_add]
    refine add_mem (AddSubgroup.mem_sup_right ⟨y, l.mem_of_le hy (by linarith), rfl⟩) (AddSubgroup.mem_sup_left ?_)
    have bd := (S.shifts (Δ := 0) pos₀ g hp ((Index.SizeLE.zero 0).congr (.of_forall fun _ => by simp)) k).1.comp
      ((al d).1.comp (ar d).2 l l l) l l l₀
    convert ((S.state_box l₀ τ).mor_iff sw).1 (cr d) _ ((S.N_box l₀ (by linarith) (by linarith)).ge
      ⟨_, l₀.mem_of_le (bd.mem l l₀ hz) (by linarith), rfl⟩) using 1
    rw [smul_def, proj_act, proj_act, hom_hom]
    refine congrFun (congrArg _ (hom_congr ?_)) _
    filter_upwards [hp, d] with i hp d
    refine Res.hom_ext fun x => congrArg (Res.mk _ _) ?_
    have e : m.V.ρ (W.frob (ω i) ^ k i)⁻¹ * m.V.ρ (W.frob (ω i)) ^ S.j₀ i = m.V.ρ (W.frob (ω i)) ^ (S.j₀ i - k i) := by
      rw [← pow_mul_pow_sub _ (hk i), ← mul_assoc, ← m.V.map_pow d, m.V.inv_mul (pow_mem d _), one_mul]
    change (((S.p : ℤ) ^ S.j₀ i) ^ 2) • x = m.V.ρ _ * (_ * (x * _)) * m.V.ρ _ * _
    simp only [mul_assoc]
    rw [e, (S.frob_mul hp d _).2, m.V.map_pow d, ← mul_assoc, (S.frob_mul hp d _).1, ← Int.cast_comm _ x, ← mul_assoc,
      ← Int.cast_mul, ← mul_pow, pow_mul_pow_sub _ (hk i), zsmul_eq_mul]
  have dims := (S.state_box l _).def_N.dim_mono (sw.def_N.sup sl.def_N) key
  rw [S.dim_box_Z pos ψ (by linarith) (by linarith), sw.dim_sup sl] at dims
  have sx := S.state_rescaledSpreadFlag h.pos' φ τ
  have sz := S.state_Z pos φ (τ + S.a - 3)
  have sub := (sup_le_sup_left (AddSubgroup.map_mono le_sup_left) _).trans (S.basic_le_Z (τ := τ) φ h (by omega))
  refine ((sx.def_N.sup ((S.state_Lo h.pos φ τ).def_N.map _)).eq_of_dim_le (S.state_Z h.pos φ _).def_N sub ?_).ge
  rw [S.map_Lo h.pos, S.dim_Z h.pos φ (by linarith) (by linarith), S.N_Z_congr h.pos near, sx.dim_sup sz]
  refine le_trans ?_ ((Adic.finer_zero ω Δ).rk_le (sx.oplus sz) _)
  have e := (sw.oplus sl).rk_smul (inv_nonneg.2 (rank_pos m).le) fun i => (AddMonoidHom.id _).coprod (.id _)
  simp only [System.dil_oplus] at e
  exact ((le_inv_mul_iff₀ (rank_pos m)).2 dims).trans e.ge

end ShtukaTheory.Positive.Setting
