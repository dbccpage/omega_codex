import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RandomGrid
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Proportions.Cokernel
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Proportions.SubsystemRanks
import Gln.GaussianModel.RankTwo.Points.Skew.Main
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.StableKernels

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Shares
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid Component.JetRanks
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {A : F.Pt → F.K.Sub Unit} {σ b ε : ℝ}

theorem steady (h : F.Algebraic F.typicalPt A b) : F.gauss.Steady A := .of_near fun δ p =>
  let ⟨B, f, _, near⟩ := h 1 one_pos δ p; let ⟨S, c, o⟩ := f.on
  ⟨F.valueOf B, Far.steady_of_definable (ValuedLimit.IsLim.definable ⟨fun i z => onFar (F.p i) (B i) z.1 z.2, S, c, fun _ _ => o .., rfl⟩),
    (F.gauss.mono_ae (eventually_sup.1 near).2).trans (by simp)⟩

variable [F.Principal] [Countable F.I] (M : ℕ) [NeZero M] (P : F.Polys) {Λ : Levels W} (d : Disjoint P.low.sites Λ.sites) (n : ℕ) {r : ℕ} (c : ℕ) (y : Fin r) (κ : Type) [Finite κ]

variable (F) in
abbrev row [NeZero c] : F.Row F.typicalPt (Draw F) (Fin c) := .ofLaw (drawMean F) (fun ω i => rowBasis (ω.1.1 i) (ω.rows r y i))
  (fun ω a i => (F.point ω.1.1 (ω.rows r y) (ω.cols c a) i).2) fun a f _ => draw_point y a f

theorem law [NeZero c] (f) : ((row F c y).mean fun ω => F.index fun n => f (F.gaussPt ((row F c y).basis ω) n)) = F.gauss f :=
  draw_point y (0 : Fin c) fun z => F.index fun n => f (F.gaussPt (fun i => (z i).1) n)

variable (A ε) in
abbrev disc (ω : Draw F) := (drawn M P d n ε (fun i => -LocalRingAtPrime.dir (F.p i)) A r c ω).disc y

variable (A ε) in
def count (Y : F.K.Res.Sub Unit) (t : ℝ) : ℝ := drawMean F fun ω => P.low.res.count (Y.pow κ ⊔ red ((disc A ε M P d n c y ω).rel κ)) t

theorem isIdeal {γ : Type} [Fintype γ] (G : Disc (plane M P d) γ ε) (p : 0 < ε) (fit : Fintype.card γ * ε ≤ Nat.card κ) {x : γ → F.I → ℕ} {y : F.I → ℕ}
    (u : ∀ a, ∀ᶠ i in F.𝒰, IsUnit (x a i - y i : LocalRingAtPrime (F.p i))) (u' : Pairwise fun a b => ∀ᶠ i in F.𝒰, IsUnit (x a i - x b i : LocalRingAtPrime (F.p i)))
    (e : ∀ a (j : F.I × τ), G.π j * G.ζ a j = (-LocalRingAtPrime.dir (F.p j.1) * Ring.inverse (x a j.1 - y j.1 : LocalRingAtPrime (F.p j.1))))
    (o : ∀ a, On P.low.sitesᶜ (G.A a)) : P.low.res.IsIdeal (red (G.rel κ)) := by
  have v {x y : F.I → ℕ} (h : ∀ᶠ i in F.𝒰, IsUnit (x i - y i : LocalRingAtPrime (F.p i))) : ∀ᶠ i in F.𝒰, ¬((F.p i : ℕ) : ℤ) ∣ y i - x i := h.mono fun i u h =>
    (LocalRingAtPrime.isUnit_iff (p := F.p i) (a := (y i - x i : ℤ))).1 (by simpa using u.neg) (by rwa [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd])
  have ne {p x y : ℕ} (h : ¬(p : ℤ) ∣ y - x) : (y - x : Qbar) ≠ 0 := fun e => h (by simp [Nat.cast_injective (sub_eq_zero.1 e)])
  obtain ⟨z, eq⟩ : ∃ z : Integers.Orbits.Row γ P.low, ∀ a (j : F.I × τ), z.pt a j = intEmb (F.p j.1).gen / (intEmb auxMu * (y j.1 - x a j.1)) := by
    have g (i) : intEmb (F.p i).gen ≠ 0 := by simp [intEmb]
    refine ⟨P.rowOf (fun a i => intEmb (F.p i).gen / (F.q i : ℕ) * (intEmb auxMu * (y i - x a i))⁻¹)
      (fun a => mul_mem F.gen_div_mem (by simpa [Pi.mul_def] using mul_mem (F.inv_mem (n := fun i => y i - x a i) (v (u a))) (F.const_mem (intEmb auxMu)⁻¹))) fun a b e => ?_,
      fun _ j => (mul_assoc ..).symm.trans (congrArg (· * _) (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (F.q j.1).ne_zero)))⟩
    have := mul_mem (mul_mem (F.int_mem fun i => (y i - x a i) * (y i - x b i)) (F.inv_mem (n := fun i => x a i - x b i) (v (u' e.symm))))
      (mul_mem (F.const_mem (intEmb auxMu)) F.div_gen_mem)
    refine eventually_and.1 ?_
    filter_upwards [this, v (u a), v (u b), v (u' e.symm)] with i h a b e
    refine ⟨?_, by simpa [sub_eq_zero, g, show intEmb auxMu ≠ 0 by simp [intEmb]] using ne e⟩
    convert h using 1; simp only [Pi.inv_apply, Pi.sub_apply, mul_inv, ← mul_sub, inv_sub_inv (ne a) (ne b)]; simp [div_eq_mul_inv]; ring
  obtain ⟨D, h⟩ : ∃ D : γ →₀ ℝ, ∀ a, D a = ε := ⟨Finsupp.equivFunOnFinite.symm fun _ => ε, fun _ => rfl⟩
  rw [G.rel_eq z p h fun a => (along (u a)).mono fun j u => by rw [e, eq]; exact (toQbar_dir u).symm]
  exact z.isIdeal_red (fun _ => p.le.trans (h _).ge) (by simpa [Integers.Orbits.mass_eq_sum (subset_univ D.support), h] using fit) o

variable (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z))
include off

theorem ae_disc (p : 0 < ε) (fit : c * ε ≤ Nat.card κ) : ∀ᶠ ω in (drawMean F).ae, letI G := disc A ε M P d n c y ω; G.Good ∧ P.low.res.IsIdeal (red (G.rel κ)) ∧
    ∀ a, (F.explicit P.frame κ ε fun i => (F.point ω.1.1 (ω.rows r y) (ω.cols c a) i).2) ⊔ (G.A a).pow κ ≤ G.cond κ a := by
  filter_upwards [ae_good M P d n r c (π := fun i => -LocalRingAtPrime.dir (F.p i)) (.of_forall fun _ => .neg_left (LocalRingAtPrime.associated_dir _)) off p] with ω g
  have u {x y : F.I → ℕ} (h : (primes F).Apart (fun j => x j.1) fun j => y j.1) : ∀ᶠ i in F.𝒰, IsUnit (x i - y i : LocalRingAtPrime (F.p i)) :=
    (Integers.Orbits.eventually_along.1 h).mono fun _ h => h.exists.choose_spec
  have k (a) := u (x := ω.cols c a) (y := ω.rows r y) (g.cross y a)
  exact ⟨inferInstance, isIdeal M P d κ (disc A ε M P d n c y ω) p (by rwa [Fintype.card_fin]) k (fun a b e => u (g.columns e)) (fun _ _ => rfl)
    fun _ => On.mono (off _) (by simp), fun a => le_cond M P d (disc A ε M P d n c y ω) p.le (k a) (fun _ => rfl) (off _)⟩

variable [HasLim A] (h : F.Algebraic F.typicalPt A b) (rank : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) (pos : 0 < σ) (Y : F.K.Sub Unit)
omit off

variable (A) in
def Counts (t D : ℕ) (p : ℝ → Prop) : Prop := ∃ T : Set Site, T.Countable ∧ ∀ (P : F.Polys) (Λ : Levels W) (d : Disjoint P.low.sites Λ.sites),
  (∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) → Disjoint P.low.sites T → ∀ᶠ q : ℕ in atTop, ∀ (M) [NeZero M] (n r) (y : Fin r),
    p (count A (q : ℝ)⁻¹ M P d n (D * q) y (Fin (2 * D)) (red Y) t - t * (σ - F.gauss.share (fun z => red (A z)) (red Y)))

theorem mass {q : ℕ} (p : 0 < q) (D : ℕ) : (D * q : ℕ) * (q : ℝ)⁻¹ = D := by push_cast; field_simp

include h rank pos

theorem counts_le {t D : ℕ} (l : t < D) : Counts (σ := σ) A Y t D (· ≤ b + σ) := by
  refine (cokernel_le h rank Y D t.cast_nonneg pos).imp fun T => .imp_right fun h P Λ d off dis => ?_
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (h P.frame (P.sites_frame ▸ dis)), eventually_gt_atTop 0] with q h p M _ n r y
  have : NeZero (D * q) := .of_pos (Nat.mul_pos (by omega) p)
  rw [sub_le_iff_le_add', ← add_assoc]
  refine le_trans ((drawMean F).mono_ae ((ae_disc M P d n (D * q) y (Fin (2 * D)) off (ε := (q : ℝ)⁻¹) (by positivity) (by rw [mass p]; simp [two_mul])).mono fun ω g => ?_)
    (by unfold Acts.count; fun_prop)) (h (Fin (2 * D)) (row F (D * q) y) (law _ y) (by simpa using (mass p D).le) (by simp [two_mul, l.le]))
  rw [Acts.count, ← red_deep t.cast_nonneg, sup_comm (Lin.Sub.pow ..), sup_assoc, sup_comm (Lin.Sub.pow ..)]
  refine excess_mono₃ le_rfl (sup_le_sup (red.mono (inf_mono_fun fun a _ => g.2.2 a)) (sup_le_sup_right (red.mono ?_) _))
  simpa [Acts.deep, Acts.cut_eq] using explicit_le (κ := Fin (2 * D)) P (zero_mem _) t.cast_nonneg

theorem le_counts {t D : ℕ} (l : t < D) : Counts (σ := σ) A Y t D (-(b + 3 * σ) ≤ ·) := by
  obtain _ | j := t
  · exact ⟨∅, by simp, fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ => by simp [count]; linarith [h.nonneg]⟩
  have z : 0 ≤ F.gauss.share (fun z => red (A z)) (red Y) := F.gauss.const_le fun _ => exc_nonneg ..
  obtain ⟨θ, small, hθ, one⟩ := ((((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const (j : ℝ))).mul (F.gauss.steady_iff.1 (steady h) Y)).eventually_le_const
    (lt_add_of_pos_right _ pos)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨T, cT, e, he, bound⟩ := h.bezout (θ + j) (by positivity) D (θ * σ) (by positivity) θ hθ.le (lat Y) (lat_le_ball _) (ball θ) (by gcongr)
    (by grw [lat_le_ball]; simp)
  refine ⟨T, cT, fun P Λ d off dis => ?_⟩
  filter_upwards [(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const he, eventually_gt_atTop 0] with q thin p M _ n r y
  have : NeZero (D * q) := .of_pos (Nat.mul_pos (by omega) p)
  have big : (j : ℝ) + 2 ≤ Nat.card (Fin (2 * D)) := by rw [Nat.card_fin]; norm_cast; omega
  replace bound := bound P.frame (P.sites_frame ▸ dis) (Fin (2 * D)) (by rw [Width.scale_N]; linarith) (q : ℝ)⁻¹ (by positivity) (by simpa) (row F (D * q) y)
    (by simpa using (mass p D).le)
  let f (ω) := len ((lat Y).pow (Fin (2 * D))) (ball θ ⊔ (row F (D * q) y).van P.frame _ (q : ℝ)⁻¹ A (θ + j) ω)
  have bf : Bdd f := .of_le (fun _ => len_nonneg ..) (fun _ => len_mono_right _ le_sup_left within_of_full)
  have eq (X) : len (lat Y) (ball θ ⊔ sub X) = θ * excMod θ Y X := by rw [excMod, sup_comm, mul_div_cancel₀ _ hθ.ne']
  simp only [Width.scale_N, one_mul, ball_pow, eq] at bound
  have bg := bdd_excMod θ (fun _ => Y) fun x : Draw F × _ => A (F.gaussPt ((row F (D * q) y).basis x.1) x.2)
  have bf' : Bdd fun x : Draw F × (F.I → ℕ) => f x.1 := bf.imp fun _ h _ => h _
  replace bound := (((row F (D * q) y).mean.prod F.index).mono fun x => le_posPart (f x.1 - (θ + j) * (θ * excMod θ Y (A (F.gaussPt ((row F (D * q) y).basis x.1) x.2))))).trans bound
  rw [Weight.map_sub _, Weight.const_mul, Weight.const_mul, Weight.prod_apply, Weight.prod_apply, law _ y fun z => excMod θ Y (A z)] at bound
  have low : (drawMean F fun _ => j * θ * σ) ≤ drawMean F fun ω =>
      θ * P.low.res.count ((red Y).pow (Fin (2 * D)) ⊔ red ((disc A (q : ℝ)⁻¹ M P d n (D * q) y ω).rel _)) (j + 1 : ℕ) + f ω := by
    refine (drawMean F).mono_ae ?_ (by fun_prop) (by unfold Acts.count; fun_prop)
    filter_upwards [ae_disc M P d n (D * q) y (Fin (2 * D)) off (ε := (q : ℝ)⁻¹) (by positivity) (by rw [mass p]; simp [two_mul]), ae_points r (D * q) rank] with ω ⟨g, _, le⟩ rank
    have := le_count (κ := Fin (2 * D)) (k := j * q) (disc A (q : ℝ)⁻¹ M P d n (D * q) y ω) (rank y) Y (by rw [Fintype.card_fin]; gcongr; omega) hθ (j + 1).cast_nonneg
    simp only [mass p, plane_unit, mul_one] at this
    exact (this (by push_cast; linarith) (by linarith)).trans (add_le_add_right (len_mono_right _
      (sup_le_sup_left (inf_mono_fun fun a _ => sup_le_sup_left (sub_le_sub_iff_le.2 (le a)) _) _) within_of_full) _)
  rw [Weight.map_add, Weight.const_mul (c := θ), ← count] at low
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul, show (row F (D * q) y).mean = drawMean F from rfl, id] at low bound small
  refine le_of_mul_le_mul_left ?_ hθ; push_cast at low ⊢
  linear_combination low + bound + θ * (small + z)

end RankTwoForms.Congruence.Fibre.Lines.Shares
