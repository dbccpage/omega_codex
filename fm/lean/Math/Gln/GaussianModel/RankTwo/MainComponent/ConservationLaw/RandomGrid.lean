import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.MeanConservation
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.ChangeOfBasis
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.FarLegs
import Gln.GaussianModel.RankTwo.Points.Grid.ColumnBound
import Gln.GaussianModel.RankTwo.Points.Rows.Torsion
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points Points.Grid
open GaussianFoundations.Motives (Qbar)

theorem toQbar_inverse {p} {x : LocalRingAtPrime p} (u : IsUnit x) : LocalRingAtPrime.toQbar p (Ring.inverse x) = (LocalRingAtPrime.toQbar p x)⁻¹ := by obtain ⟨x, rfl⟩ := u; simp

theorem toQbar_dir {p} {x y : ℕ} (u : IsUnit (x - y : LocalRingAtPrime p)) : LocalRingAtPrime.toQbar p (-LocalRingAtPrime.dir p * Ring.inverse (x - y : LocalRingAtPrime p)) = intEmb p.gen / (intEmb auxMu * (y - x)) := by
  rw [map_mul, toQbar_inverse u, ← div_div, ← neg_sub (x : Qbar), div_neg]; simp [div_eq_mul_inv]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Countable F.I] (M : ℕ) [NeZero M] (P : F.Polys) {Λ : Levels W}
  (d : Disjoint P.low.sites Λ.sites) (n : ℕ) (ε : ℝ) (π : ∀ i, LocalRingAtPrime (F.p i)) (A : F.Pt → F.K.Sub Unit) {r c : ℕ} {κ : Type} [Finite κ] {σ b t : ℝ}

def mesh (l : F.I → Lattices.Lat) (y : Fin r → F.I → ℕ) (x : Fin c → F.I → ℕ) : Mesh (plane M P d) (Fin r) (Fin c) n ε :=
  ⟨(π ·.1), fun r j => y r j.1, fun c j => x c j.1, fun r c => A (F.point l (y r) (x c))⟩

variable (r c) in
abbrev drawn (ω : Draw F) := mesh M P d n ε π A ω.1.1 (ω.rows r) (ω.cols c)

theorem rank_drawn {r'} (l : r ≤ r') (μ : Type) [Finite μ] (i w ω) :
    (drawn M P d n ε π A r c ω).rank μ ((drawn M P d n ε π A r c ω).window κ μ i) w univ =
      (drawn M P d n ε π A r' c ω).rank μ ((drawn M P d n ε π A r' c ω).window κ μ i) w (univ.map (Fin.castLEEmb l)) :=
  Mesh.rank_map _ _ _ rfl

theorem count_drawn {φ : F.K.Map Unit Unit} (b : Function.Bijective φ) (o : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) (ω x) :
    ((drawn M P d n ε π (φ.preimage <| A ·) r c ω).disc x).count κ (φ.submodulePreimage (ball 0)) t = ((drawn M P d n ε π A r c ω).disc x).count κ (ball 0) t :=
  .trans (congrArg (Disc.count κ · _ t) rfl) (((drawn M P d n ε π A r c ω).disc x).count_preact b o (ball 0))

theorem draw_apply (f : _ → _ → _ → ℝ) : (drawMean F fun ω => f ω.1.1 (ω.rows r) (ω.cols c)) = F.lattice fun l => F.slope.pow r fun y => F.slope.pow c (f l y) := by
  simp only [← F.slope.sequence_apply]; unfold Draw.rows Draw.cols; simp [drawMean]

theorem draw_point (y : Fin r) (x : Fin c) (f) : (drawMean F fun ω => f (F.point ω.1.1 (ω.rows r y) (ω.cols c x))) = F.w f := by
  rw [draw_apply fun l a b => f (F.point l (a y) (b x)), F.w_apply]; congr 1 with l
  simp only [fun y => F.slope.pow_eval (fun x => f (F.point l y x)) x]; exact F.slope.pow_eval (fun y => F.slope fun x => f (F.point l y x)) y

variable (r c) in
theorem ae_points {p : F.Pt → Prop} (h : ∀ᶠ z in F.typicalPt, p z) : ∀ᶠ ω in (drawMean F).ae, ∀ y x, p (F.point ω.1.1 (ω.rows r y) (ω.cols c x)) :=
  eventually_all.2 fun y => eventually_all.2 fun x => (draw_point y x ({z | p z}ᶜ.indicator fun _ => 1)).trans_le (h.filter_mono le_sup_left : ∀ᶠ z in F.w.ae, p z)

theorem along {p : F.I → Prop} (h : ∀ᶠ i in F.𝒰, p i) : ∀ᶠ j : F.I × τ in F.scale.𝒰, p j.1 := Integers.Orbits.eventually_along.2 (h.mono fun _ h => .of_forall fun _ => h)

variable {ε π A} (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ)) (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z))

include prime off in
variable (r c) in
theorem ae_good (pos : 0 < ε) : ∀ᶠ ω in (drawMean F).ae, (drawn M P d n ε π A r c ω).Good := (Grid.ae_good F (r + c)).mono fun ω h =>
  have u {x y : F.I → ℕ} (h : ∀ᶠ i in F.𝒰, (x i : ZMod (F.p i)) ≠ y i) : (primes F).Apart (fun j => x j.1) fun j => y j.1 :=
    (along h).mono fun j h => by simpa using LocalRingAtPrime.isUnit_int (p := F.p j.1) (m := x j.1 - y j.1) (by simpa [sub_eq_zero] using h)
  ⟨pos, along prime, fun a b e => u (@h (.inl (a.castAdd c)) (.inl (b.castAdd c)) (by simpa)), fun a b e => u (@h (.inr ⟨a, by omega⟩) (.inr ⟨b, by omega⟩) (by grind)),
    fun a b => u (@h (.inr ⟨b, by omega⟩) (.inl (a.castAdd c)) (by simp)), fun _ _ => off _⟩

variable [F.Principal]

theorem powerSeqs_of_mem {z} (h : z ∈ F.integralSequences) : (fun j : F.scale => C (z j.1)) ∈ Integers.Orbits.powerSeqs F.Integral := fun _ s => by
  simpa using Planes.IsPoly.const (F.integral_pow h s)

theorem explicit_le {z} (h : z ∈ F.integralSequences) (p : 0 ≤ ε) : F.explicit P.frame κ ε z ≤ (P.low.rem κ fun j => (X - C (z j.1)) ^ F.low.len ε j).ker := by
  have e {K : Lin} (f : K.Map κ κ) : f.ker = f.graph.comap .inl := relPreimage_bot _
  rw [e, Acts.rem, P.isLimit_low.oper (Integers.Orbits.isMonic_pow (powerSeqs_of_mem h) (F.low.ratio_len p)).rem]
  refine F.limit.point.toLax.le_comap ?_
  rw [← ultralimit_comap, ultralimit_le_iff]; refine tendsto_const_nhds.congr fun i => (excess_eq_zero₂.2 (le_of_eq ?_)).symm
  simpa [← e, Acts.kernel, Acts.multiples, Acts.polys_eq_top] using! P.frame.kernel_eq (κ := κ) (v := Nat.card κ) (Powers.adm (z i)) p

theorem le_cond {γ : Type} [Fintype γ] (G : Disc (plane M P d) γ ε) (p : 0 ≤ ε) {a} {x y : F.I → ℕ} (u : ∀ᶠ i in F.𝒰, IsUnit (x i - y i : LocalRingAtPrime (F.p i)))
    (e : ∀ j : F.I × τ, G.π j * G.ζ a j = (-LocalRingAtPrime.dir (F.p j.1) * Ring.inverse (x j.1 - y j.1 : LocalRingAtPrime (F.p j.1)))) (o : On (P.low.sites ∪ Λ.sites)ᶜ (G.A a)) :
    (F.explicit P.frame κ ε fun i => intEmb (F.p i).gen / (intEmb auxMu * (y i - x i))) ⊔ (G.A a).pow κ ≤ G.cond κ a := by
  have int : (fun i => intEmb (F.p i).gen / (intEmb auxMu * (y i - x i))) ∈ F.integralSequences := u.mono fun i u => by
    obtain ⟨_, l, e⟩ := LocalRingAtPrime.exists_toQbar (-LocalRingAtPrime.dir (F.p i) * Ring.inverse (x i - y i : LocalRingAtPrime (F.p i)))
    have := Rows.powers_emb (W := W) l; rw [← e, toQbar_dir u] at this
    exact fun _ s => (this s).mono_on (fun _ h => by
      rw [power_eq]; exact mul_ne_zero (div_pos (mul_pos one_pos (log_prime_pos _)) (Nat.cast_pos.2 classDeg_pos)).ne' h) fun _ _ => le_rfl
  rw [G.cond_eq_cond p (powerSeqs_of_mem int) ((along u).mono fun j u => by rw [e]; exact (toQbar_dir u).symm)]
  exact sup_le ((explicit_le P int p).trans (Lin.Map.preimage_mono _ bot_le)) fun _ k => Lin.Map.mem_preimage.2 <|
    P.low.oper_mem (Integers.Orbits.isMonic_pow (powerSeqs_of_mem int) (F.low.ratio_len p)).rem (P.low.stable (by sites)) k

include prime off in
theorem eventually_count' [HasLim A] (h : F.Algebraic F.typicalPt A b) (rank : ∀ᶠ z in F.typicalPt, 1 - σ ≤ rk (A z)) (D : ℝ) (z : 0 ≤ t) {η} (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0,
    ∀ (M) [NeZero M] (n r) (c : ℕ) [NeZero c] (κ : Type) [Finite κ] x, c * ε ≤ D → D + t ≤ Nat.card κ →
      (drawMean F fun ω => ((drawn M P d n ε π A r c ω).disc x).count κ (ball 0) t) ≤ σ * t + b + η := by
  obtain ⟨T, cT, e, pos, h⟩ := h.torsion_le rank D z p
  obtain ⟨S, cS, -, o⟩ := exists_common_sites ⊤ A
  obtain ⟨g, fix, away⟩ := exists_perm_disjoint (cS.mono (Set.sdiff_subset (t := P.low.sites))) P.low.countable (cT.mono Set.sdiff_subset) Set.disjoint_sdiff_left
  replace away : Disjoint (g '' P.low.sites) T := by rw [Set.disjoint_left] at away ⊢; have := g.injective; grind
  have fixed (z : _) : perm g (A z) = A z := On.fixed (S := S \ P.low.sites) (by sites) fix
  filter_upwards [Ioc_mem_nhdsGT pos] with ε m M _ n r c _ κ _ x mass fit
  have := h (P.frame.move g) (by simp) (by simpa [P.sites_frame]) κ ε m.1 (by simpa using m.2)
    (.ofLaw (drawMean F) (fun ω i => rowBasis (ω.1.1 i) (ω.rows r x i)) (fun ω a i => (F.point ω.1.1 (ω.rows r x) (ω.cols c a) i).2)
      fun a f _ => draw_point x a f) (by simpa) (by simp only [Width.scale_N, Fintype.card_fin]; linarith)
  simp only [Width.scale_N, one_mul, div_one] at this
  refine le_trans ((drawMean F).mono_ae ((ae_good M P d n r c prime off m.1).mono fun ω good => ?_)) this
  have ex (ε z) : F.explicit (P.frame.move g) κ ε z = perm g (F.explicit P.frame κ ε z) := by
    rw [Far.explicit, Far.explicit, ← F.limit.lim_perm]; simp only [Acts.jet, Acts.oper, Frame.op_move, Hom.map_preimage, Lax.map_bot]
  rw [← Disc.count_eq (E := plane M P d) _ (π := fun j : F.I × τ => -LocalRingAtPrime.dir (F.p j.1)) (.of_forall fun _ => (LocalRingAtPrime.associated_dir _).neg_left), Disc.count_ball _ z, Acts.count, ← red_deep z, ← (perm g).excess_hom_eq]
  simp only [ex, Hom.map_sup, Lax.map_top, ← red.map_perm]; gcongr; swap
  · simpa [Acts.deep, Acts.cut_eq] using explicit_le (κ := κ) P (zero_mem _) z
  rw [Disc.rel, Hom.map_finsetInf]; refine Finset.inf_mono_fun fun a _ => ?_
  rw [← fixed, ← Lax.map_pow, ← Hom.map_sup]; apply Lax.mono
  have u : ∀ᶠ i in F.𝒰, IsUnit (ω.cols c a i - ω.rows r x i : LocalRingAtPrime (F.p i)) := (Integers.Orbits.eventually_along.1 (good.cross x a)).mono fun _ h => h.exists.choose_spec
  exact le_cond M P d (a := a) { (drawn M P d n ε π A r c ω).disc x with π := fun j : F.I × τ => -LocalRingAtPrime.dir (F.p j.1) } m.1.le u (fun _ => rfl) (off _)

include prime off in
theorem eventually_count [HasLim A] (h : F.Algebraic F.typicalPt A b) (rank : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) (D : ℝ) (z : 0 ≤ t) {η} (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0,
    ∀ (M) [NeZero M] (n r) (c : ℕ) [NeZero c] (κ : Type) [Finite κ] x, c * ε ≤ D → D + t ≤ Nat.card κ →
      (drawMean F fun ω => ((drawn M P d n ε π A r c ω).disc x).count κ (ball 0) t) ≤ σ * t + b + η :=
  eventually_count' P d prime off h (rank.mono fun _ => ge_of_eq) D z p

include prime off in
theorem count_of_tendsto [HasLim A] (h : F.Algebraic F.typicalPt A b) (rank : Tendsto (rk <| A ·) F.typicalPt (𝓝 (1 - σ)))
    (D : ℝ) (z : 0 ≤ t) {η} (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0,
    ∀ (M) [NeZero M] (n r) (c : ℕ) [NeZero c] (κ : Type) [Finite κ] x, c * ε ≤ D → D + t ≤ Nat.card κ →
      (drawMean F fun ω => ((drawn M P d n ε π A r c ω).disc x).count κ (ball 0) t) ≤ σ * t + b + η := by
  have q : 0 < η / (t + 1) := by positivity
  rw [show σ * t + b + η = (σ + η / (t + 1)) * t + b + η / (t + 1) by field_simp; ring]
  exact eventually_count' P d prime off h (rank.eventually_const_le (by linarith)) D z q

variable (Λ A) in
def ColumnBound (N : F.K.Sub Unit) (σ a : ℝ) : Prop := ∀ Θ ≥ 0, ∀ η > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop,
  (F.lattice fun l => F.slope.pow n fun y => F.slope (columnLen F Λ M A N Θ 1 (steps Θ 1) l y)) ≤ σ * ((Θ + 1) ^ 2 / 2 + a * (Θ + 1)) + η

theorem columnLen_le {ε' θ Θ : ℝ} {φ : F.K.Map Unit Unit} (b : Function.Bijective φ) (o : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) 
    [Avoids (plane M P d).all (φ.submodulePreimage (ball 0))] [Bounded (φ.submodulePreimage (ball 0))] [Full (φ.submodulePreimage (ball 0))]
    (l y) (x : Fin c → _) [g : (mesh M P d n ε π (φ.preimage <| A ·) l y x).Good] (a) (wide : M / n + ε < ε') (fit : ε' ≤ Nat.card κ) (p : 0 ≤ Θ) (le : θ + 2 * ε' ≤ Θ)
    (lt : Θ < M) : M * (mesh M P d n ε π (φ.preimage <| A ·) l y x).columnLen κ univ (φ.submodulePreimage (ball 0)) θ a ≤ ε' * columnLen F Λ M (n := n) A ⊤ Θ 1 (steps Θ 1) l y (x a) := by
  grw [Mesh.columnLen, Mesh.len_column_le (mesh M P d n ε π (φ.preimage <| A ·) l y x) (φ.submodulePreimage (ball 0)) univ a (by simpa using wide) fit (fun _ => ⟨_, rfl⟩) p one_pos (by simpa) lt, columnLen, mul_left_comm]; apply le_of_eq; congr 2
  have stable {X} (h : On Λ.sites X) : X ≤ φ.preimage X := fun _ m => Lin.Map.mem_preimage.2 (mem_of_rk_tens (Tensor.rk_tens o (by sites)) m)
  have s : Lies Λ.sites ((plane M P d).stairs Θ 1) := by have : ∀ v, On Λ.sites _ := (plane M P d).fst.on_polys; unfold Plane.stairs; sites
  have i : Bounded ((plane M P d).stairs Θ 1) := sup_induction ⟨0, by simp⟩ (fun _ _ _ _ => inferInstance) fun _ _ => inferInstance
  have e : φ.act ((plane M P d).stairs Θ 1 * φ.submodulePreimage (ball 0)) = (plane M P d).stairs Θ 1 := by
    have := lies (plane M P d).all (φ.submodulePreimage (ball 0)); rw [plane_all] at this
    have k := smul_relImage (I := (plane M P d).stairs Θ 1) (Y := φ.submodulePreimage (ball 0)) (R := φ.graph)
    simp only [← act_eq_relImage, act_preact b.2, ← mul_eq_smul, mul_ball_eq, twist_zero, pow_unit] at k
    refine (k.trans (inf_of_le_left (span_le_iff.1 ?_))).symm
    rw [span_act, span_mul, Lin.Map.image_le_iff]; exact inf_le_of_left_le (stable (Lies.span s))
  have k : (mesh M P d n ε π (φ.preimage <| A ·) l y x).column (φ.submodulePreimage (ball 0)) Θ (fun r j => (LocalRingAtPrime.muInv _).1 * (mesh M P d n ε π (φ.preimage <| A ·) l y x).ζ r a j) univ a =
      φ.submodulePreimage (univ.inf fun r => ball Θ ⊔ sub (Grid.zeros F Λ (fun i => F.p i * M) (fun i => (intEmb auxMu * (x a i - y r i : Qbar))⁻¹) n ⊔ A (F.point l (y r) (x a)))) := by
    rw [preact_finsetInf]; refine inf_congr rfl fun r _ => ?_
    simp only [Hom.map_sup, preact_sup b.2, ← preact_twist, twist_ball, add_zero, preact_sub]; congr 3
    refine (plane_zeros M P d (fun i => (LocalRingAtPrime.muInv _).1 * Ring.inverse (x a i - y r i : LocalRingAtPrime (F.p i))) n).trans ((zeros_congr (c' := fun i => (intEmb auxMu * (x a i - y r i : Qbar))⁻¹)
      ((Integers.Orbits.eventually_along.1 (g.cross r a)).mono fun i h => ?_)).trans
      (eq_of_le_of_rk_le (stable (on_zeros F Λ _ _ _)) ?_))
    · rw [map_mul, toQbar_inverse (x := (x a i - y r i : LocalRingAtPrime (F.p i))) h.exists.choose_spec, mul_inv]; simp
    · exact (rk_preimage b _).le
  rw [k, len_preact ((Within.submodulePreimage_mono (by rw [e]; exact within_of_full) φ).mono (act_le_iff.1 le_rfl) le_rfl), e, lat_top,
    inf_of_le_left (Finset.sup_le fun t m => (twist_le _ (nonneg_of_mem_steps one_pos t m)).trans (lat_le_ball _))]
  congr 1; exact sup_congr rfl fun t m => by rw [plane_polys _ _ _ (by have := nonneg_of_mem_steps one_pos t m; positivity)]

end RankTwoForms.Component.JetRanks
