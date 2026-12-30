import Gln.GaussianModel.RankTwo.Points.Rows.Torsion
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.Points.Rows.SheetTransfer
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Fibre
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Shares
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Lin.Sub Points Points.Rows Finset Lattices
open GaussianFoundations.Motives (Qbar on_redAt)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {κ α : Type} [Finite κ] {θ t d ε σ η : ℝ}

theorem le_bound {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {D : Depth W} {A : G → Qbar → L.Sub Unit} {s : Finset α} {Y φ c}
    (h : D.IsBound Φ A ⊤ Y ε (t + θ) #s φ) (y : On Φ.sitesᶜ Y) (a : ∀ B z, On Φ.sitesᶜ (A B z)) (e : 0 ≤ ε) (ht : 0 ≤ t) (o : 0 ≤ θ) (inv : Invariant A)
    (deep : D.Θ ≤ θ * Q.scale) (g : G) (l : #s * ε + t ≤ Nat.card κ) (row : ∀ j, OnRow D.p (c j)) :
    exc ⊤ (D.red (zeros κ Φ.toActs ε s c fun j => onFar D.p A g (c j)) ⊔ Y.pow κ ⊔ D.red (Φ.jet κ 0 t).ker) ≤ φ (farLine D.p g, g) := by
  classical
  have le : t ≤ #s * ε + t := le_add_of_nonneg_left (by positivity)
  rw [show D.red (Φ.jet κ 0 t).ker = ((D.acts Φ).jet κ 0 t).ker from Φ.redAt_ker_jet _ _ _ .zero ht (le.trans l)]
  obtain k | ⟨N, j, B, γ, γ', big, ⟨pg, pg', one, moves⟩, k⟩ := h.reduced inv g
  · exact (excess_le_of_ker_le (𝒜 := D.acts Φ) .zero ht (le_sup_of_le_right fun x m => by simp_all [Acts.jet_eq_rem _ .zero ht])).trans (by linarith)
  choose w r rel eq using fun j => moves _ (row j)
  obtain ⟨u, hu, centre, -⟩ := moves 0 (.zero _)
  have pw (i) := (D.inDisc (Φ := Φ) (r i) o deep j).1
  have disc := D.inDisc (Φ := Φ) hu o deep j
  have big : #s * ε + t ≤ Nat.card (Fin N) := by linarith
  obtain ⟨m, q, d₁, d₂⟩ : ∃ m, IsMonic (IntegralAtPrime W D.p) Q m (#s * ε + t) ∧ (∀ k ∈ s, ∀ i, Q.root (w k + j) ε i ∣ m i) ∧ ∀ i, Q.root (u + j) t i ∣ m i :=
    ⟨_, by simpa using! (IsMonic.equation (Q := Q) (s := s) (fun i _ => pw i) fun _ _ => e).mul (.root disc.1 ht),
      fun k n i => (dvd_prod_of_mem (fun k => Q.root (w k + j) ε i) n).mul_right _, fun _ => dvd_mul_left ..⟩
  have q' := q.mono (R' := Adm) fun _ h => h.adm
  refine (excess_le_of_le_sup₂ fun y _ => Lin.Sub.mem_sup.2 ⟨_, exists_carry q pg one big l pg' (Class.top _)
    ((D.acts Φ).polys_mono le ((D.acts Φ).jet_mem_polys .zero t y)) (by simp), _, le_sup_right (α := D.lin.Sub κ) ?_, add_sub_cancel ..⟩).trans
    ((excess_image₄ ..).trans_le ((excess_mono₃ le_rfl (sup_le ?_ (sup_le ?_ ?_))).trans (k (s.image (w · + j)) card_image_le)))
  · simp [Acts.cut_cut]
  · exact fun x n => Lin.Map.mem_preimage.2 (le_sup_of_le_left (α := D.lin.Sub κ) le_sup_right (carry_mem q pg (D.stable Φ y) n))
  · refine fun x n => Lin.Map.mem_preimage.2 (le_sup_right (α := D.lin.Sub κ) ?_)
    have := (mem_zeros _).1 (ker_rem_le (s := {()}) (A := fun _ => ⊥) (.nat j) ht o (fun _ _ => disc) n) () (by simp)
    rw [← jet_rem_of_dvd q disc.1 ht d₂] at this
    simpa using jet_carry_mem q pg one big l .zero disc.1 (centre.symm.trans (mul_comm ..)) ht (Class.bot _) this
  have red : Reduction.Reduces D.red (carry (Fin N) κ Φ.toActs m (#s * ε + t) γ) (carry (Fin N) κ (D.acts Φ) m (#s * ε + t) γ) := by
    rw [funext carry_apply, funext (carry_apply (𝒜 := D.acts Φ))]
    exact (Φ.reducesAt_oper _ _ _ .id).comp ((Φ.reducesAt_oper _ _ _ (.moebius pg (Q.short_len _))).comp (Φ.reducesAt_oper _ _ _ q.rem))
  refine fun x n => Lin.Map.mem_preimage.2 (le_sup_of_le_left (α := D.lin.Sub κ) le_sup_left (red.mapsTo (fun x n => (mem_zeros _).2 fun i v => ?_) x n))
  refine jet_carry_mem q' (by simp) one big l (.adm _) (.adm _) ((rel i).symm.trans (mul_comm ..)) e (Φ.stable (a ..)) ?_
  rw [jet_rem_of_dvd q' (.adm _) e (d₁ i v), show A _ _ = _ from eq i]
  exact Lin.Map.mem_preimage.1 (mem_finsetInf.1 n _ (mem_image_of_mem _ v))

open ValuedField

theorem exists_depth (Y : F.I → L.Sub Unit) [HasLim Y] (V : F.I → G × Qbar → L.Sub Unit) (h : ∀ z : F.Pt, HasLim fun i => V i (z i)) :
    ∃ D : F.I → Depth W, (∀ᶠ i in F.𝒰, (D i).p = F.p i ∧ (D i).v = F.v i) ∧ (∀ {θ}, 0 < θ → ∀ᶠ i in F.𝒰, (D i).Θ ≤ θ) ∧
      F.gauss.share (fun z => red (F.limit.lim fun i => V i (z i))) (red (F.limit.lim Y)) ≤
        F.gauss fun z => ultrafilterLimitMean F.𝒰 fun i => exc ((D i).red (Y i)) ((D i).red (V i (z i))) := by
  obtain ⟨μ, l⟩ : ∃ μ, Weight.IsLimit F.𝒰 μ F.gauss := ⟨_, F.isLimit_w.map₂ (Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i))
    fun i z k => gaussAt (F.p i) z.1 k⟩
  obtain ⟨θ, pos, t, le⟩ := exists_slow_pos fun θ (p : 0 < θ) => (l.tendsto (f := fun i z => (testAt (power W (F.p i) 1) (F.v i)).exc θ (Y i) (V i z))
    (fun z => F.limit.tendsto_excMod (X := Y) (Y := fun i => V i (z i)) p) (bdd_excMod θ _ _)).eventually_const_le
      ((sub_lt_self _ p).trans_le (F.gauss.share_red_le_excMod θ _ _))
  obtain ⟨D, eq⟩ := Eventually.choice (r := fun i (D : Depth W) => D.p = F.p i ∧ D.v = F.v i ∧ D.Θ = θ i)
    (F.eventually_lies.mono fun i h => ⟨⟨_, _, _, h, pos i⟩, rfl, rfl, rfl⟩)
  have b (i z) : |exc ((D i).red (Y i)) ((D i).red (V i z))| ≤ 1 := by grw [abs_of_nonneg (exc_nonneg ..), excess_le_rk₂, rk_mono le_top]; simp
  refine ⟨D, eq.mono fun _ h => ⟨h.1, h.2.1⟩, (t.congr' (eq.mono fun _ h => h.2.2.symm)).eventually_le_const, (sub_zero _).ge.trans <|
    le_of_tendsto_of_tendsto (t.const_sub _) (l.tendsto (f := fun i z => exc ((D i).red (Y i)) ((D i).red (V i z)))
      (fun z => tendsto_ultrafilterLimitMean _ _ ⟨1, fun _ => b ..⟩) ⟨1, fun _ => Weight.abs_le_const _ fun _ => b ..⟩) ?_⟩
  filter_upwards [le, eq] with i le eq
  simpa only [← eq.1, ← eq.2.1, ← eq.2.2, testAt_excess_eq_excess_redAt power_one_nonneg (D i).lies (D i).pos] using le

theorem excess_top_sup_eq_card_sub {L : Lin} [Ranked L] (X Y : L.Sub κ) : exc ⊤ (X ⊔ Y) = Nat.card κ - exc X Y - rk Y := by simp [exc, sub_sub]

theorem eventually_excess_top_le {D : F.I → Depth W} (eq : ∀ᶠ i in F.𝒰, (D i).p = F.p i ∧ (D i).v = F.v i)
    (shallow : ∀ {θ}, 0 < θ → ∀ᶠ i in F.𝒰, (D i).Θ ≤ θ) (Z E : F.I → L.Sub κ) [HasLim Z] [HasLim E] (X : F.K.Sub κ) (o : 0 < η) :
    ∀ᶠ i in F.𝒰, exc ⊤ (red X ⊔ red (F.limit.lim E)) ≤ exc ⊤ ((D i).red (Z i) ⊔ (D i).red (E i)) + exc (F.limit.lim Z) X + 2 * η := by
  obtain ⟨θ, p, t⟩ := (F.limit.excess_red_lim_le_iff (X := Z) (Y := E)).1 le_rfl _ o
  filter_upwards [t, shallow p, eq, (F.limit.tendsto_rk E).eventually_le_const (lt_add_of_pos_right _ o)] with i t s eq r
  have t := (monotone_testAt_excess _ _ _ _ s).trans t
  simp only [← eq.1, ← eq.2, testAt_excess_eq_excess_redAt power_one_nonneg (D i).lies (D i).pos] at t
  grw [excess_triangle₄ ⊤ (red (F.limit.lim Z) ⊔ red (F.limit.lim E)), excess_sup_right_le, red.excess_spec_le]
  rw [excess_top_sup_eq_card_sub, excess_top_sup_eq_card_sub, Spec.rk_eq, Spec.rk_eq]; linarith

theorem cokernel_le {B : F.Pt → F.K.Sub Unit} [b : HasLim B] (h : F.Algebraic F.typicalPt B d) (rank : ∀ᶠ z in F.typicalPt, rk (B z) = 1 - σ)
    (Y : F.K.Sub Unit) (M : ℝ) (ht : 0 ≤ t) (hη : 0 < η) : ∃ T : Set Site, T.Countable ∧ ∀ Φ : Frame W (.N τ), Disjoint Φ.sites T → ∀ᶠ ε in 𝓝[>] 0,
    ∀ (κ : Type) [Finite κ] {Ω α} [Fintype α] (ρ : F.Row F.typicalPt Ω α), (∀ f, (ρ.mean fun ω => F.index fun n => f (F.gaussPt (ρ.basis ω) n)) = F.gauss f) →
    Fintype.card α * ε ≤ M → M + t ≤ Nat.card κ → (ρ.mean fun ω =>
      exc ⊤ (red (univ.inf fun a => F.explicit Φ κ ε (ρ.dir ω a) ⊔ (B fun i => (ρ.basis ω i, ρ.dir ω a i)).pow κ) ⊔ (red (F.explicit Φ κ t 0) ⊔ (red Y).pow κ))) ≤
      t * (σ - F.gauss.share (fun z => red (B z)) (red Y)) + d + η := by
  generalize hs : F.gauss.share (fun z => red (B z)) (red Y) = s
  obtain ⟨δ, o, small⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun δ => (t + δ) * (σ - s + 4 * δ) + d + (M + 4) * δ) (by fun_prop)
    (continuousAt_const (y := t * (σ - s) + d + η)) (by simpa)).exists_gt
  obtain ⟨Λ, hΛ, main⟩ := price_exists_exc_red_bezout_bound W F.tendsto (Θ := t + δ) (by positivity) M zero_le_one o
  obtain ⟨A, formula, tilt, near⟩ := h Λ hΛ δ o
  obtain ⟨e, he, main⟩ := main (add_nonneg h.nonneg o.le) formula tilt
  obtain ⟨Y, y, rfl⟩ := F.limit.exists_lim Y
  have := formula.hasLim
  obtain ⟨D, eq, shallow, share⟩ := exists_depth Y (fun i z => onFar (F.p i) (A i) (z.1) z.2) fun _ => this ..
  set f := fun z : F.Pt => ultrafilterLimitMean F.𝒰 fun i => exc ((D i).red (Y i)) ((D i).red (onFar (F.p i) (A i) ((z i).1) (z i).2))
  have one (i X) : |exc ((D i).red (Y i)) X| ≤ 1 := by grw [abs_of_nonneg (exc_nonneg ..), excess_le_rk₂, rk_mono le_top]; simp
  have bf {P : Type} (z : P → F.Pt) : Bdd fun x => f (z x) := ⟨1, fun _ => Weight.abs_le_const _ fun _ => one ..⟩
  replace share : s ≤ F.gauss f + δ := by
    grw [← share, ← hs]
    refine (F.gauss.mono_ae (g := fun z => exc (red (F.limit.lim Y)) (red (F.valueOf A z)) + δ) ((eventually_sup.1 near).2.mono fun z n => ?_)).trans (by simp; rfl)
    grw [excess_triangle₄ _ (red (F.valueOf A z)), ← n, dist_comm, ← excess_le_dist₂, red.excess_spec_le (F.valueOf A z)]
  obtain ⟨⟨S, s, a⟩, ⟨S', s', b⟩, U, u, y⟩ := And.intro formula.on (And.intro b.out y.out)
  refine ⟨S ∪ S' ∪ U, (s.union s').union u, fun Φ dis => mem_of_superset (Ioc_mem_nhdsGT he) fun ε ⟨hε, thin⟩ κ _ Ω α _ ρ law mass fits => ?_⟩
  simp only [Set.disjoint_union_right] at dis
  have a (i B z) := On.compl (a i B z) dis.1.1
  have y' (i) : On Φ.sitesᶜ ((D i).red (Y i)) := on_redAt (On.compl (y i) dis.2)
  obtain ⟨φ, main⟩ := (((main Φ (by simp) a ε hε (by simpa) (Fintype.card α) (by simpa)).and eq).mono fun i h => h.1 (D i) (congrArg _ h.2.1) ⊤ _ (Class.top _) (y' i)
    ((((D i).range_scalar Φ (by simpa using (D i).pos.le)).trans ((D i).ball_eq_bot (by simp))).trans_le bot_le)).choice
  let X (ω) := univ.inf fun a => F.explicit Φ κ ε (ρ.dir ω a) ⊔ (B fun i => (ρ.basis ω i, ρ.dir ω a i)).pow κ
  let E (i) := (Φ.jet κ 0 t).ker ⊔ (Y i).pow κ
  have on : ∀ᶠ _ : F.I in F.𝒰, On Φ.sites (Φ.jet κ 0 t).ker := .of_forall fun _ => Φ.on_jet.preimage (Class.bot _)
  rw [← red.map_sup_pow (X := F.explicit Φ κ t 0) ⟨_, F.limit.on_lim on, On.compl (F.limit.on_lim (.of_forall y)) dis.2⟩,
    ← show F.limit.lim E = F.explicit Φ κ t 0 ⊔ _ from F.limit.lim_sup_pow dis.2 on (.of_forall y)]
  suffices (ρ.mean.prod F.index fun x => exc ⊤ (red (X x.1) ⊔ red (F.limit.lim E)) - ((t + δ) * (σ + 3 * δ) + (M + 2) * δ) + (t + δ) * f (F.gaussPt (ρ.basis x.1) x.2)) ≤
      1 * (d + δ) + δ by
    simp only [Weight.prod_apply, Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.const_mul, law] at this
    linear_combination this + small.le + (t + δ) * share
  refine ρ.random.mean_le ((main.and eq).mono fun i h => h.2.1 ▸ h.1.1.error (formula.continuous i) (by positivity) h.1.2) ?_ (.add (by fun_prop) (.mul (.const _) (bf _)))
    (C := (Width.N τ).scale * (ε + (t + δ) / (Width.N τ).scale))
    (ψ := fun i x j => ((Width.N τ).scale * φ i x - (t + δ) * exc ⊤ ((D i).red (Y i) ⊔ (D i).red (A i (basis x.1) (gaussRoot (F.p i) ^ j))))⁺)
  have fst : Tendsto Prod.fst (ρ.mean.prod F.index).ae ρ.mean.ae := by rw [Tendsto, ← Weight.ae_map, Weight.prod_fst]
  filter_upwards [fst.eventually (eventually_all.2 ρ.onRow), fst.eventually (eventually_all.2 fun a => (ρ.mem a).eventually near),
    ρ.gauss.eventually (near.and rank)] with ⟨ω, n⟩ row close gauss
  dsimp only at row close gauss ⊢
  have l₁ := Far.excess_lim_inf_le (κ := κ) Φ hε.le (by linarith) (ρ.dir ω)
    (fun j i => onFar (F.p i) (A i) (ρ.basis ω i) (ρ.dir ω j i)) _ (fun _ _ => a ..) (fun _ => On.compl (b _) dis.1.2) close
  let Z (i) := univ.inf fun j => (Φ.jet κ (ρ.dir ω j i) ε).ker ⊔ (onFar (F.p i) (A i) (ρ.basis ω i) (ρ.dir ω j i)).pow κ
  rw [Far.valueOf_gaussPt] at gauss
  filter_upwards [eventually_excess_top_le eq shallow Z E (X ω) o, (tendsto_ultrafilterLimitMean _ _ ⟨1, fun _ => one ..⟩).eventually_const_le (sub_lt_self (f (F.gaussPt (ρ.basis ω) n)) o),
    (F.limit.tendsto_rk fun i => A i (basis (farLine (F.p i) (ρ.basis ω i))) (gaussRoot (F.p i) ^ n i)).eventually_const_le (sub_lt_self _ o),
    shallow o, main, eq, eventually_all.2 row, formula.basis] with i t₁ t₂ t₃ s₂ h eq row inv
  have l₃ := le_bound (κ := κ) (s := univ) (c := (ρ.dir ω · i)) (t := t) (θ := ε + δ) (φ := φ i) (by simpa [add_left_comm] using h.1) (y' i) (a i)
    hε.le ht (by positivity) inv (by simp; linarith) (ρ.basis ω i) (by rw [card_univ]; linarith) fun j => eq.1 ▸ row j
  rw [congrArg (onFar · (A i)) eq.1, congrArg farLine eq.1, show zeros κ Φ.toActs ε univ _ _ = Z i from inf_congr rfl fun j _ => by
    simpa [Acts.kernel, Acts.polys_eq_top] using Φ.polys_inf_preimage (κ := κ) (.adm (ρ.dir ω j i)) hε.le (Nat.card κ).cast_nonneg (Φ.stable (a ..)),
    sup_right_comm, sup_assoc, ← Lax.map_pow] at l₃
  have t₁ := t₁.trans (add_le_add_left (add_le_add ((excess_mono₃ le_rfl (sup_le_sup_left 
    (sup_le ((D i).red.mono le_sup_left) ((D i).red.mono le_sup_right)) _)).trans l₃) l₁) _)
  conv_rhs at t₂ => rw [Far.gaussPt, onFar_gaussAt]
  grw [← le_posPart]
  rw [excess_top_sup_eq_card_sub ((D i).red (Y i)), Spec.rk_eq, Width.scale_N, Nat.card_unique, Nat.cast_one]
  linear_combination t₁ + (t + δ) * (t₂ + t₃ + le_of_abs_le ((abs_rk_sub_le ..).trans gauss.1) - gauss.2) + δ * mass

end RankTwoForms.Congruence.Fibre.Lines.Shares
