import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReductionDistance

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Lin.Sub Rows Finset Lattices
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {κ α : Type} [Finite κ] {θ t d ε r η : ℝ}

theorem Rows.Depth.IsBound.count_le {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {D : Depth W} {A : G → Qbar → L.Sub Unit} {s : Finset α} {φ c}
    (h : D.IsBound Φ A ⊤ ⊥ ε (t + θ) #s φ) (a : ∀ B z, On Φ.sitesᶜ (A B z)) (e : 0 ≤ ε) (ht : 0 ≤ t) (o : 0 ≤ θ) (inv : Invariant A) (deep : D.Θ ≤ θ * Q.scale)
    (g : G) (l : #s * ε + t ≤ Nat.card κ) (row : ∀ j, OnRow D.p (c j)) :
    exc ⊤ (D.red (zeros κ Φ.toActs ε s c fun j => onFar D.p A g (c j)) ⊔ D.red (Φ.jet κ 0 t).ker) ≤ φ (farLine D.p g, g) := by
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
    ((excess_image₄ ..).trans_le ((excess_mono₃ le_rfl (sup_le (by simp) (sup_le ?_ ?_))).trans (k (s.image (w · + j)) card_image_le)))
  · simp [Acts.cut_cut]
  · refine fun x n => Lin.Map.mem_preimage.2 (le_sup_right (α := D.lin.Sub κ) ?_)
    have := (mem_zeros _).1 (ker_rem_le (s := {()}) (A := fun _ => ⊥) (.nat j) ht o (fun _ _ => disc) n) () (by simp)
    rw [← jet_rem_of_dvd q disc.1 ht d₂] at this
    simpa using jet_carry_mem q pg one big l .zero disc.1 (centre.symm.trans (mul_comm ..)) ht (Class.bot _) this
  have red : Reduction.Reduces D.red (carry (Fin N) κ Φ.toActs m (#s * ε + t) γ) (carry (Fin N) κ (D.acts Φ) m (#s * ε + t) γ) := by
    rw [funext carry_apply, funext (carry_apply (𝒜 := D.acts Φ))]
    exact (Φ.reducesAt_oper _ _ _ .id).comp ((Φ.reducesAt_oper _ _ _ (.moebius pg (Q.short_len _))).comp (Φ.reducesAt_oper _ _ _ q.rem))
  refine fun x n => Lin.Map.mem_preimage.2 (le_sup_left (α := D.lin.Sub κ) (red.mapsTo (fun x n => (mem_zeros _).2 fun i v => ?_) x n))
  refine jet_carry_mem q' (by simp) one big l (.adm _) (.adm _) ((rel i).symm.trans (mul_comm ..)) e (Φ.stable (a ..)) ?_
  rw [jet_rem_of_dvd q' (.adm _) e (d₁ i v), show A _ _ = _ from eq i]
  exact Lin.Map.mem_preimage.1 (mem_finsetInf.1 n _ (mem_image_of_mem _ v))

open ValuedField

theorem Far.eventually_excess_top_le₂ {F : Far W} {D : F.I → Depth W} (eq : ∀ᶠ i in F.𝒰, (D i).p = F.p i ∧ (D i).v = F.v i)
    (shallow : ∀ {θ}, 0 < θ → ∀ᶠ i in F.𝒰, (D i).Θ ≤ θ) (Z : F.I → L.Sub κ) [HasLim Z] (E : L.Sub κ) (X : F.K.Sub κ) (o : 0 < η) :
    ∀ᶠ i in F.𝒰, exc ⊤ (red X ⊔ red (F.limit.lim fun _ => E)) ≤ exc ⊤ ((D i).red (Z i) ⊔ (D i).red E) + exc (F.limit.lim Z) X + η := by
  obtain ⟨θ, p, t⟩ := (F.limit.excess_red_lim_le_iff (X := Z) (Y := fun _ => E)).1 le_rfl _ o
  filter_upwards [t, shallow p, eq] with i t s eq
  have t := (monotone_testAt_excess _ _ _ _ s).trans t
  simp only [← eq.1, ← eq.2, testAt_excess_eq_excess_redAt power_one_nonneg (D i).lies (D i).pos] at t
  have top {L : Lin} [Ranked L] (X Y : L.Sub κ) : exc ⊤ (X ⊔ Y) = Nat.card κ - exc X Y - rk Y := by simp [exc, sub_sub]
  grw [excess_triangle₄ ⊤ (red (F.limit.lim Z) ⊔ red (F.limit.lim fun _ => E)), excess_sup_right_le, red.excess_spec_le]
  rw [top, top, Spec.rk_eq, Spec.rk_eq, F.limit.rk_lim_eq (X := fun _ => E) tendsto_const_nhds]; linarith

theorem Far.excess_lim_inf_le {F : Far W} {Q : Width τ} [Q.Linear] (Φ : Frame W Q) [Fintype α] (e : 0 ≤ ε) (l : Fintype.card α * ε ≤ Nat.card κ)
    (c : α → F.I → Qbar) (V : α → F.I → L.Sub Unit) [∀ j, HasLim (V j)] (B : α → F.K.Sub Unit) (v : ∀ j i, On Φ.sitesᶜ (V j i)) (b : ∀ j, On Φ.sitesᶜ (B j))
    (near : ∀ j, dist (B j) (F.limit.lim (V j)) ≤ η) : exc (F.limit.lim fun i => univ.inf fun j => (Φ.jet κ (c j i) ε).ker ⊔ (V j i).pow κ)
      (univ.inf fun j => F.explicit Φ κ ε (c j) ⊔ (B j).pow κ) ≤ Fintype.card α * (ε * η) := by
  rw [← nsmul_eq_mul]
  refine (exc_inf_le_sum₂ ..).trans (sum_le_card_nsmul _ _ _ fun j m => ?_)
  have : (1 : ℝ) ≤ Fintype.card α := mod_cast card_pos.2 ⟨j, m⟩
  grw [← near j, ← Far.excess_explicit_le (κ := κ) Φ e (by nlinarith) (c j) (v j) (b j)]
  gcongr; exact Finset.inf_le m

theorem Far.Algebraic.torsion_le {F : Far W} {l} {B : F.Pt → F.K.Sub Unit} [b : HasLim B] (h : F.Algebraic l B d) (rank : ∀ᶠ z in l, 1 - r ≤ rk (B z)) (M : ℝ)
    (ht : 0 ≤ t) (hη : 0 < η) : ∃ T : Set Site, T.Countable ∧ ∃ e > 0, ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale → Disjoint Φ.sites T →
    ∀ (κ : Type) [Finite κ], ∀ ε > 0, ε * Q.scale ≤ e → ∀ {Ω α} [Fintype α] (ρ : F.Row l Ω α), Fintype.card α * (ε * Q.scale) ≤ M →
    Fintype.card α * ε + t / Q.scale ≤ Nat.card κ → (Q.scale * ρ.mean fun ω =>
      exc ⊤ (red (univ.inf fun a => F.explicit Φ κ ε (ρ.dir ω a) ⊔ (B fun i => (ρ.basis ω i, ρ.dir ω a i)).pow κ) ⊔ red (F.explicit Φ κ (t / Q.scale) 0))) ≤
      r * t + d + η := by
  obtain ⟨δ, o, small⟩ := exists_pos_mul_lt hη (M + t + 6)
  obtain ⟨Λ, hΛ, main⟩ := price_exists_exc_red_bezout_bound W F.tendsto (Θ := t + δ) (by positivity) M zero_le_one o
  obtain ⟨A, formula, tilt, near⟩ := h Λ hΛ δ o
  obtain ⟨e, he, main⟩ := main (add_nonneg h.nonneg o.le) formula tilt
  obtain ⟨D, eq⟩ := Eventually.choice (r := fun i (D : Depth W) => D.p = F.p i ∧ D.v = F.v i ∧ D.Θ = ((F.p i : ℕ) : ℝ)⁻¹)
    (F.eventually_lies.mono fun i h => ⟨⟨_, _, _, h, inv_pos.2 (Nat.cast_pos.2 (F.p i).2.pos)⟩, rfl, rfl, rfl⟩)
  have shallow {θ} (p : 0 < θ) : ∀ᶠ i in F.𝒰, (D i).Θ ≤ θ :=
    ((tendsto_natCast_atTop_atTop.comp F.tendsto).inv_tendsto_atTop.congr' (eq.mono fun _ h => h.2.2.symm)).eventually_le_const p
  obtain ⟨⟨S, s, a⟩, S', s', b⟩ := And.intro formula.on b.out
  refine ⟨S ∪ S', s.union s', e, he, fun {Q} _ Φ σ dis κ _ ε hε thin Ω α _ ρ mass fits => ?_⟩
  simp only [Set.disjoint_union_right] at dis
  have a (i B z) := On.compl (a i B z) dis.1
  obtain ⟨φ, main⟩ := (((main Φ σ a ε hε thin _ mass).and eq).mono fun i h => h.1 (D i) (congrArg _ h.2.1) ⊤ ⊥ (Class.top _) (Class.bot _)
    (((D i).range_scalar Φ (by have := (D i).pos; positivity)).trans ((D i).ball_eq_bot (by simp [σ.ne']))).le).choice
  let X (ω) := univ.inf fun a => F.explicit Φ κ ε (ρ.dir ω a) ⊔ (B fun i => (ρ.basis ω i, ρ.dir ω a i)).pow κ
  let E := (Φ.jet κ 0 (t / Q.scale)).ker
  suffices (ρ.mean.prod F.index fun x => Q.scale * exc ⊤ (red (X x.1) ⊔ red (F.limit.lim fun _ => E)) - (r * t + (M + t + 4) * δ)) ≤ 1 * (d + δ) + δ by
    simp only [Weight.prod_apply, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.const_mul] at this
    exact (sub_le_iff_le_add.1 this).trans (by linarith)
  refine ρ.random.mean_le (C := Q.scale * (ε + (t + δ) / Q.scale)) ((main.and eq).mono fun i h => h.2.1 ▸ h.1.1.error (formula.continuous i) (by positivity) h.1.2) ?_
    (by fun_prop) (ψ := fun i x j => (Q.scale * φ i x - (t + δ) * exc ⊤ (⊥ ⊔ (D i).red (A i (basis x.1) (gaussRoot (F.p i) ^ j))))⁺)
  have fst : Tendsto Prod.fst (ρ.mean.prod F.index).ae ρ.mean.ae := by rw [Tendsto, ← Weight.ae_map, Weight.prod_fst]
  filter_upwards [fst.eventually (eventually_all.2 ρ.onRow), fst.eventually (eventually_all.2 fun a => (ρ.mem a).eventually near),
    ρ.gauss.eventually (near.and rank)] with ⟨ω, n⟩ row close gauss
  dsimp only at row close gauss ⊢
  have := formula.hasLim
  have l₁ := Far.excess_lim_inf_le Φ hε.le (le_of_add_le_of_nonneg_left fits (by positivity)) (ρ.dir ω)
    (fun j i => onFar (F.p i) (A i) (ρ.basis ω i) (ρ.dir ω j i)) _ (fun _ _ => a ..) (fun _ => On.compl (b _) dis.2) close
  let Z (i) := univ.inf fun j => (Φ.jet κ (ρ.dir ω j i) ε).ker ⊔ (onFar (F.p i) (A i) (ρ.basis ω i) (ρ.dir ω j i)).pow κ
  have t₁ := Far.eventually_excess_top_le₂ (eq.mono fun _ h => ⟨h.1, h.2.1⟩) shallow Z E (X ω) (div_pos o σ)
  rw [Far.valueOf_gaussPt] at gauss
  have t₂ := ((F.limit.tendsto_rk fun i => A i (basis (farLine (F.p i) (ρ.basis ω i))) (gaussRoot (F.p i) ^ n i)).const_mul t).eventually_const_le (sub_lt_self _ o)
  filter_upwards [t₁, t₂, shallow o, main, eq, eventually_all.2 row, formula.basis] with i t₁ t₂ s₂ h eq row inv
  have l₃ := Depth.IsBound.count_le (κ := κ) (s := univ) (c := (ρ.dir ω · i)) (t := t / Q.scale) (θ := ε + δ / Q.scale) (φ := φ i) (by rw [add_left_comm, ← add_div]; exact h.1) (a i)
    hε.le (by positivity) (by positivity) inv (s₂.trans (by field_simp; nlinarith)) (ρ.basis ω i) fits fun j => eq.1 ▸ row j
  rw [congrArg (onFar · (A i)) eq.1, congrArg farLine eq.1, show zeros κ Φ.toActs ε univ _ _ = Z i from inf_congr rfl fun j _ => by
    simpa [Acts.kernel, Acts.polys_eq_top] using Φ.polys_inf_preimage (κ := κ) (.adm (ρ.dir ω j i)) hε.le (Nat.card κ).cast_nonneg (Φ.stable (a ..))] at l₃
  have t₁ := t₁.trans (add_le_add_left (add_le_add l₃ l₁) _)
  grw [← le_posPart]
  rw [bot_sup_eq, excess_of_ge₂ (α := (D i).lin.Sub Unit) le_top, Spec.rk_eq, show rk (⊤ : (D i).lin.Sub Unit) = 1 by simp]
  have := (le_abs_self _).trans ((abs_rk_sub_le ..).trans gauss.1)
  linear_combination Q.scale * t₁ + t₂ + t * (this + gauss.2) + δ * mass + div_mul_cancel₀ δ σ.ne' + o.le +
    δ * rk_nonneg (A i (basis (farLine (F.p i) (ρ.basis ω i))) (gaussRoot (F.p i) ^ n i))

end RankTwoForms.Points
