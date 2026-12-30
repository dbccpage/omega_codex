import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.BoxTiling
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.RankTwo.Square.FarImages.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Square.Kernels.Main
import Gln.GaussianModel.RankTwo.Square.Crossings.Main

noncomputable section
namespace RankTwoForms.Square.Saturated
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} (F : Q.Factor) {ι : Type} [Finite ι]
  {A B N N' : L.Sub ι} {ψ : Posn → ℝ} {r ε η : ℝ} {T : Set Site}

theorem jets_shift (n : Neutral N) (a : Θ.field A) (p : Profile ψ) (t) : F.jets (shift t ψ) N (Θ.tr t A) = F.jets ψ N A := by
  rw [← F.jets_tr p t (Θ.neutral_mem n) a, Θ.tr_neutral t n]

theorem jets_shift_bot (n : Neutral N) (p : Profile ψ) (t) : F.jets (shift t ψ) N ⊥ = F.jets ψ N ⊥ := by
  simpa using jets_shift F n (Class.bot _) p t

theorem follows_iff (n : Neutral N) (a : Θ.field A) : F.Follows η N (fun t => Θ.tr t A) ↔ ∀ᶠ α in thin, F.jets α N A ≤ η :=
  eventually_congr ((eventually_thin one_pos).mono fun α t => by simp only [jets_shift F n a t.1, eventually_const])

open Set in
theorem width_mul_excess_le_mass_of_boxes {g : Posn → ℝ} {n : ℕ} (p : Profile ψ) (z : 0 < n) (q : Profile g)
    (h : ∀ u, F.width * exc N ((F.K ((boxAt u (volOf (n : ℝ)⁻¹)).indicator ψ)).pow ι) ≤ volOf (n : ℝ)⁻¹ * g u) :
    F.width * exc N ((F.K ψ).pow ι) ≤ mass g := by
  obtain ⟨R, -, near⟩ := p.exists_bound
  have v : 0 < volOf (n : ℝ)⁻¹ := volOf_pos (by positivity)
  refine le_of_mul_le_mul_left ((Integers.Taylor.le_integral_of_covers R z (q.smul v.le).2 (q.smul v.le).1 fun s y c => ?_).trans_eq mass_smul) v
  generalize volOf _ = ℓ at *
  have a (s : Finset Posn) := p.indicator (s.measurableSet_biUnion fun x _ => measurableSet_boxAt (ξ := y + x) (ℓ := ℓ))
  have := F.width_pos
  grw [← F.K_anti_ae p (a s) (c.mono fun σ c => le_indicator_apply (fun _ => le_rfl) fun n => le_of_eq (by_contra fun z =>
    n (c (σ.abs_fst_le.trans (near σ z).le))))]
  clear c
  classical induction s using Finset.induction with
  | empty => simp [exc, ← Pi.zero_def]
  | insert x s m ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert m, show ∀ U V : Set Posn, (U ∪ V).indicator ψ = U.indicator ψ ⊔ V.indicator ψ from
      fun U V => funext fun σ => by have := p.1 σ; simp only [indicator, Pi.sup_apply]; grind, F.K_sup (p.indicator measurableSet_boxAt) (a s), pow_inf]
    grw [excess_inf_le₂, mul_add, ih, h]; rfl

theorem width_mul_excess_le_mul_mass (n : Neutral N) (h : ∀ᶠ α in thin, F.jets α N ⊥ ≤ r) (p : Profile ψ) : F.width * exc N ((F.K ψ).pow ι) ≤ r * mass ψ := by
  have w := F.width_pos
  have r₀ : 0 ≤ r := (h.and (eventually_thin one_pos)).exists.elim fun α k => (F.jets_nonneg k.2.1 _ _).trans k.1
  obtain ⟨δ, d, h⟩ := eventually_thin_iff.1 h
  obtain ⟨C, far⟩ := FarImages.out (Q := Q)
  have cont {ψ} (p : Profile ψ) (c : Continuous ψ) : F.width * exc N ((F.K ψ).pow ι) ≤ r * mass ψ := by
    obtain ⟨R, R₀, near⟩ := p.exists_bound
    obtain ⟨M, top⟩ := c.bddAbove_range_of_hasCompactSupport p.compact
    refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => (r + 2 * ε) * (mass ψ + (2 * R + 2) * ε))
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
    have small {f : ℝ → ℝ} {c} (k : Continuous f) (h : f 0 < c) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ f x < c :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((k.tendsto 0).eventually_lt_const h))
    filter_upwards [small (f := (· * (Nat.card ι + 2))) (c := 1) (by fun_prop) (by simp)] with ε ⟨e, card⟩
    obtain ⟨m, m₀, mod⟩ := Metric.uniformContinuous_iff.1 (p.compact.uniformContinuous_of_continuous c) ε e
    obtain ⟨j, j₀, long, short⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
      (small (f := fun a => max a (volOf a * (M + ε + δ))) (c := 1 ⊓ m ⊓ δ ⊓ ε ^ C ⊓ F.width) (by fun_prop) (by simp [volOf, *])))).exists
    have band := profile_strip (ξ := (-R - 1, 0)) (ℓ := 2 * R + 2) e.le
    refine (width_mul_excess_le_mass_of_boxes F p j₀ ((p.add band).smul (c := r + 2 * ε) (by positivity)) fun u => ?_).trans_eq
      (by rw [mass_smul, mass_add p band, mass_strip (by positivity)])
    have side := sideOf_volOf long.le; have vol := volOf_le long.le; replace long := volOf_pos long
    simp only [max_lt_iff, lt_min_iff, Real.dist_eq, Function.comp] at short mod side vol long
    generalize volOf _ = ℓ at *
    obtain z | z := eq_or_ne ((boxAt u ℓ).indicator ψ) 0
    · have := p.1 u; have := band.1 u; simp [z, exc]; positivity
    obtain ⟨σ, z⟩ := Function.ne_iff.1 z
    obtain ⟨i, z⟩ := Set.indicator_apply_ne_zero.1 z
    rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, strip_of_mem (by
      have := abs_lt.1 (σ.abs_fst_le.trans_lt (near σ z))
      rw [boxAt_eq (by linarith)]; constructor <;> dsimp only <;> linarith [i.1.1, i.1.2])]
    have := p.nonneg u; have := top ⟨u, rfl⟩
    obtain ⟨k, k₀, k₁, k₂⟩ : ∃ k > 0, k ≤ δ ∧ k ≤ ε ^ C * (ψ u + ε) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
    have rare : Q.Rare _ fun _ => F.jets (strip u ℓ (ψ u + ε)) N ⊥ - ε - r :=
      (far ι F N u ℓ k _ ε _ n.1 e card.le long (by grind) k₀ k₂ (le_trans (by gcongr) short.2.2.le) le_rfl).imp fun g ⟨a, b, c, d⟩ =>
        ⟨a, b, c, d.mono fun v l q pos => sub_le_comm.1 ((l q pos).trans (le_trans (by
          rw [← jets_shift_bot F n (profile_strip k₀.le) (u + q.frob), Factor.jets, shift_strip, zero_add, mass_strip long.le, bot_sup_eq]
          gcongr; apply Q.reductionRankModulo_le_excess) (h _ (thin_strip long k₀ (by grind) k₁))))⟩
    obtain ⟨-, -, j⟩ := (exists_of_likely (rare.likely e)).exists
    have s := profile_strip (ξ := u) (ℓ := ℓ) (h := ψ u + ε) (by positivity)
    have le := F.K_anti (p.indicator measurableSet_boxAt) s fun σ => Set.indicator_le_indicator' fun i => by
      linarith [lt_of_abs_lt (@mod σ u (by linarith [dist_lt_of_mem_boxAt i]))]
    rw [sub_sub, sub_lt_iff_lt_add, Factor.jets, mass_strip long.le, bot_sup_eq, div_lt_iff₀ (by positivity)] at j
    grw [← le]; linear_combination j
  refine le_of_forall_pos_le_add fun η e => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (r + Nat.card ι)
  obtain ⟨φ, q, c, -, near⟩ := p.exists_continuous isOpen_univ (Set.subset_univ _) e
  have m : mass φ - mass ψ ≤ ε := mass_sub q p ▸ (integral_mono (q.integrable.sub p.integrable) (p.integrable.sub q.integrable).abs
    fun σ => (le_abs_self _).trans (abs_sub_comm ..).le).trans near.le
  have t := (excess_triangle₄ N ((F.K φ).pow ι) ((F.K ψ).pow ι)).trans (add_le_add_right (excess_le_dist₂ ..) _)
  rw [dist_pow, dist_comm] at t
  linear_combination F.width * t + cont q c + r * m + (Nat.card ι : ℝ) * (F.dist_K_le p q).trans near.le + small

theorem _root_.RankTwoForms.Square.Factor.Nearly.mono {F : Q.Factor} (h : F.Nearly η A N) (l : η ≤ ε) : F.Nearly ε A N := ⟨h.1, by linarith [h.2], h.3.weaken l⟩

theorem eventually_nearly (e : 0 < η) : ∀ᶠ x in Q.sectionsOf A, x.1.Nearly η A x.2 := mem_inf_of_right (mem_iInf_of_mem η (mem_iInf_of_mem e fun _ => id))

theorem eventually_wide {P : Q.Factor → Prop} (h : ∀ᶠ F in Q.wide, P F) : ∀ᶠ x in Q.sectionsOf A, P x.1 := mem_inf_of_left (h.comap _)

theorem wide_off (A : L.Sub ι) : ∀ᶠ F in Q.wide, On F.sitesᶜ A := (Q.wide_off (A := fun _ => A) (by simpa using exists_on A)).mono fun _ h => h 0

theorem eventually_iff {P : Q.Factor × L.Sub ι → Prop} : (∀ᶠ x in Q.sectionsOf A, P x) ↔ ∃ η > 0, ∀ᶠ F in Q.wide, ∀ N, F.Nearly η A N → P (F, N) := by
  refine ⟨fun h => ?_, fun ⟨η, e, h⟩ => (eventually_nearly e).mp ((eventually_wide h).mono fun x h => h x.2)⟩
  obtain ⟨⟨s, η⟩, ⟨m, e⟩, h⟩ := ((Q.wide.basis_sets.comap Prod.fst).inf (hasBasis_biInf_principal' (p := fun η : ℝ => η > 0)
    (s := fun η => {x : Q.Factor × L.Sub ι | x.1.Nearly η A x.2}) (fun a p b q => ⟨_, lt_min p q, fun _ h => Factor.Nearly.mono h (min_le_left ..),
      fun _ h => Factor.Nearly.mono h (min_le_right ..)⟩) ⟨1, one_pos⟩)).eventually_iff.1 h
  exact ⟨η, e, mem_of_superset m fun F m N n => h ⟨m, n⟩⟩

theorem tendsto_iff {β : Type*} {l : Filter β} {F : β → Q.Factor} {N : β → L.Sub ι} :
    Tendsto (fun b => (F b, N b)) l (Q.sectionsOf A) ↔ Tendsto F l Q.wide ∧ ∀ η > 0, ∀ᶠ b in l, (F b).Nearly η A (N b) := by
  simp [sectionsOf, tendsto_inf, Function.comp_def]

theorem exists_nearly (a : Θ.field A) (e : 0 < η) : ∀ᶠ F in Q.wide, ∃ N, F.Nearly η A N := by
  let P : SubField L := ⟨Neutral, closed_neutral, fun g _ => (neutral_perm g).2⟩
  let k : SubField L :=
    { Mem X := Θ.field X ∧ Q.HasSections P fun t => Θ.tr t X
      top := ⟨Class.top _, by simpa using .const (Class.top _)⟩
      inf := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨Class.inf _ x y, by simpa only [PHom.map_inf _ x y] using a.inf b⟩
      map := fun ⟨x, a⟩ => ⟨Class.map _ x, by simpa only [PHom.map_map _ _ x] using a.map _⟩
      comap := fun ⟨x, a⟩ => ⟨Class.comap _ x, by simpa only [PHom.map_comap _ _ x] using a.comap _⟩
      perm_mem g _ := fun ⟨x, a⟩ => ⟨Θ.field.perm_mem g x, by simpa only [PartialFieldEmb.map_perm _ g x] using a.perm g⟩
      closed ι _ := isClosed_of_closure_subset fun X m => by
        have x : Θ.field X := (Θ.field.closed ι).closure_subset (closure_mono (fun _ h => h.1) m)
        refine ⟨x, .of_near (IsRat.tr (P := P) x).sites fun ε e => ?_⟩
        obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m ε e
        exact ⟨_, y.2, .of_forall fun t => ((Θ.tr t).dist_eq x y.1).trans_le d.le⟩ }
  have h : Θ.field ≤ k := by
    refine fieldOf_le.2 ⟨fun _ _ X n => ⟨Θ.neutral_mem n, by simpa only [Θ.tr_neutral _ n] using .const n⟩,
      fun s => ⟨Θ.mem s, (IsRat.tr (P := P) (Θ.mem s)).sites, fun ε e => ?_⟩⟩
    have a : Q.curve.Alg (Θ.A s) := Q.code (posFlow.of s) ▸ Q.curve.alg_code _
    filter_upwards [wide_off (Θ.A s), Q.wide_le (ht (Θ.A s) / ε)] with F o w
    refine ⟨_, F.raw.neutral_Γ _, .of_forall fun t => le_of_mul_le_mul_left ?_ F.width_pos, F.follows_Γ a o e⟩
    have r : F.width * _ = h0 ⊥ _ F.width := F.raw.rk_Γ _ ⟨Q.curve.reg_of_alg a, o⟩
    rw [(Θ.tr t).rk_eq (Θ.mem s)]
    linarith [Rules.le_h0_bot (Θ.ht_le.choose_spec s).1 le_rfl F.width, (div_le_iff₀ e).1 w]
  exact ((h a).2.out η e).mono fun F ⟨N, n, r, f⟩ => ⟨N, n, r.exists.elim fun t h => by linarith [(Θ.tr t).rk_eq a], f⟩

theorem exists_of_eventually {P : Q.Factor × L.Sub ι → Prop} (a : Θ.field A) (h : ∀ᶠ x in Q.sectionsOf A, P x) : ∀ᶠ F in Q.wide, ∃ N, P (F, N) :=
  let ⟨_, e, h⟩ := eventually_iff.1 h; (exists_nearly a e).mp (h.mono fun _ h => .imp h)

theorem tendsto_jets (a : Θ.field A) (p : Profile ψ) :
    Tendsto (fun x : Q.Factor × L.Sub ι => x.1.width * exc x.2 ((x.1.K ψ).pow ι)) (Q.sectionsOf A) (𝓝 (rk A * mass ψ)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨η, d, small⟩ := exists_pos_mul_lt e (2 * mass ψ)
  refine eventually_iff.2 ⟨η, d, ?_⟩
  filter_upwards [wide_off A, Q.wide_le (Nat.card ι * mass ψ / η + 1)] with F o w N ⟨n, r, f⟩
  have hi := width_mul_excess_le_mul_mass F (r := η + rk A) n (by
    filter_upwards [(follows_iff F n a).1 f, eventually_thin one_pos] with α f t
    linarith [F.jets_le_add_excess t.1 N o (Class.bot _), excess_bot₂ A]) p
  have lo : (rk N - η) * mass ψ ≤ F.width * exc N ((F.K ψ).pow ι) := by
    obtain z | z := p.mass_nonneg.eq_or_lt
    · simp [← z, F.width_pos]
    obtain ⟨t, h⟩ := (F.fills_of_mass p z N ((div_lt_iff₀' d).1 (by linarith))).exists
    rwa [jets_shift_bot F n p, Factor.jets, bot_sup_eq, le_div_iff₀ z] at h
  have := p.mass_nonneg
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

theorem tendsto_sup {β : Type*} {l : Filter β} {F : β → Q.Factor} {N N' : β → L.Sub ι} (a : Θ.field A) (b : Θ.field B)
    (h : Tendsto (fun b => (F b, N b)) l (Q.sectionsOf A)) (k : Tendsto (fun b => (F b, N' b)) l (Q.sectionsOf B)) :
    Tendsto (fun b => (F b, N b ⊔ N' b)) l (Q.sectionsOf (A ⊔ B)) := by
  rw [tendsto_iff] at *
  refine ⟨h.1, fun η e => ?_⟩
  have d : 0 < η / 5 := by positivity
  filter_upwards [h.2 _ d, k.2 _ d, h.1.eventually (wide_off A), h.1.eventually (wide_off B)] with x ⟨n, r, f⟩ ⟨n', r', f'⟩ o o'
  refine ⟨Class.sup _ n n', ?_, by simpa only [PHom.map_sup _ a b] using (f.sup f').weaken (by linarith)⟩
  replace o t := Θ.on_tr t a o; replace o' t := Θ.on_tr t b o'
  obtain ⟨t, h⟩ := ((f.inf o f' o').eventually_rk_le (fun t => Class.inf _ (o t) (o' t)) d).exists
  rw [← PHom.map_inf _ a b, (Θ.tr t).rk_eq (Class.inf _ a b)] at h
  linarith [rk_sup_add_inf A B, rk_sup_add_inf (N x) (N' x)]

theorem eventually_copy {P : Q.Factor × L.Sub ι → Prop} (a : Θ.field A) (c : T.Countable) (o : On Tᶜ A) (h : ∀ᶠ x in Q.sectionsOf A, On Tᶜ x.2 → P x) :
    ∀ᶠ x in Q.sectionsOf A, ∃ g, perm g A = A ∧ (∀ φ, perm g (x.1.K φ) = x.1.K φ) ∧ P (x.1, perm g x.2) := by
  obtain ⟨η, e, h⟩ := eventually_iff.1 h
  obtain ⟨S, s, o'⟩ := exists_on A
  refine eventually_iff.2 ⟨η, e, ?_⟩
  filter_upwards [h, show ∀ᶠ F in Q.wide, Disjoint T F.sites from ⟨0, T, c, fun _ _ => id⟩] with F h d N ⟨n, r, f⟩
  obtain ⟨R, cR, oR⟩ := exists_on N
  obtain ⟨g, fix, off⟩ := Maass.exists_perm_disjoint (S := S ∩ Tᶜ ∪ F.sites) ((s.mono Set.inter_subset_left).union F.countable) cR c
    (.union_right (disjoint_compl_right.mono_right inf_le_right) d)
  have e := On.fixed (g := g) (On.inter o' o) fun s m => fix s (.inl m)
  replace fix s m := fix s (.inr m)
  have n' := (neutral_perm g).2 n
  refine ⟨g, e, fun φ => On.fixed (F.on_K φ) fix, h _ ⟨n', by simpa using r, ?_⟩ (On.compl (On.image oR g) off)⟩
  simpa only [follows_iff F n a, follows_iff F n' a, ← F.jets_perm fix N, e] using f

end RankTwoForms.Square.Saturated
