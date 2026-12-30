import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.Transport
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.MostNumbersGeneric

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss Function ValuedField Orbits Cells HugePrime
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)
attribute [local irreducible] Acts.op

variable {S T : Set Site}

section
variable {Ω : Lin} [Tensor Ω] {u v : (Ω.Map Unit Unit)ˣ} {X Y : Ω.Sub Unit}

omit [Tensor Ω] in
theorem image_units : (u * v).1.image X = u.1.image (v.1.image X) := Lin.Map.image_comp ..

omit [Tensor Ω] in
theorem image_inv_image (u : (Ω.Map Unit Unit)ˣ) : u⁻¹.1.image (u.1.image X) = X := by rw [← image_units, inv_mul_cancel]; ext; simp

theorem dist_units (u : (Ω.Map Unit Unit)ˣ) : dist (u.1.image X) (u.1.image Y) = dist X Y :=
  (Lin.Map.dist_image_le ..).antisymm (by simpa only [image_inv_image] using u⁻¹.1.dist_image_le (u.1.image X) (u.1.image Y))

omit [Tensor Ω] in
theorem image_range {e} (c : Commute u.1 e) : u.1.image e.range = e.range := by
  have : u.1.range = ⊤ := top_unique fun x _ => by simpa using (bijective_unit u).2 x
  simpa only [Lin.Map.range, Lin.Map.image_comp, this] using congrArg (·.range) (show u.1.comp e = e.comp u.1 from c)

theorem excess_conjugate_le {s : Finset Fld} {V J J' : Fld → Ω.Sub Unit} {ε} (U : Fld → (Ω.Map Unit Unit)ˣ) (o : (On Tᶜ).HasMap u.1) (x : On T X)
    (v : ∀ a, On T (V a) ∧ 1 - rk (V a) = ε) (j : ∀ a ∈ s, On Tᶜ (J a) ∧ On Tᶜ (J' a)) (z : 0 ≤ ε) :
    exc X (s.inf fun a => (u * U a * u⁻¹).1.preimage (V a ⊔ J' a)) ≤
      exc X (s.inf fun a => (U a).1.preimage (V a ⊔ J a)) + ε * ∑ a ∈ s, dist (u.1.image (J a)) (J' a) := by
  refine (excess_triangle₄ _ (s.inf fun a => (u * U a * u⁻¹).1.preimage (u.1.image (V a ⊔ J a))) _).trans (add_le_add ?_ ?_)
  · refine le_trans (excess_mono₃ ?_ fun y m => ?_) (u⁻¹.1.excess_preimage_le₄ ..)
    · rw [preimage_unit, inv_inv, image_unit o x]
    simp only [Lin.Map.mem_preimage, Lin.Sub.mem_finsetInf] at m ⊢
    exact fun a n => Lin.Map.mem_image.2 ⟨_, m a n, rfl⟩
  refine (exc_finsetInf_le_sum₂ ..).trans (Finset.mul_sum s _ ε ▸ Finset.sum_le_sum fun a n => (Lin.Map.excess_preimage_le₄ ..).trans ?_)
  obtain ⟨⟨v, r⟩, j, j'⟩ := And.intro (v a) (j a n)
  have := o.image j
  have := excess_sup_pow₂ (X := u.1.image (J a)) (X' := J' a) (Q := V a) (by sites) (by sites)
  rw [Lin.Sub.pow_unit] at this
  grw [Lin.Map.image_sup, image_unit o v, sup_comm, sup_comm (V a), this, r, mul_comm, excess_le_dist₂]

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} {Φ : HugePrime Q W}
  {x : Scene Φ} {P : x.F.Polys} {c : x.F.I → ℤ} {A : Planes.Frame W (.N τ)} {Λ : Gauss.Letter A} {R : Set Site} {D : Shape W} {k : ℕ}

omit [Sheaves L] [Places L] in
theorem apart (D : Shape W) :
    Disjoint D.P.sites (D.C.sites ∪ D.Y.sites ∪ D.sources) ∧ Disjoint D.C.sites (D.Y.sites ∪ D.sources) ∧ Disjoint D.Y.sites D.sources := by
  have := D.apart; simp at this; simp [this]

theorem Moved.smoothed {δ 𝓡} (m : Moved x D δ 𝓡) {γ w z : (x.F.K.Map Unit Unit)ˣ} (hγ : UnitOn S γ) (hw : UnitOn (D.Y.sites ∪ D.C.sites) w)
    (hz : UnitOn D.C.sites z) (oδ : (On D.C.sites).HasMap δ.1) (d : Disjoint (D.P.sites ∪ D.C.sites ∪ D.sources) S) (comm : Commute w.1 z.1)
    (cut : ∀ s ≥ 0, ∃ e e', HasValue ValuedField.red.toSpec e e' ∧ Commute w.1 e ∧ Commute z.1 e ∧ e'.range = Series.fibre x.F fun _ => D.C.polys Unit s)
    (gw : w.1.graph = value x.F fun _ => (D.stretch k).graph) (gz : z.1.graph = x.F.limit.lim fun i => (D.scaling (c i)).graph)
    (lift : ∀ p : RayPrime, 5 ≤ Real.log (p : ℕ) → γ⁻¹ * w * γ * z⁻¹ * δ ∈ (𝓡 p).units ∧ ∀ V ∈ 𝓡 p, V.act (ball 0) ≤ ball 0 → x.Lift P c Λ R p V) :
    Nonempty (Smoothed x P c Λ R D k) := by
  obtain ⟨γ', a, a', oγ⟩ := hγ.exists_value
  obtain ⟨w', b, b', ow⟩ := hw.exists_value
  obtain ⟨z', e, e', oz⟩ := hz.exists_value
  obtain ⟨s₁, s₂, s₃, s₄⟩ : S ⊆ (D.P.sites ∪ D.sources)ᶜ ∧ D.Y.sites ∪ D.C.sites ⊆ (D.P.sites ∪ D.sources)ᶜ ∧
      S ⊆ (D.C.sites ∪ D.sources)ᶜ ∧ D.C.sites ∪ D.sources ⊆ D.P.sitesᶜ := by
    have := apart D; clear * - this d
    simp only [Set.subset_def, Set.disjoint_left] at *; grind
  have commute {f g f' g'} (a : HasValue ValuedField.red.toSpec f f') (b : HasValue ValuedField.red.toSpec g g') (c : Commute (f : x.F.K.Map Unit Unit) g) :
    Commute f' g' := (a.comp b).unique ((congrArg (HasValue _ · _) c).mpr (b.comp a))
  have o : (On (D.P.sites ∪ D.sources)ᶜ).HasMap (γ'⁻¹ * w' * γ' * z'⁻¹).1 :=
    .comp (.comp (.comp (hasMap_inv (On.mono oγ s₁)) (On.mono ow s₂)) (On.mono oγ s₁)) (hasMap_inv (On.mono (On.inr oz) s₂))
  have oP : (On D.P.sitesᶜ).HasMap (γ'⁻¹ * w' * γ' * z'⁻¹).1 := On.mono o (by simp)
  have oS : (On D.sourcesᶜ).HasMap (γ'⁻¹ * w' * γ' * z'⁻¹).1 := On.mono o (by simp)
  have old {X : L.Sub Unit} {T} (o : On T X) : On T (Series.fibre x.F fun _ => X) := ValuedField.red.on (x.F.limit.on_lim (.of_forall fun _ => o))
  have fix {u U : (x.F.K.Res.Map Unit Unit)ˣ} {X} (a : u.1.image X = X) (b : U.1.image X = X) : (u * U * u⁻¹).1.image X = X := by
    nth_rw 1 [image_units, image_units, ← a, image_inv_image, b, a]
  refine ⟨fun a => γ'⁻¹ * w' * γ' * z'⁻¹ * m.U a * (γ'⁻¹ * w' * γ' * z'⁻¹)⁻¹, fun a => ?_, fun {r p} n l u mem => ?_,
    fun a => fix (image_unit oP (old D.P.on_kernel)) (m.image_step a), fun a s n => fix ?_ (m.image_polys a n), fun s J J' v w h n lt half => ?_⟩
  · obtain ⟨Ψ, -, o, v⟩ := m.lifts (exists_prime x a).choose_spec _ (.head _)
    have oδ : (On D.sourcesᶜ).HasMap δ.1 := On.mono (On.inr oδ) (s₂.trans (by simp))
    exact (oS.comp (show On _ _ from v ▸ ValuedField.red.on ((oδ.comp o).comp (hasMap_inv oδ)))).comp (hasMap_inv oS)
  · obtain ⟨v, i, rfl⟩ : ∃ v ∈ [m.U r, (m.U r)⁻¹], u = γ'⁻¹ * w' * γ' * z'⁻¹ * v * (γ'⁻¹ * w' * γ' * z'⁻¹)⁻¹ := by simpa [mul_assoc] using mem
    obtain ⟨Ψ, i, -, val⟩ := m.lifts n v i
    have val : HasValue ValuedField.red.toSpec ((γ⁻¹ * w * γ * z⁻¹ * δ).1 * Ψ * (γ⁻¹ * w * γ * z⁻¹ * δ)⁻¹.1)
        (γ'⁻¹ * w' * γ' * z'⁻¹ * v * (γ'⁻¹ * w' * γ' * z'⁻¹)⁻¹).1 := (((((a'.comp b).comp a).comp e').comp val).comp (((e.comp a').comp b').comp a)).congr
    obtain ⟨u, k⟩ := lift p l
    exact ⟨_, k _ (mul_mem (mul_mem u.1 i) u.2) (act_le_ball val le_rfl), val⟩
  · obtain ⟨_, _, v, cw, cz, q⟩ := cut s n
    have g {u : (x.F.K.Res.Map Unit Unit)ˣ} (o : (On S).HasMap u.1) := image_unit (u := u) (On.mono o s₃) (On.inl (old (D.C.on_polys (v := s))))
    rw [← q] at g ⊢
    rw [image_units, image_units, image_units, image_range (commute e v cz).units_inv_left, g oγ, image_range (commute b v cw), g (hasMap_inv oγ)]
  have J' (a) (n : a ∈ s) : J' a = z'⁻¹.1.image (J a) := by rw [← (h a n).2.2, ← gz, ← preimage_unit]; exact congrArg (Lin.Sub.relPreimage · _) e
  have off (a) (n : a ∈ s) : On (D.C.sites ∪ D.sources) (z'⁻¹.1.image (J a)) := (hasMap_inv (On.inl oz)).image (h a n).1
  refine (excess_conjugate_le (J := J) m.U oP (old D.P.on_polys) (fun a => ⟨old D.P.on_kernel, ?_⟩)
    (fun a n => ⟨On.mono (h a n).1 s₄, J' a n ▸ On.mono (off a n) s₄⟩) D.ε_pos.le).trans
      (add_le_add (m.bound s (fun a n => ⟨(h a n).1, (h a n).2.1⟩) n lt half) (congrArg _ (Finset.sum_congr rfl fun a n => ?_)).le)
  · rw [ValuedField.red.rk_eq, x.F.limit.rk_lim_eq tendsto_const_nhds, D.P.rk_kernel (.adm _) D.ε_pos.le (by linarith [D.ε_le]) (by simp), sub_sub_cancel]
  have g {u : (x.F.K.Res.Map Unit Unit)ˣ} (o : (On S).HasMap u.1) := image_unit (u := u) (On.mono o s₃) (off a n)
  rw [image_units, image_units, image_units, g oγ, (J' a n).trans (g (hasMap_inv oγ)).symm, dist_units, ← image_units,
    (commute b e comm).units_of_val.inv_right, image_units, dist_units, Series.fibre, ← gw]
  exact congrArg (fun G => dist (Lin.Sub.relImage G _) _) b.symm

theorem Rig.thin_eq (r : Rig Φ D.Y D.C) : thin r.both.toActs (fun _ l => l) k = D.stretch k := by
  classical
  have m := Frobenius.Digits.int (x := fun n (p q : Fin (Width.N τ n) × Fin (D.Mc n)) => p.2.1.choose (p.1.1 - q.1)) two_pos (Width.Linear.short (Q := D.Mc)) <|
    .of_forall fun n p q => mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos p.2.2.le)
  refine .trans (congrArg r.both.act ?_) ((r.rat (m.ite (p := fun i (p q : Fin (Width.N τ i) × Fin (D.Mc i)) => p.2 = q.2 ∧ SameBlock k i p.1 q.1))).trans (congrArg _ ?_))
  · refine funext fun i => congrArg (Matrix.reindex finProdFinEquiv finProdFinEquiv) (a₁ := thinMatrix (.N τ) D.Mc (fun _ l => l) k i) ?_
    ext p q; simp [thinMatrix, apply_ite datum.emb]; congr
  ext i x y
  have e (u v) : (D.Y.chart.tens D.C.chart r.disjoint).Links u v x y ↔ (D.C.chart.tens D.Y.chart D.disjoint).Links u.swap v.swap x y := by
    simp only [Chart.links_tens, Set.union_comm, Prod.fst_swap, Prod.snd_swap]; tauto
  by_cases! h : ∃ u v, (D.Y.chart.tens D.C.chart r.disjoint).Links u v x y
  · obtain ⟨u, v, h⟩ := h; rw [h.kernel, ((e ..).1 h).kernel]; simp
  · rw [Chart.kernel_eq_zero fun u v l => (h u v l).elim, Chart.kernel_eq_zero fun u v l => (h u.swap v.swap ((e ..).2 l)).elim]

theorem cut_eq_weight {τ : Scale} {M : Width τ} {R} [PolyClosed R] [M.Linear] {K : Lin} (ℬ : Acts M R K) (s) :
    ℬ.cut Unit s = weight ℬ fun i l => if l < M.len s i then 1 else 0 := by
  rw [ℬ.cut_eq, Acts.rem, Acts.oper, ℬ.op_eq_act _ (fun _ p => p.cast (by simp)) (fun _ _ => Acts.monomials_emb ..) (IsOper.cut _).block]
  refine congrArg ℬ.act ?_
  ext i u v; simp only [Matrix.submatrix_apply, operMatrix, Matrix.of_apply, Matrix.diagonal_apply, coeff_modByMonic_X_pow, Polynomial.coeff_X_pow, Fin.val_cast]; grind

theorem exists_unitOn_act {τ : Scale} {M : Width τ} {R} [RingClosed R] {K : Lin} [Tensor K] [ValuedField K] (ℬ : Ordinary M R K) {a b : ∀ i, Matrix (Fin (M i)) (Fin (M i)) Qbar}
    (h : Entries R a) (k : Entries R b) (e : ∀ᶠ i in τ.𝒰, b i * a i = 1) : ∃ z, UnitOn ℬ.sites z ∧ z.1 = ℬ.act a :=
  have ⟨z, x, y⟩ := exists_unit_of_mul ((ℬ.act_mul k h).symm.trans ((ℬ.act_congr .one (e.mono fun _ => .symm)).symm.trans ℬ.act_one))
  ⟨z, ⟨x ▸ ℬ.on_act h, x ▸ act_le_ball (ℬ.red_act h) le_rfl, y ▸ act_le_ball (ℬ.red_act k) le_rfl⟩, x⟩

theorem exists_fits (M : Width τ) [h : M.Linear] (j : ℕ) : ∃ n, Fits (.N τ) M (Fin (n + 1)) fun i l => l + τ.N i * j :=
  h.short.elim fun n h => ⟨n + j, fun _ s => s.add ⟨j, by simp [mul_comm]⟩, h.mono fun i h l m => by simp; nlinarith⟩

section
variable {F : Far W} [F.Principal] [Countable F.I] {ℬ : Ordinary (F.width D.Mc) F.Integral F.K} (hb : F.IsLimit (fun _ => D.C) ℬ)
include hb

theorem graph_scaling {a : F.I → Qbar} (b : F.I → Fld) (e : ∀ i, datum.emb (b i) = a i) (h : Entries F.Integral fun i => Matrix.diagonal fun l : Fin (F.width D.Mc i) => a i.1 ^ l.1) :
    (weight ℬ.toActs fun i l => a i.1 ^ l).graph = F.limit.lim fun i => (D.scaling (b i)).graph := by
  refine (hb.act h).trans (congrArg F.limit.lim (funext fun i => congrArg Lin.Map.graph ?_))
  exact (congrArg D.C.act (funext fun n => by simp [e]; rfl)).trans (Frobenius.frame_act D.C (admissible_scaling D.Mc (b i)))

theorem range_cut {s} (n : 0 ≤ s) : (ℬ.res.cut Unit s).range = Series.fibre F fun _ => D.C.polys Unit s :=
  (ℬ.red_polys n).symm.trans <| congrArg (ValuedField.red ·) <|
    (value_range (x := F.limit.diagPoint.toSpec) (f := D.C.cut Unit s) (g := ℬ.cut Unit s)
      ((F.limit.diagPoint_apply _).trans (hb.oper (.jet .zero ((F.width D.Mc).len s))).symm)
        (Lin.Map.ext fun _ => by simp [Acts.cut_cut])).symm.trans (F.limit.diagPoint_apply _)

end

theorem exists_scaling {F : Far W} [F.Principal] [Countable F.I] {c : F.I → ℤ} (unit : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i) {𝒴 : Acts F.low F.Integral F.K} {𝒥}
    {ℬ : Ordinary (F.width D.Mc) F.Integral F.K} (hb : F.IsLimit (fun _ => D.C) ℬ) (j : Kron 𝒴 ℬ.toActs 𝒥) {κ : Type} [Finite κ]
    (f : Fits F.low (F.width D.Mc) κ fun _ l => l) {w} {δ : (F.K.Map Unit Unit)ˣ} (ew : w = thin 𝒥 (fun _ l => l) k)
    (eδ : δ.1 = weight ℬ.toActs fun i l => equation F c i ^ l) : ∃ z, UnitOn ℬ.sites z ∧ Commute w z.1 ∧
      (z.1.graph = F.limit.lim fun i => (D.scaling (c i)).graph) ∧ ((z * δ).1.graph = value F fun q => (D.scaling q.gen).graph) ∧
      ∀ s ≥ 0, ∃ e e', HasValue ValuedField.red.toSpec e e' ∧ Commute w e ∧ Commute z.1 e ∧ e'.range = Series.fibre F fun _ => D.C.polys Unit s := by
  have ent {a} (m : a ∈ F.integralSequences) := f.entries (comp_fst_mem_integers F m)
  obtain ⟨z, hz, ez⟩ := exists_unitOn_act ℬ (ent (F.int_mem c)) (ent (F.inv_mem unit)) ((eventually_ne unit).mono fun _ h => by
    simp only [Matrix.diagonal_mul_diagonal, ← mul_pow, inv_mul_cancel₀ h, one_pow, Matrix.diagonal_one])
  have q : (z * δ).1 = weight ℬ.toActs fun i l => intEmb (F.p i.1).gen ^ l := by
    rw [Units.val_mul, ez, eδ]; unfold Gauss.weight
    rw [← ℬ.act_mul (ent (F.int_mem c)) (f.entries (equation_mem F unit))]
    refine (ℬ.act_congr (ent F.gen_mem) ((eventually_ne unit).mono fun _ h => ?_)).symm
    simp only [Matrix.diagonal_mul_diagonal, equation, ← mul_pow, mul_div_cancel₀ _ h]
  have m := ent (F.int_mem c)
  refine ⟨z, hz, by rw [ew, ez]; exact f.commute_thin j m, by rw [ez]; exact graph_scaling hb (c ·) (fun _ => map_intCast ..) m,
    (congrArg Lin.Map.graph q).trans (graph_scaling hb (fun i => (F.p i).gen) (fun _ => rfl) (ent F.gen_mem)),
    fun s n => ?_⟩
  have e := cut_eq_weight ℬ.toActs s
  refine ⟨ℬ.cut Unit s, ℬ.res.cut Unit s, ℬ.red_oper (.jet .zero _), by rw [ew, e]; exact f.commute_thin j (entries_indicator _), ?_, range_cut hb n⟩
  rw [ez, e, commute_iff_eq]; unfold Gauss.weight
  rw [← ℬ.act_mul m (entries_indicator _), ← ℬ.act_mul (entries_indicator _) m]
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

variable [Q.Saturated] [Q.Interpolation] [HasCopies L] [Φ.Bounds]

theorem smoothed (h : Plain Φ D) (long : Λ.long.sites ⊆ D.sources) (pos : 0 < k) (copy : ∃ g, D.Y = A.move g) :
    ∃ R : Set Site, R.Countable ∧ Disjoint R Λ.long.sites ∧ ∀ᶠ x in scenes Φ, ∀ (P : x.F.Polys) (c : x.F.I → ℤ), P.frame = A →
      (∀ᶠ i in x.F.𝒰, ¬((x.F.q i : ℕ) : ℤ) ∣ c i) → Nonempty (Smoothed x P c Λ R D k) := by
  obtain ⟨_, _, _⟩ := apart D
  obtain ⟨r, d⟩ := exists_rig Φ D.Y D.C ((D.P.finite.union D.C.finite).countable.union D.countable) (by sites) (by sites)
  obtain ⟨T, t, moved⟩ := eventually_moved D Λ h long
  obtain ⟨n, fits⟩ := exists_fits D.Mc 0
  simp only [mul_zero, add_zero] at fits
  obtain ⟨R, cR, dR, lift⟩ := exists_lift Φ Λ (R := (T ∪ r.room ∪ (r.sites ∪ r.both.sites ∪ A.sites)) \ Λ.long.sites)
    (((t.union r.countable).union ((r.finite.union r.both.finite).union A.finite).countable).mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have name {e} (f : Fits (.N τ) D.Mc (Fin (n + 1)) e) := eventually_names_of_finite_support (Φ := Φ) (A := fun _ => (slide (Fin (n + 1)) r.both.toActs e).graph) r.both.finite
    fun _ => by rw [slide, graded]; exact r.both.on_op _ _ (f.pow X_mem_powerRing).graded.entries
  refine ⟨R, cR, dR, ?_⟩
  filter_upwards [moved, r.eventually_auxiliaryBasisMemField, eventually_countable_forall.2 fun a => eventually_names_of_finite_support Λ.both.finite (Λ.on_name a), name fits, name fits.zero]
    with x moved named names one zero P c e unit
  subst e
  obtain ⟨𝒴, hy, sy⟩ := x.F.exists_isLimit x.F.low.poly (fun _ => D.Y) fun _ => rfl
  obtain ⟨ℬ, hb, sb⟩ := x.F.exists_isLimit (x.F.width D.Mc).poly (fun _ => D.C) fun _ => rfl
  obtain ⟨𝒥, hj, j⟩ := exists_kron r.kron hy hb
  have f := fits.far (x := x)
  obtain ⟨b, cb, st⟩ := named.exists_basis hy
  obtain ⟨γ, hγ, mem⟩ := exists_smoothing (uniformiser unit hy) j st (cb.on r.on_b) (sy ▸ r.le) (sb ▸ d.mono_left fun _ m => .inl (.inr m))
  obtain ⟨w, hw, ew⟩ := f.exists_unitOn j pos
  obtain ⟨δ, eδ⟩ := f.exists_weight (uniformiser unit hy) j
  obtain ⟨z, hz, comm, gz, gq, cut⟩ := exists_scaling unit hb j f ew eδ
  obtain ⟨m⟩ := moved P c ((T ∪ r.room ∪ (r.sites ∪ r.both.sites ∪ P.frame.sites)) \ Λ.long.sites) (z * δ) (by clear * -; grind) gq
  have both := r.sites_both.le
  refine m.smoothed hγ (hw.mono ((hj.sites (nonempty_of_neBot (x.F.𝒰 : Filter x.F.I)).some).ge.trans both))
    (sb ▸ hz) (sb ▸ hz.on.comp (eδ ▸ ℬ.on_act (f.entries (equation_mem x.F unit)))) d comm cut ?_ gz fun p l => ⟨?_, fun _ => lift l⟩
  · rw [ew, ← r.thin_eq]; exact hj.act (f.entries_thin.submatrix ..)
  rw [mul_assoc _ z⁻¹, inv_mul_cancel_left]
  have le {S} (h : S ⊆ r.sites ∪ r.both.sites ∪ P.frame.sites) : S ⊆ (T ∪ r.room ∪ (r.sites ∪ r.both.sites ∪ P.frame.sites)) \ Λ.long.sites := by
    have := And.intro Λ.disjoint (apart D); clear * - this h d long both
    simp only [Set.subset_def, Set.disjoint_left] at *; grind
  exact mem f pos eδ ew (r.mem_ring copy named names (by simpa using ⟨one, zero⟩) fits unit (le fun _ m => .inl (.inr m)) (le fun _ => .inr) hy hj)
    (r.mem_units cb (le fun _ m => .inl (.inl m)) (by clear * -; grind) l)

end RankTwoForms.Integers.Series.Smooth
