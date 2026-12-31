import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.CountableConditions
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.LargePlaces
import Gln.GaussianModel.MaassForms.Reduction.Primes.Main

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Galois GaussianFoundations.Integers Filter Setting Ground Topology MeasureTheory Pascal
open RankTwoForms.Planes (Adm Width)
variable [Ground] {D : ℕ} (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar] [Transfer.Rational A] {s : Set F} {m : τ → ℕ} {b : ℝ}

theorem ae_needed (c : s.Countable) : ∀ᵐ v, IsTame v (needed D A (tame s)) :=
  have k (φ : F →+* Ops) := (isSeparable_tame c).image (AddMonoidHomClass.isometry_of_norm φ (GaussianCohomology.Neumann.norm_map φ)).continuous
  ae_isTame ((k toOps.toRingHom).union ((k embed).union (exists_jets D A).choose_spec.1))

theorem theta_mem (t) : Θ.field (Θ.A t) := (fieldOf_le.1 le_rfl).2 t

theorem num_fixed {x} (h : Adm x) (g : Laurent.Sym) : g • asOp (num matrices x) = asOp (num matrices x) :=
  (Laurent.Op.lies_iff.2 (graph_asOp _ ▸ RankTwoForms.Planes.Frame.on_scalar _ h)).fixed (by simp)

theorem ae_order {x} (h : Adm x) : ∀ᵐ v, HasValue (val v) (num matrices x) 0 → tail (im (num matrices x)) v 0 = 1 := by
  obtain ⟨_, _, k⟩ := Tame.num (W := matrices) h
  filter_upwards [ae_tail_zero (im (num matrices x))] with v e z
  rw [e, share, im, Places.image_map, image_sheaf v k.bundle_graph₃, hasValue_zero_iff.1 z]; simp

theorem ae_root (h : Grows m b) (co : ∀ᶠ i in τ.𝒰, D.Coprime (m i)) :
    ∀ᵐ v, ActsAt v (away D) → HasValue (val v) (num matrices (m ·)) 0 → ∃ ρ : Root D v, m =ᶠ[τ.𝒰] ρ.m := by
  obtain ⟨_, _, k⟩ := Tame.num (W := matrices) h.adm
  have e : m =ᶠ[τ.𝒰] fun i => if D.Coprime (m i) then m i else 1 := co.mono fun _ c => (ite_eq_left c).symm
  have same := num_congr (W := matrices) h.adm (e.fun_comp Nat.cast)
  have full : Sheaf.sat (im (num matrices (m ·))) = ⊤ := by
    simpa [im, k.bundle_graph₃, ← Lin.Sub.relImage_top] using! (Lin.Map.injective_iff_surjective (num matrices (m ·)) rfl |>.trans (Lin.Map.surjective_iff _)).1 (h.injective (α := Unit))
  filter_upwards [ae_order h.adm, ae_tendsto_tail (im (num matrices (m ·)))] with v one lim acts z
  refine ⟨⟨fun i => if D.Coprime (m i) then m i else 1, fun i => by split <;> simp [h.pos], ⟨b + 1, ?_⟩, fun _ => by split; exacts [‹_›, by simp], acts, same ▸ one z ▸ one_pos,
    same ▸ ((eventually_ge_atTop 0).and (lim.eventually_lt_const (by simp [sheafCorank, full]))).exists⟩, e⟩
  filter_upwards [e, h.lim.eventually_le_const (lt_add_one b)] with i e l
  rwa [← e, ← Real.log_le_iff_le_exp (mod_cast h.pos i), ← div_le_iff₀ (mod_cast τ.N_pos i)]

theorem Root.eventually_root {v} (ρ : Root D v) {t : ℝ} (pos : 0 < t) : ∀ᶠ j : ℕ in atTop, ∀ m : τ → ℕ, (∀ i, 0 < m i ∧ D.Coprime (m i)) → (m · ^ (j + 1)) =ᶠ[τ.𝒰] ρ.m →
    ∃ ρ : Root D v, ρ.m = m ∧ tail (im (asMap ρ.π.1)) v t < 1 := by
  obtain ⟨⟨c, -, l⟩, C, le⟩ := And.intro ρ.finite ρ.le
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop c] with j big m h e
  replace le : ∀ᶠ i in τ.𝒰, m i ≤ Real.exp (C * τ.N i) := (le.and e).mono fun i h => h.1.trans' (mod_cast (Nat.le_self_pow j.succ_ne_zero _).trans h.2.le)
  have adm : Adm fun i => (m i : Qbar) := by simpa using Adm.int (n := (m ·)) (C := C) (by simpa using le)
  have pow (n : ℕ) : Adm (m · ^ n) ∧ num matrices (m · ^ n) = num matrices (m ·) ^ n :=
    n.rec (by simp [num_one, Adm.const]) fun n h => by simp only [pow_succ, h.1.mul adm, num_mul h.1 adm, h.2, and_self]
  have key {t} (p : 0 ≤ t) := tail_pow (x := asOp (num matrices (m ·))) (ρ.acts.mem _ (entries_smul adm) (by simp [Matrix.one_apply, apply_ite (· ∈ away D)])) (num_fixed adm) p j
  rw [← map_pow, ← (pow _).2, num_congr (y := (ρ.m ·)) (pow _).1 (e.mono fun _ e => mod_cast e)] at key
  have small := (key pos.le).symm.trans_lt ((antitone_tail _ v (by linarith)).trans_lt l)
  exact ⟨⟨m, (h · |>.1), ⟨C, le⟩, (h · |>.2), ρ.acts, ρ.zero.trans_eq (by simpa using key le_rfl), t, pos.le, small⟩, rfl, small⟩

theorem ae_frobenius {P : Nat.Primes → L.Place → Prop} (h : ∀ᶠ p in cofinite, ∀ᵐ v, 0 < order (matrices.splitting.div p) v → P p v) : ∀ᶠ x in Ground.frobenius, P x.1.1 x.1.2 :=
  tendsto_place.eventually (p := fun x => P x.1 x.2) (primes_eq ▸ likely_order_pos.mp (likely_of_ae (h.mono fun _ h => (withDensity_absolutelyContinuous ..).ae_le h)))

theorem goodPlaceFilter_frobenius (pos : 0 < D) (c : s.Countable) : GoodPlaceFilter D (Ground.frobenius ×ˢ (⊤ : Filter ℕ)) (·.1.1.2) A s fun x => x.1.2 ^ x.2 := by
  have loss : Lossless Ground.frobenius (fun x => val x.1.2) Integral.formulas := fun _ _ _ _ a b => (lossless_likely a b).comp tendsto_place
  refine ⟨fun _ _ _ _ a b => (loss a b).comp tendsto_fst, ?_, ?_, fun u η p => ?_⟩
  · have mem (t) := galExt.le (theta_mem t)
    have large := eventually_frobenius.and ((loss.closure (mem 0) (mem 1)).eventually_const_lt (dist_pos.2 (Θ.cover.injective_theta.ne zero_ne_one)))
    refine ⟨_, inferInstance, le_inf (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite.comp (tendsto_fst_likely.comp (tendsto_place.comp tendsto_fst))).le_comap
      (le_principal_iff.2 (large.prod_inl _)), fun ι _ X Y x y => tendsto_order.2 ⟨fun t l => ?_, fun t l => .of_forall fun _ => ((val _).dist_le ..).trans_lt l⟩⟩
    refine eventually_inf_principal.2 (((Maass.Reduction.LargePrimes.out Θ.cover x y (ε := (dist X Y - t) / 3) (by linarith)).comap _).mono fun ⟨⟨⟨p, v⟩, z⟩, _⟩ h ⟨⟨e, fix⟩, n⟩ => ?_)
    have := h p.2 _ (point v) (Flow.line.real (Real.log p)) (fun _ _ _ _ => val_inf v) ⟨_, _, dist_pos.1 n⟩ (by simp) (fun _ _ B m => .trans (congrArg (val v ·) <|
      (fieldOf_ext _ (flow (Real.log p)) le_rfl galExt.le (fun n => (Θ.cover.act.const _ n).trans ((flow_spec (galExt.le (Θ.constants_le n))).2.2 _ |>.2.1 n).symm)
        (fun t => (Θ.cover.act_theta ..).trans (by simp [flow_theta])) m).trans (e ▸ congrArg (flow _ ·) ((galExt.fixed_iff.1 m).2 _).symm)) (fix (galExt.le m))) 1
    rw [Θ.cover.act.one_apply x, Θ.cover.act.one_apply y, point_apply, point_apply] at this
    simp only [dist_eq_two_mul_excess, Spec.rk_eq] at l this ⊢; linarith
  · filter_upwards [(eventually_frobenius.and (ae_frobenius (.of_forall fun _ => (ae_needed (D := D) A c).mono fun _ h _ => h))).prod_inl _] with x h using ⟨h.1.2.pow _, h.2⟩
  have root := ae_frobenius (P := fun p v => D.Coprime p ∧ ∃ ρ : Root D v, (p.1 ^ τ.N ·) =ᶠ[τ.𝒰] ρ.m) <| (Motives.eventually_primes_iff.2 (eventually_coprime pos)).mono fun p co => by
    filter_upwards [(part_away co).ae_value, ae_vanishes p, ae_root (D := D) (Grows.pow (τ := τ) p.2.pos 1) (.of_forall fun _ => co.pow_right _)] with v a z r o
    simp only [one_mul] at r; exact ⟨co, r (actsAt_of (a o)) (z o)⟩
  filter_upwards [(eventually_frobenius.and (root.and (congruent_frobenius u))).prod_inl _] with ⟨⟨⟨q, v⟩, z⟩, n⟩ ⟨⟨e, _⟩, ⟨co, ρ, m⟩, O, acts, cong⟩
  dsimp only at *
  refine ⟨⟨q ^ n, pow_pos q.2.pos _⟩, by rw [map_pow, modulus_apply, e, Real.exp_log (mod_cast q.2.pos)]; simp, fun t t0 => ?_⟩
  obtain ⟨j, h, small⟩ := ((ρ.eventually_root t0).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos p))).exists
  obtain ⟨σ, e, l⟩ := h (fun i => q ^ (τ.N i / (j + 1))) (fun _ => ⟨pow_pos q.2.pos _, co.pow_right _⟩)
    (.trans ((Ground.dvd j.succPNat).mono fun i d => (pow_mul ..).symm.trans (congrArg _ (Nat.div_mul_cancel d))) m)
  refine ⟨σ, .inr l, fun a k _ => ?_⟩
  have mem := Raises.mem (cong a k n); obtain ⟨b, c, d, k⟩ := cong a k n
  obtain ⟨g, k⟩ := exists_expand (A := O) (a := ⟨a, mem⟩) (b := ⟨_, b⟩) q.2 n ⟨⟨c, d⟩, Subtype.ext (sub_eq_of_eq_add' k)⟩
  refine ⟨O, _, _, _, g, (τ.N · / (j + 1)), acts, rfl, rfl, k, fun _ => .inr (by simp [e]), ?_⟩
  filter_upwards [((Width.N τ).tendsto_cast.const_mul_atTop (half_pos p)).eventually_ge_atTop 1] with i (l : _ ≤ _ * (τ.N i : ℝ))
  grw [Nat.cast_div_le, Nat.cast_succ, div_eq_mul_one_div, small]; linarith only [l]

theorem exists_finite_family (pos : 0 < D) (c : s.Countable) {U : ℕ → (PrimePlace L × Z) × ℕ → Prop} (large : ∀ t, ∃ᶠ x in Ground.frobenius ×ˢ ⊤, U t x) :
    ∃ x : ℕ → _, (∀ t, U t (x t)) ∧ Nonempty (Family D A s (x · |>.1.1.2) fun t => (x t).1.2 ^ (x t).2) := (goodPlaceFilter_frobenius A pos c).exists_family c large

theorem exists_steps : ∃ C : Set (ℝ × Mark), C.Countable ∧ Θ.field ≤ invariants (constants L) fun m : C => lines matrices m := by
  choose α _ l m K k d using fun (q : ℚ) (n : ℕ) => exists_eval ((invariants_apply ..).1 (theta_le (theta_mem q))) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  obtain ⟨C, c, mem⟩ : ∃ C : Set (ℝ × Mark), C.Countable ∧ ∀ q n a, m q n a ∈ C :=
    ⟨.range fun x : Σ q n, α q n => m _ _ x.2.2, Set.countable_range _, fun q n a => ⟨⟨q, n, a⟩, rfl⟩⟩
  refine ⟨C, c, fieldOf_le.2 ⟨le_invariants, fun t => (invariants_apply ..).2 ?_⟩⟩
  have cl : IsClosed {X : L.Sub Unit | Pascal.formulas (constants L) (fun m : C => lines matrices m) X} := closed_formulas _ _ _
  refine Rat.denseRange_cast.induction_on t (cl.preimage (base.isometry.continuous.comp Θ.code.uniformContinuous.continuous)) fun q =>
    cl.closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨n, h⟩ := exists_nat_one_div_lt p
  exact ⟨_, formulas_eval (k := constants L) (A := fun m : C => lines matrices m) (l q n) (fun a => ⟨_, mem q n a⟩) (k q n), (d q n).trans h⟩

theorem exists_giant_family (pos : 0 < D) (c : s.Countable) {P : L.Place → Prop} (ae : ∀ᵐ v, P v) {U : ℕ → L.Place × Z → Prop} (large : ∀ t, ∀ᶠ x in good, U t x) :
    ∃ v, (∀ t, U t (v t, 1) ∧ P (v t) ∧ Remote matrices (v t) ∧ ∃ r < 1, IsLargePrimePlace (v t) r) ∧ Nonempty (Family D A s v fun _ => 1) := by
  classical
  choose x big v typ remote band near using fun i : Finset (ℝ × Mark) × ℕ => ((eventually_ge_atTop (i.2 : ℝ)).and (eventually_generic_place matrices
    (P := fun v => P v ∧ IsTame v (needed D A (tame s)) ∧ Nonempty (Root D v)) (fun m b h => by
      filter_upwards [ae, ae_needed (D := D) A c, ae_root h.toGrows ((h.coprime pos).mono fun _ => .symm)] with v p t r remote z using ⟨p, t, (r (remote.actsAt _) z).nonempty⟩)
    i.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2)))).exists
  have loss {μ : Type} (e : μ → ℝ × Mark) {f} (mem : ∀ a, ∀ᶠ i : Finset _ × ℕ in f, e a ∈ i.1) (far : Tendsto Prod.snd f atTop) :
      Lossless f (fun i => val (v i)) (Pascal.formulas (constants L) (lines matrices <| e ·)) := lossless_formulas (fun _ => exact_val _) fun α _ l m K k => by
    have lim := ((tendsto_finiteLine matrices (fun a => part (l a) (site (e (m a)).1)) scaleOf (fun a => (e (m a)).2) k).comp
      (tendsto_atTop_mono big (tendsto_natCast_atTop_atTop.comp far))).congr_dist <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
        ((eventually_all.2 (mem <| m ·)).mono fun i h => near i _ scaleOf _ k (by simpa using h))
        (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp far).const_mul (Nat.card α : ℝ))
    have e v := meet_point (l := l) (A := (lines matrices <| e <| m ·)) (K := K) (point v)
    simp only [point_apply] at e; simp only [loss, ← e, tendsto_sub_nhds_zero_iff]
    simpa only [lines, map_along (f := (val _ ·)) (val_perm _ · _), meet_leg, scaleOf_part] using lim
  have mem (a) : ∀ᶠ i : Finset (ℝ × Mark) × ℕ in atTop ×ˢ atTop, a ∈ i.1 := by simpa using (eventually_ge_atTop ({a} : Finset _)).prod_inl (atTop : Filter ℕ)
  have all := loss id mem tendsto_snd
  obtain ⟨C, count, le⟩ := exists_steps; have := count.to_subtype
  have supply : GoodPlaceFilter D (atTop ×ˢ atTop) v A s fun _ => 1 := ⟨all, ⟨_, inferInstance, le_inf (le_iInf fun a : C => le_principal_iff.2 (mem a)) tendsto_snd.le_comap, fun _ _ X Y a b => by
    simpa only [map_along (f := (val _ ·)) (val_perm _ · _), Emb.dist_eq] using loss (μ := C) (↑) (fun a => mem_inf_of_left (mem_iInf_of_mem a (mem_principal_self _)))
      (tendsto_inf_right tendsto_comap) (le a) (le b)⟩, .of_forall fun i => ⟨fixes_one .., (typ i).2.1⟩,
    fun _ η p => .of_forall fun i => ⟨1, by simp, fun _ _ => ⟨(typ i).2.2.some, .inl rfl, fun a _ m => by simpa using Root.congruent_self _ p m⟩⟩⟩
  obtain ⟨u, h, f⟩ := supply.exists_family c fun t => (eventually_map.1 ((large t).filter_mono (le_good (isGood_of_lossless_remote all fun i => ⟨remote i, band i⟩)))).frequently
  refine ⟨_, fun t => ⟨h t, (typ _).1, remote _, ?_⟩, f⟩
  obtain ⟨a, p, k⟩ := band (u t)
  obtain ⟨r, m, k⟩ := k.exists_ratio (remote _)
  exact ⟨r, by linarith only [m.2], p.trans_le m.1, fun δ p => by simpa [Pascal.primeIntervalProduct] using (vanishesAt_iff admissible_primeIntervalProduct).2 (k δ p)⟩

open GaussianCohomology in
theorem Root.exists_residue {v} (ρ : Root D v) : ∃ (N : NeumannAlg Qbar) (φ : ρ.O →ₐ[Qbar] N), φ (Hat.of ρ.π) = 0 ∧ ∀ x, ‖φ (Hat.of x)‖ = 1 - tail (im (asMap x.1)) v 0 := by
  choose N φ _ h using fun n : ℕ => exists_depth v (Nat.one_div_pos_of_nat (n := n))
  have lim {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β (integralOperators₂ v)) : Tendsto (fun n => mrank (m.map (φ n))) atTop (𝓝 (Nat.card α - tail (im (ofMatrix m)) v 0)) := by
    have := ((hasDerivWithinAt_lenTo (im (ofMatrix m)) v le_rfl).Ioi_of_Ici |> (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
    exact this.congr (by simp [h, slope_def_field])
  have k (n) := isMatrixRank_mrank.comap (φ n)
  obtain ⟨R, ψ, e⟩ := exists_neumann_of_rank Qbar (A := integralOperators₂ v) (r := fun α _ _ _ m => Nat.card α - tail (im (ofMatrix m)) v 0)
    ⟨fun a b c => le_of_tendsto_of_tendsto' (lim _) (lim _) fun n => (k n).mul_le a b c, fun a b => tendsto_nhds_unique ((lim _).congr fun n => (k n).blocks a b) ((lim a).add (lim b))⟩
    (fun _ _ _ => tendsto_nhds_unique (lim 1) (by simp)) fun a b => le_of_tendsto_of_tendsto' ((lim a).add (lim b)) ((lim _).const_add _) fun n => by
      rw [Matrix.map_mul]; exact mrank_sylvester ..
  replace e (x) : ‖ψ x‖ = 1 - tail (im (asMap x.1)) v 0 := by simpa [mrank_unique, ofMatrix_unit] using e (.of fun _ _ : Unit => x)
  have z : ψ ρ.π = 0 := Neumann.eq_zero (by rw [e, (ρ.pure 0).resolve_left ρ.zero.ne', sub_self])
  obtain ⟨χ, l⟩ := Hat.exists_lift (k := Qbar) (π := ρ.π) ψ.toRingHom (n := 1) (by rwa [pow_one])
  exact ⟨R, ⟨χ, fun c => (l (algebraMap _ _ c)).trans (ψ.commutes c)⟩, (l _).trans z, fun x => (congrArg _ (l x)).trans (e x)⟩

end GaussianVarieties.Integral
