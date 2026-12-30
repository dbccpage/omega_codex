import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.VanishingOrderAtPoint

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots Shrinks)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {Q : Problem K (m + 1) G} {R : Room L} {Y : Set (Pt (m + 1))} {ψ χ : Pt (m + 1) → ℝ} {q q' : ℕ} {S T : L.Fun} {e x : Bop K} {h θ θ' : ℝ}

omit [SteinbergRankThree.Datum] in
theorem exists_away {Z T W : Set Site} (z : Z.Countable) (t : T.Countable) (w : W.Countable) (d : Disjoint Z W) : ∃ g : Equiv.Perm Site, (∀ s ∈ Z, g s = s) ∧ g '' T ⊆ Wᶜ :=
  let ⟨g, C, far⟩ := exists_copies Unit z w t d
  ⟨(g ())⁻¹, fun s m => Equiv.Perm.inv_eq_iff_eq.2 (C.fix () s m).symm, image_subset_iff.2 fun s m r => (far ()).notMem_of_mem_left m ⟨_, r, by simp⟩⟩

instance : (generic c).NeBot := have := frequently_true_iff_neBot _ |>.1 (((gauss 2).over c).exists_affinoid.choose_spec.2.mono fun _ _ => trivial); (tendsto_generic (m := 2) c).neBot

theorem exists_factor {p : Bop K} (h : IsProj e) (k : IsProj p) (l : e.rank ≤ p.rank) : ∃ u v : Bop K, Deep 0 u ∧ Deep 0 v ∧ v * p * u = e := by
  obtain ⟨Z, z, o⟩ := p.exists_on
  obtain ⟨f, off, proj, r⟩ := Bop.exists_proj_rank (K := K) z (div_nonneg e.rank_nonneg p.rank_nonneg) (div_le_one_of_le₀ l p.rank_nonneg)
  obtain ⟨v, u, dv, du, vu, uv, -⟩ := h.exists_equiv (proj.mul k (off.commute o disjoint_compl_left)) (by
    rw [off.rank_mul o disjoint_compl_left, r, div_mul_cancel_of_imp fun n => (n ▸ l).antisymm e.rank_nonneg])
  exact ⟨u, v * f, du, dv.mul proj.deep, by rw [mul_assoc v, ← uv, ← mul_assoc, vu, mul_assoc, vu, h.idem]⟩

theorem Obeys.scale (o : Obeys A e q' ψ S) (d : Deep h x) (l : q ≤ h + q') (k : ∀ z, χ z ≤ h + ψ z) (lq : q ≤ q') : Obeys A e q χ (op x • S) :=
  ⟨⟨(o.1.1.smul (deep_iff_nnnorm_le_power.1 d.mono)).mono (region_mono lq) le_rfl, ((o.le.onto (region_mono lq)).smul x).weaken fun z _ => by grw [deep_iff_nnnorm_le_power.1 d, ← Leaf.pw_add, k]⟩, by rw [map_smul, o.cut]⟩

theorem Obeys.left (o : Obeys A R.cut q ψ S) (d : Deep 0 x) (k : x.On R.allᶜ) : Obeys A R.cut q ψ (L.left x S) := by
  have n := Bop.deep_zero_iff.1 d; have := R.sites; have := R.subset
  have a : x.On L.sitesᶜ := by sites
  have b : R.cut.On L.sitesᶜ := R.on_cut.mono (by sites)
  refine ⟨⟨(Stable.isSection ..).left o.1.1 a n, (Stable.le ..).left o.le a n⟩, ?_⟩
  rw [← Module.End.mul_apply, ← Setting.left_mul b a, (R.on_cut.commute k (by sites)).eq, Setting.left_mul a b, Module.End.mul_apply, o.cut]

theorem Obeys.sum {ι : Type*} {s : Finset ι} {S : ι → L.Fun} (h : ∀ i ∈ s, Obeys A e q ψ (S i)) : Obeys A e q ψ (∑ i ∈ s, S i) := Finset.sum_induction _ _ (fun _ _ => .add) .zero h

theorem mean_le {t : AffinoidFractionData b R A Y} {X : L.Listing (gauss m) {c}} {i} {u v : ℝ} (h : ∀ x, u * ((t.fractionData.cell x).read S).len θ ≤ v * ((t.fractionData.cell x).read T).len θ' ∨ ∀ j, x.2.1 ∉ X.piece j) :
    u * mean t X i S θ ≤ v * mean t X i T θ' := by
  simp only [mean, Finset.mul_sum, mul_div_assoc', mul_left_comm u, mul_left_comm v]
  refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((h _).resolve_right (· j (X.point_mem j).2)) ?_) (mul_pos R.pos t.fractionData.rank_pos).le
  have := X.covolume_pos; rw [Setting.Listing.share]; positivity

theorem mean_smul {t : AffinoidFractionData b R A Y} {X : L.Listing (gauss m) {c}} {i} (d : ‖x‖ ≤ 1) (l : θ ≤ θ') : mean t X i (op x • S) θ ≤ mean t X i S θ' := by
  simpa using mean_le (t := t) (i := i) (S := op x • S) (T := S) (θ := θ) (θ' := θ') (u := 1) (v := 1) fun _ => .inl (by
    rw [one_mul, one_mul, map_smul]; exact (Bop.deep_zero_iff.2 d).len_mul_right _)

theorem eventually_lists {s : Stock L b.home} {p : L.Listing (gauss m) {c} → Prop} (h : ∀ᶠ X in lists L {c}, p X) : ∀ᶠ X in stocked Y s c, p X.1 :=
  eventually_stocked (h.mono fun _ h _ _ _ => h)

theorem eventually_level {s : Stock L b.home} {w β a} (holds : A.Holds μ c) (k : ∀ᶠ y in generic c, baseWeightValuation y β + a = h) :
    ∀ᶠ X in stocked Y s c, ∀ j, ∀ z ∈ X.1.piece j, level w β a z = h ∧ z.base ∈ A.set μ := eventually_stocked <| lists_le <|
  (on_pieces (p := fun z => level w β (a - h) z = 0 ∧ z ∈ A.zone μ (coords m) 1) <|
    (generic_level (k.mono fun _ _ => by linarith)).and (generic_zone holds)).mono fun _ h _ _ _ j z i => (h j z i).imp (by rw [level, level]; intro; linarith) And.left

theorem exists_rack (s : Stock L b.home) {d} (pd : ∀ k, 0 < d k) : HoldsForStageData b A Q fun {R Y} _ => ∀ᶠ X in stocked Y s c, ∃ J : Rack X.1 d R.all R.cut,
    ∀ S, (J.read S).rank ≤ R.cut.rank * s.unit * c.volume m d := by
  have u0 := s.pos; have pv := volume_pos (m := m) pd c
  refine ⟨(s.unit * c.volume m d)⁻¹, by positivity, .of_forall fun _ Y _ _ R ⟨T, t₁, t₂, t₃, t₄⟩ small _ => .of_forall fun _ => eventually_stocked <|
    (eventually_rack pd u0).mono fun X rack _ unit _ => ?_⟩
  have := R.sites
  obtain ⟨J⟩ := rack unit T R.all R.cut (this.trans t₂) t₁ R.isSwap.left t₄ R.proj ((R.on_cut.inter t₃).mono (by sites)) (by grw [Finset.sum_singleton, small]; exact le_of_eq (by field_simp))
  exact ⟨J, fun S => by grw [← J.sum_read, Bop.rank_mul_le_left, J.rank_sum, unit, Finset.sum_singleton, mul_comm s.unit]⟩

theorem exists_frame {A₀ : Leaf.Annulus} (two : 2 ≤ m) (s : Stock L b.home) (pμ : 0 < μ) (holds : A₀.Holds (2 * μ) c) (e : 0 < ε) : ∃ g ∈ Ioc 1 2, ∃ M > 0,
    ∀ {A : Leaf.Annulus} {ν : ℝ}, 0 < ν → A.Holds ν c → A₀.set 0 ⊆ A.set ν → ∀ (Q : Problem K (m + 1) G) {w θ β a h x}, 0 < w → 0 < θ → β c = x → M * θ ≤ x → (∀ r, β r < 0 → A.Misses r) →
      (∀ r ≠ c, β r ≠ 0 → A₀.Misses r ∨ ∀ y ∈ A₀.set 0, ‖y - r.centre‖₊ ≤ Leaf.pw r.depth) → (∀ᶠ y in generic c, baseWeightValuation y β + a = h) →
      HoldsForStageData b A Q fun {R Y} t => ∀ᶠ q in atTop, ∀ᶠ X in stocked Y s c, ∃ J : Rack X.1 (girth g w x) R.all R.cut, letI v := R.cut.rank * s.unit * (w ^ (2 * m) * x)
        (∀ S : L.Fun, Obeys A R.cut q (level w β a) S → (J.read S).len (h + θ) ≤ (1 + ε) * v * (mean t X.1 X.2 S (h + θ) + ε * θ)) ∧
        ∀ {Z : Set Site}, Z.Countable → Disjoint R.all Z →
        ∀ e : Bop K, IsProj e → e.On R.all → e.rank ≤ (1 - ε) * v → ∃ (F : L.Fun) (z : Bop K), Obeys A R.cut q (level w β a) F ∧ F.On Zᶜ ∧ op e • F = F ∧
          Deep (-(h + ε * θ)) z ∧ z * J.read F = e := by
  obtain ⟨g, hg, M, M0, lower⟩ := exists_lower two s pμ holds e
  refine ⟨g, hg, M, M0, fun {A ν} pν wide inside Q w θ β a h x w0 t0 eq big nef flat high => ?_⟩
  subst eq
  refine (lower pν wide inside Q (a := a - h) w0 t0 big nef flat (high.mono fun _ _ => by linarith)).mono fun {R Y} t dZ lower => ?_
  obtain ⟨k, lk⟩ := exists_nat_ge |h|
  obtain ⟨lo, hi⟩ := abs_le.1 lk
  filter_upwards [eventually_ge_atTop (t.quality + k)] with q lq
  filter_upwards [lower (q + k) (by omega)] with X ⟨J, _, ⟨F, ripe, on, cut, count⟩, lower⟩
  refine ⟨J, fun S o => ?_, fun {Z} cZ dis e pe oe rank => ?_⟩
  · have := o.scale (q := t.quality) (χ := level w β (a - h)) (.power (-h)) (by grw [← lq]; push_cast; linarith) (fun _ => by rw [level, level]; linarith) (by omega)
    simpa only [mean, map_smul, op_smul_eq_mul, len_mul_power, sub_neg_eq_add, add_comm θ] using lower _ this.1 this.2
  obtain ⟨y, dy, proj, -, r, -⟩ := (J.read F).exists_right_inverse (ε * θ)
  obtain ⟨u, v, du, dv, uv⟩ := exists_factor pe proj (by linarith)
  obtain ⟨W, cW, oW⟩ := (y * u).exists_on
  obtain ⟨p, fix, far⟩ := exists_away R.isSwap.left cW cZ dis
  replace uv : p • v * (J.read F * p • (y * u)) = e := by rw [← (J.on_read on .rfl).fixed fix, ← smul_mul', ← smul_mul', ← mul_assoc _ y, ← mul_assoc, uv, oe.fixed fix]
  refine ⟨op (p • (y * u) * (Bop.power K (h + ε * θ) * e)) • F, (Bop.power K (h + ε * θ))⁻¹ * p • v,
    Obeys.scale (h := h) ⟨ripe, cut⟩ (((dy.mul du le_rfl).perm p).mul ((Deep.power _).mul pe.deep le_rfl)) (by push_cast; linarith) (fun _ => by rw [level, level]; linarith) (by simp),
    (on.mono (by sites)).smul ((((oW.perm p).mono far).mul ((Bop.on_power ..).mul (oe.mono (by sites)))).mono subset_union_left),
    by simp only [smul_smul, ← op_mul, mul_assoc, pe.idem], (Deep.power_inv _).mul (dv.perm p), ?_⟩
  rw [map_smul, op_smul_eq_mul, ← mul_assoc (J.read F), mul_assoc _ (p • v), ← mul_assoc (p • v), uv, ← (Stokes.commute_power _ e).left_comm, Units.inv_mul_cancel_left, pe.idem]

end SteinbergForms.Filling.Chow
