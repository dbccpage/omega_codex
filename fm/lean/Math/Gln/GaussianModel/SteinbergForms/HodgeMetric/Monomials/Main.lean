import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.TwoCorners

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac Monomials
open Filling.Divisor (poles deg)
open scoped MatrixGroups

theorem Monomials.lies_of_apart {α : Type} [MulAction Laurent.Sym α] {x : α} {U : Set Site} : x ⫫ ((↑) : U → Site) → Lies Uᶜ x
  | ⟨_, o, T, l, c, h⟩ => o.mono fun s m k => by
    classical
    obtain ⟨t, n⟩ := (Set.ne_univ_iff_exists_notMem (insert s T)).1 fun e => Set.not_countable_univ (e ▸ c.insert s)
    have := congrFun (h (.swap s t) fun x a => Equiv.swap_apply_of_ne_of_ne (fun e => l a (e ▸ m)) fun e => n (.inr (e ▸ a))) ⟨s, k⟩
    exact n (.inl (by simpa using this))

theorem Monomials.exists_coupling {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {e : J → I → ℝ} {r : ℝ} (p : 0 ≤ e) (nn : 0 ≤ r) (d : ∀ j, ∑ i, e j i = r) :
    ∃ c : (J → I) → ℝ, 0 ≤ c ∧ ∑ s, c s = r ∧ ∀ j i, ∑ s with s j = i, c s = e j i := by
  obtain rfl | ne := eq_or_ne r 0
  · exact ⟨0, le_rfl, by simp, fun j i => by simp [(Fintype.sum_eq_zero_iff_of_nonneg (p j)).1 (d j)]⟩
  refine ⟨fun s => r * ∏ j, e j (s j) / r, fun s => mul_nonneg nn (Finset.prod_nonneg fun j _ => div_nonneg (p ..) nn), ?_, fun j i => ?_⟩
  · rw [← Finset.mul_sum, ← Fintype.prod_sum fun j i => e j i / r]; simp [← Finset.sum_div, d, ne]
  rw [← Finset.mul_sum, ← Fintype.piFinset_univ, ← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq (fun _ => (.univ : Finset I)) j (Finset.mem_univ i),
    ← Finset.prod_univ_sum _ fun j i => e j i / r, Fintype.prod_eq_single j fun k h => by simp [h, ← Finset.sum_div, d, ne]]
  simp [mul_div_cancel₀ _ ne]

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ P J : Type} [Group Γ]
  {Q : Subring (Frac Y 𝒰)} {D D' : Filling.Divisor n} {m m' : J → Filling.Divisor n} {f q : Frac Y 𝒰}

theorem monomial_apply (e) : monomial e = ∑ k, ∑ i : Fin n, .single (.coord k i) (e k i) := by simp [monomial]

@[simp] theorem deg_monomial (e : Fin 2 → Fin n → ℝ) (k) : deg (monomial e) k = ∑ i, e k i := by fin_cases k <;> simp [monomial_apply]

theorem Frac.exists_gauss (T : Y.Toric Γ) (d : deg D = 0) : ∃ z ∈ S Y 𝒰 D, IsGauss z :=
  have ⟨_, m, s, _⟩ := exists_scalar 𝒰 T d (1 : Frac Y 𝒰)
  have ⟨_, k, v⟩ := exists_val Y 𝒰 (Y.gauss.height D)
  ⟨_, mul_S m k, s.hasVal.mul v⟩

theorem HasMonomials.change (T : Y.Toric Γ) (h : HasMonomials Q D m) (d : deg D' = deg D) : HasMonomials Q D' m :=
  have ⟨q, u, h⟩ := h
  have ⟨x, mx, g⟩ := exists_gauss (𝒰 := 𝒰) (D := D' - D) T (by simp [d])
  ⟨x * q, g.unit.mul u, fun j => (h j).imp fun t ⟨r, a, _, b, c, e⟩ => mul_assoc x q t ▸ ⟨r, mul_S mx a, _, mul_S mx b, g.mul c, e.left g.above⟩⟩

theorem HasMonomials.mul [Finite J] (s : ∀ g : Laurent.Sym, ∀ x ∈ Q, g • x ∈ Q) : HasMonomials Q D m → HasMonomials Q D' m' → HasMonomials Q (D + D') (m + m') := by
  rintro ⟨q, u, h⟩ ⟨q', u', h'⟩
  choose t r a z b c e using h
  choose t' r' a' z' b' c' e' using h'
  obtain ⟨g, d⟩ := exists_apart_copy q' t
  refine ⟨q * g • q', u.mul (by simpa), fun j => ⟨t j * g • t' j, mul_mem (r j) (s g _ (r' j)), ?_⟩⟩
  rw [(MeanField.commute (d.symm.apply j).symm).mul_mul_mul_comm, ← smul_mul']
  have k := smul_sub g _ (z' j) ▸ (e' j).smul g
  exact ⟨mul_S (a j) (smul_S g (a' j)), _, mul_S (b j) (smul_S g (b' j)) (by rw [Pi.add_apply]; abel), (c j).mul ((c' j).smul g),
    ((e j).right (k.above ((c' j).smul g).above)).trans (k.left (c j).above)⟩

variable [n.AtLeastTwo]

theorem IsNarrow.exists_exact (h : IsNarrow Q f) (closed : ∀ {x : ℕ → Frac Y 𝒰}, (∀ k, x k ∈ Q) → ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ x ∈ Q) :
    ∃ z ∈ Q, z ∈ S Y 𝒰 0 ∧ IsGauss (f⁻¹ * z) := by
  choose z r lo hi c mc rank m using fun k : ℕ => h _ (Nat.one_div_pos_of_nat (n := k))
  have null := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨κ, r, g, l, u, mc, m, e⟩ := ((closed r).and ((diag_gauss null lo hi).and ((diag_const_mul f⁻¹ z).and ((le_norm_diag rank).and
    ((diag_form (D := 0) (x := c) null (by simpa only [zero_add])).and ((diag_form (D := 0) (x := fun k => z k * c k) null (by simpa only [zero_add])).and (diag_mul z c))))))).exists
  rw [← isUnit_iff_norm] at u
  exact ⟨_, r, by simpa [e, mul_assoc, mul_inv u] using mul_S m (inv_S mc u (by simp)) rfl, l ▸ g⟩

namespace Mapped.Flat
variable {G : DimGroup} [MulAction G P] {V : Variety K G P} [V.Generating] {T : Y.Toric Γ} {v : V.Var} {φ : Mapped T v}
  {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} (flat : φ.Flat h Q) (rat : φ.IsRationals Q) {ρ : φ.Hodge h} (o : ρ.Onto) (F : T.Flags)
include flat rat o F

theorem corners {Ψ : Width} (p : 0 ≤ Ψ) : HasMonomials Q (corner 1 Ψ) fun w : SL(n, ℤ) => corner w Ψ := by
  have nn (w : SL(n, ℤ)) : 0 ≤ corner w Ψ := corner_eq w ▸ Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.2 (p k)
  have : Nominal (Y.sites → Site) := have := Y.countable.to_subtype; ⟨fun z => ⟨_, by simp, Set.countable_range z, fun _ h => funext fun s => h _ ⟨s, rfl⟩⟩⟩
  obtain ⟨L, q, t, a, off⟩ := o.exists_section F (nn 1) ((↑) : Y.sites → Site)
  refine ⟨q, a.iso.unit, fun w => ?_⟩
  obtain ⟨Λ, c, e, b, d⟩ := o.exists_cosection F (nn w) (L, q, ((↑) : Y.sites → Site))
  split_apart
  have i := b.iso.mul a.iso (by separate)
  obtain ⟨γ, mγ, uγ, _⟩ := o.exists_unit i (by simp) (z := ((↑) : Y.sites → Site)) (by separate)
  obtain ⟨z, mz, gz⟩ := exists_gauss (𝒰 := 𝒰) (D := corner 1 Ψ - corner w Ψ) T (by simp)
  have hom : e * γ ∈ φ.Hom 1 L := (φ.data h).comp ((φ.data h).twist b.hom a.iso.isLine (by separate) rfl (one_mul _).symm) mγ
  have mu : (c * q * γ)⁻¹ * z ∈ S Y 𝒰 0 := mul_S (inv_S (i.mult γ mγ) (i.unit.mul uγ) (by simp)) mz
  have uu := (isUnit_inv (i.unit.mul uγ)).mul gz.unit
  have tiny : Tiny (q * (e * γ) * ((c * q * γ)⁻¹ * z) - z) := by
    rw [left_comm q e, mul_assoc c, inv_mul_rev b.iso.unit (a.iso.unit.mul uγ), mul_assoc e, mul_assoc _ c⁻¹, mul_inv_left (a.iso.unit.mul uγ), ← mul_assoc]
    simpa using b.tiny.right gz.above
  generalize (c * q * γ)⁻¹ * z = u at mu uu tiny
  have k := exists_cornered_of_atCorner (w := 1) (w' := w) o F a.iso (height_corner 1 T) (φ.hom_rational a.hom) (φ.hom_rational hom) (b.unit.mul uγ) mu
    ⟨a.iso.mult t a.hom, 1, by simpa using exact_le one_exact, .one, a.tiny⟩ ⟨mul_S (a.iso.mult _ hom) mu, z, by simpa, gz, tiny⟩
  obtain ⟨x, r, mx, g⟩ := (flat _ _ k (lies_of_apart (by separate))).exists_exact rat.diag
  replace g : IsGauss (u⁻¹ * x) := by
    simpa only [inv_mul_rev (isUnit_inv k.unit) uu, mul_assoc u⁻¹, inv_mul_left (isUnit_inv k.unit)] using (k.gauss.inv (q := 0)).mul (r := 0) g
  exact ⟨e * γ * x, mul_mem (rat.le (φ.hom_rational hom)) r, mul_assoc q .. ▸ mul_S (a.iso.mult _ hom) mx, _, mul_S mz (mul_S (inv_S mu uu (by simp)) mx rfl), gz.mul g,
    by simpa only [mul_assoc, mul_inv_left uu] using tiny.right g.above⟩

theorem hasMonomials [Finite J] {e : J → Fin 2 → Fin n → ℝ} (p : 0 ≤ e) (d : ∀ j k, ∑ i, e j k i = deg D k) : HasMonomials Q D (monomial <| e ·) := by
  classical
  have := Fintype.ofFinite J
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J
  · exact ⟨1, isUnit_one, isEmptyElim⟩
  have one (k) (s : J → Fin n) {r} (p : 0 ≤ r) : HasMonomials Q (.single (.pole n k) r) fun j => .single (.coord k (s j)) r := by
    obtain ⟨q, u, a⟩ := flat.corners rat o F (Ψ := Pi.single k r) (Pi.single_nonneg.2 p)
    exact ⟨q, u, fun j => have ⟨w, e⟩ := exists_weyl k (s j); by simpa [corner, e] using a w⟩
  let N : AddSubmonoid (Filling.Divisor n × (J → Filling.Divisor n)) :=
    ⟨⟨{x | HasMonomials Q x.1 x.2}, HasMonomials.mul rat.smul⟩, by simpa [Pi.zero_def] using one 0 0 le_rfl⟩
  choose c nn sum margin using fun k => exists_coupling (e := (e · k)) (p · k) (d j k ▸ Finset.sum_nonneg fun i _ => p j k i) (d · k)
  have : HasMonomials Q _ _ := N.sum_mem (t := .univ) fun k _ => N.sum_mem (t := .univ)
    (f := fun s : J → Fin n => (.single (.pole n k) (c k s), fun j => .single (.coord k (s j)) (c k s))) fun s _ => one k s (nn k s)
  simp only [Prod.fst_sum, Prod.snd_sum, ← Finsupp.single_finsetSum, sum, ← Divisor.poles_apply] at this
  convert this.change T (D' := D) (by simp) with j
  simp only [monomial_apply, Finset.sum_apply, ← margin, Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun k _ => .trans ?_ (Finset.sum_fiberwise _ (· j) _)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (by simp +contextual)

theorem exists_unit {e : Fin 2 → Fin n → ℝ} (d : ∀ k, ∑ i, e k i = 0) : ∃ z ∈ S Y 𝒰 (monomial e), IsGauss z ∧ ∃ t ∈ Q, Tiny (t - z) := by
  have eq (k) : ∑ i, e⁻ k i = ∑ i, e⁺ k i := (sub_eq_zero.1 (by rw [← Finset.sum_sub_distrib, ← d k]; simp)).symm
  obtain ⟨q, u, k⟩ := flat.hasMonomials rat o F (D := monomial e⁺) (e := fun b => bif b then e⁺ else e⁻)
    (by rintro (_ | _); exacts [negPart_nonneg e, posPart_nonneg e]) (by rintro (_ | _) k <;> rw [deg_monomial]; exacts [eq k, rfl])
  obtain ⟨⟨s, rs, -, x, mx, gx, a⟩, t, rt, -, y, my, gy, b⟩ := And.intro (k true) (k false)
  have g := a.hasVal gx
  have us := u.mul_left_iff.1 g.unit
  refine ⟨_, mul_S (inv_S mx gx.unit (by simp)) my (by simp [← map_sub]), (gx.inv (q := 0)).mul gy, _, mul_mem (rat.inv s rs us) rt, ?_⟩
  have := ((a.symm.left g.above_inv).right (gx.above_inv.mul gy.above le_rfl))
  rw [mul_assoc, mul_inv_left gx.unit, inv_mul g.unit, one_mul] at this
  simpa only [inv_mul_rev u us, mul_assoc, inv_mul_left u] using (b.left g.above_inv).trans this

end Mapped.Flat
end SteinbergForms.Cover
