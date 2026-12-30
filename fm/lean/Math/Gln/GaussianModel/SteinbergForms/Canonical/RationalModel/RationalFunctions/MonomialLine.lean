import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Main

noncomputable section

namespace SteinbergForms.Cover.Mapped
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac Monomials
open Filling.Divisor (poles deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ P J : Type} [Group Γ]
  {Q : Subring (Frac Y 𝒰)} {D D' : Filling.Divisor n} {m m' : J → Filling.Divisor n} {G : DimGroup} [MulAction G P] {V : Variety K G P} [V.Generating] {T : Y.Toric Γ}
  {v : V.Var} {φ : Mapped T v} {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} {ρ : φ.Hodge h}

def Lined (ρ : φ.Hodge h) (Q : Subring (Frac Y 𝒰)) (D : Filling.Divisor n) (m : J → Filling.Divisor n) : Prop :=
  ∃ L q, ρ.Iso L D q ∧ ∀ j, ∃ t ∈ φ.Hom 1 L, ∃ x ∈ Q, x ∈ S Y 𝒰 0 ∧ ∃ z ∈ S Y 𝒰 (D - m j), IsGauss z ∧ Tiny (q * (t * x) - z)

theorem Lined.change (T : Y.Toric Γ) (h : Lined ρ Q D m) (d : deg D' = deg D) : Lined ρ Q D' m :=
  have ⟨L, q, u, h⟩ := h
  have ⟨x, mx, g⟩ := exists_gauss (𝒰 := 𝒰) (D := D' - D) T (by simp [d])
  ⟨L, x * q, u.left mx g.unit (by simp [d]), fun j => have ⟨t, m, y, r, a, _, b, c, e⟩ := h j; ⟨t, m, y, r, a, _, mul_S mx b, g.mul c, mul_assoc x q _ ▸ e.left g.above⟩⟩

theorem Lined.mul [Finite J] (s : ∀ g : Laurent.Sym, ∀ x ∈ Q, g • x ∈ Q) : Lined ρ Q D m → Lined ρ Q D' m' → Lined ρ Q (D + D') (m + m') := by
  rintro ⟨L, q, u, k⟩ ⟨L', q', u', k'⟩
  choose t hom x r a z b c e using k
  choose t' hom' x' r' a' z' b' c' e' using k'
  obtain ⟨g, d⟩ := exists_apart_copy (L', q', t') (L, q, t, x)
  simp only [Prod.smul_mk] at d; split_apart
  refine ⟨_, _, u.mul (u'.smul g) (by separate), fun j => ?_⟩
  have k := smul_sub g _ (z' j) ▸ (e' j).smul g
  have : t j ⫫ g • L' := Apart.apply (by separate) j
  have p : t j ⫫ g • q' := Apart.apply (by separate) j
  have p' : x j ⫫ g • q' := Apart.apply (by separate) j
  have w : x j ⫫ g • t' j := (Apart.apply (x := g • t') (Apart.apply (x := x) (by separate) j).symm j).symm
  refine ⟨t j * g • t' j, (φ.data h).comp ((φ.data h).twist (hom j) (u'.smul g).isLine (by separate) (one_mul _).symm rfl) (by simpa using (φ.data h).smul_hom g (hom' j)),
    _, mul_mem (r j) (s g _ (r' j)), mul_S (a j) (smul_S g (a' j)), _, mul_S (b j) (smul_S g (b' j)) (by rw [Pi.add_apply]; abel), (c j).mul ((c' j).smul g), ?_⟩
  rw [(MeanField.commute w.symm).mul_mul_mul_comm (t j), ((MeanField.commute p.symm).mul_right (MeanField.commute p'.symm)).mul_mul_mul_comm, ← smul_mul', ← smul_mul']
  exact ((e j).right (k.above ((c' j).smul g).above)).trans (k.left (c j).above)

namespace Flat
variable (flat : φ.Flat h Q) (rat : φ.IsRationals Q) (o : ρ.Onto) (F : T.Flags)
include flat rat o F

theorem lined_corners {Ψ : Width} (p : 0 ≤ Ψ) : Lined ρ Q (corner 1 Ψ) fun w : SL(n, ℤ) => corner w Ψ := by
  have nn (w : SL(n, ℤ)) : 0 ≤ corner w Ψ := corner_eq w ▸ Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.2 (p k)
  have : Nominal (Y.sites → Site) := have := Y.countable.to_subtype; ⟨fun z => ⟨_, by simp, Set.countable_range z, fun _ h => funext fun s => h _ ⟨s, rfl⟩⟩⟩
  obtain ⟨L, q, t, a, off⟩ := o.exists_section F (nn 1) ((↑) : Y.sites → Site)
  refine ⟨L, q, a.iso, fun w => ?_⟩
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
  exact ⟨_, hom, x, r, mx, _, mul_S mz (mul_S (inv_S mu uu (by simp)) mx rfl), gz.mul g,
    by simpa only [mul_assoc, mul_inv_left uu] using tiny.right g.above⟩

theorem lined [Finite J] [Nonempty J] {e : J → Fin 2 → Fin n → ℝ} (p : 0 ≤ e) (d : ∀ j k, ∑ i, e j k i = deg D k) : Lined ρ Q D (monomial <| e ·) := by
  classical
  have := Fintype.ofFinite J
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J
  · exact isEmptyElim (Classical.arbitrary J)
  have one (k) (s : J → Fin n) {r} (p : 0 ≤ r) : Lined ρ Q (.single (.pole n k) r) fun j => .single (.coord k (s j)) r := by
    obtain ⟨L, q, u, a⟩ := flat.lined_corners rat o F (Ψ := Pi.single k r) (Pi.single_nonneg.2 p)
    exact ⟨L, q, by simpa [corner] using u, fun j => have ⟨w, e⟩ := exists_weyl k (s j); by simpa [corner, e] using a w⟩
  let N : AddSubmonoid (Filling.Divisor n × (J → Filling.Divisor n)) :=
    ⟨⟨{x | Lined ρ Q x.1 x.2}, Lined.mul rat.smul⟩, by simpa [Pi.zero_def] using one 0 0 le_rfl⟩
  choose c nn sum margin using fun k => exists_coupling (e := (e · k)) (p · k) (d j k ▸ Finset.sum_nonneg fun i _ => p j k i) (d · k)
  have : Lined ρ Q _ _ := N.sum_mem (t := .univ) fun k _ => N.sum_mem (t := .univ)
    (f := fun s : J → Fin n => (.single (.pole n k) (c k s), fun j => .single (.coord k (s j)) (c k s))) fun s _ => one k s (nn k s)
  simp only [Prod.fst_sum, Prod.snd_sum, ← Finsupp.single_finsetSum, sum, ← Divisor.poles_apply] at this
  convert this.change T (D' := D) (by simp) with j
  simp only [monomial_apply, Finset.sum_apply, ← margin, Finsupp.single_finsetSum]
  refine Finset.sum_congr rfl fun k _ => .trans ?_ (Finset.sum_fiberwise _ (· j) _)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (by simp +contextual)

theorem exists_row [Finite J] {e : J → Fin 2 → Fin n → ℝ} {Ψ : Width} (nn : 0 ≤ Ψ) (p : 0 ≤ e) (d : ∀ j k, ∑ i, e j k i = Ψ k) : ∃ L, 𝒜.IsLine L ∧ Ψ = ρ.map ((φ.data h).width L) ∧
    ∃ q ∈ Q, ∀ j, ∃ t ∈ φ.Hom 1 L, ∃ x ∈ Q, x ∈ S Y 𝒰 0 ∧ IsUnit x ∧ ∃ z ∈ S Y 𝒰 (.std n Ψ - monomial (e j)), IsGauss z ∧ Tiny (q * (t * x) - z) := by
  obtain ⟨L, q, i, k⟩ := flat.lined rat o F (D := .std n Ψ) (e := fun j : Option J => j.elim (fun k => Pi.single 0 (Ψ k)) e)
    (Option.rec (fun k => show (0 : Fin n → ℝ) ≤ Pi.single 0 (Ψ k) from Pi.single_nonneg.2 (nn k)) p) (Option.rec (by simp) (by simpa using d))
  obtain ⟨s, ms, r, mr, -, x, mx, gx, a⟩ := k none
  dsimp only [Option.elim] at mx
  rw [show monomial (fun k => Pi.single 0 (Ψ k)) = .std n Ψ by simp [monomial_apply, Divisor.std_apply, Pi.single_apply, apply_ite], sub_self] at mx
  have g := a.hasVal gx
  have us := i.unit.mul_left_iff.1 g.unit
  refine ⟨L, i.isLine, by simpa using i.deg_eq, _, rat.inv _ (mul_mem (rat.le (φ.hom_rational ms)) mr) us, fun j => ?_⟩
  obtain ⟨t, mt, w, rw', narrow, y, my, gy, b⟩ := k j
  refine ⟨t, mt, w, rw', narrow, isUnit_iff_norm.2 ((isUnit_iff_norm.1 (i.unit.mul_left_iff.1 (b.hasVal gy).unit)).trans (Frac.norm_mul_le_right ..)), _,
    mul_S (inv_S mx gx.unit (by simp)) my (by simp), (gx.inv (q := 0)).mul gy, ?_⟩
  generalize s * r = s at *
  have := ((a.symm.left g.above_inv).right (gx.above_inv.mul gy.above le_rfl))
  rw [mul_assoc, mul_inv_left gx.unit, inv_mul g.unit, one_mul] at this
  simpa only [inv_mul_rev i.unit us, mul_assoc, inv_mul_left i.unit] using (b.left g.above_inv).trans this

end SteinbergForms.Cover.Mapped.Flat
