import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.FlatLineTateSections

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac
open Filling.Divisor (poles deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P : Type} [Group Γ] {T : Y.Toric Γ} {G : DimGroup} [MulAction G P] {V : Variety K G P} {v : V.Var} (φ : Mapped T v)
  {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {h : v.IsForms 𝒰 𝒜} {L M : 𝒜.Line} {m D E : Filling.Divisor n} {q Q x y t t' u : Frac Y 𝒰} {s η : ℝ} {Ψ : Width}
  (w : SL(n, ℤ))

theorem Mapped.hom_rational (m : x ∈ φ.Hom L M) : x ∈ φ.rational 𝒰 := have ⟨f, k⟩ := m; ⟨f, k.2⟩

theorem Mapped.inv_rational (m : x ∈ φ.rational 𝒰) (u : IsUnit x) : x⁻¹ ∈ φ.rational 𝒰 := by
  obtain ⟨⟨f, m⟩, rfl⟩ := m
  have e : ‖f‖ = 1 := (φ.dominant.norm_pull m).symm.trans (norm_unit u)
  obtain ⟨f, rfl⟩ : IsUnit f :=
    Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (by rw [Op.rk_ker, e, sub_self])), Op.range_eq_top.1 (eq_of_le_of_rk_le le_top (by simp [e]))⟩
  refine ⟨⟨f⁻¹.1, ?_⟩, u.mul_left_cancel (by rw [mul_inv u, ← map_mul, ← map_one (φ.dominant.hom 𝒰)]; exact congrArg _ (Subtype.ext f.mul_inv))⟩
  change (v.field.upow 𝒰).toClass _
  convert (v.field.upow 𝒰).toClass.relSymm m
  have rel_ext {A B : (FieldUltrapower 𝒰 K).Sub (Unit ⊕ Unit)} (h : ∀ x y, A.Rel x y ↔ B.Rel x y) : A = B := by
    ext z; simpa [Lin.Sub.Rel] using h (z ∘ .inl) (z ∘ .inr)
  refine rel_ext fun _ _ => ?_
  simp only [Lin.Sub.rel_relSymm, Op.rel_graph]; constructor <;> intro h <;> simp [← h, ← Op.mul_apply]

namespace Monomials

noncomputable abbrev corner (Ψ : Width) := (poles n Ψ).mapDomain (ofInt w • ·)

theorem corner_eq : corner w Ψ = ∑ k, .single (ofInt w • .pole n k) (Ψ k) := by simp [corner, Divisor.poles_apply, Finsupp.mapDomain_add]

theorem corner_le (p : 0 ≤ m) (h : ∀ k, Ψ k ≤ m (ofInt w • .pole n k)) : corner w Ψ ≤ m := fun l => by
  rw [corner_eq, Finsupp.finsetSum_apply, Fintype.sum_eq_single l.side fun k ne => Finsupp.single_eq_of_ne fun e => ne (congrArg Wall.side e).symm]
  obtain e | e := eq_or_ne l (ofInt w • .pole n l.side)
  exacts [by simpa [← e] using h l.side, (Finsupp.single_eq_of_ne e).trans_le (p l)]

theorem height_corner (T : Y.Toric Γ) : Y.gauss.height (corner w Ψ) = 0 := by simp [corner_eq, Flags.height_single _ _ (Ψ _), ht_int T]

theorem order_corner : order T w (corner w Ψ) = 0 := by simp [corner_eq, order_single, ht_atFlag]

variable {φ} in
theorem IsTerm.isPure {β} (k : IsTerm T q D m β) (r : β.1 ∈ φ.rational 𝒰) (s : IsScalar T (corner w (deg D) - D) x) (ap : x ⫫ β.2) (d : deg m = deg D)
    (z : Y.gauss.height m = 0) : φ.IsPure (x * q) (ofInt w * Levels.torus n 1)⁻¹ (order T w m) β := by
  have a := s.mul k.mono.scalar
  have b := apart_mul' ap k.apart
  rw [sub_add_sub_cancel] at a
  refine ⟨r, k.narrow, _, β.2⁻¹, by simpa using inv_S k.narrow k.unit.2 (by simp), by simp only [mul_assoc, mul_inv k.unit.2, mul_one], inv_mul k.unit.2,
    apart_prod.2 ⟨(apart_inv b.symm).symm, b⟩, a.hasVal.of_eq (by simp [height_corner w T, z]), (a _).of_eq ?_⟩
  rw [inv_inv, ← sub_zero (order T w m), ← order_corner (T := T) (Ψ := deg D) w]
  simp [order, height_corner w T, z, d]

structure AtCorner (D : Filling.Divisor n) (x : Frac Y 𝒰) : Prop where
  mem : x ∈ S Y 𝒰 D
  near : ∃ z ∈ S Y 𝒰 (D - corner w (deg D)), IsGauss z ∧ Tiny (x - z)

variable {w} in
theorem AtCorner.gauss (h : AtCorner w D x) : IsGauss x := have ⟨_, _, g, t⟩ := h.near; t.hasVal g

theorem exists_corner (p : 0 < s) (nn : 0 ≤ deg D) (d : Y.gauss.height D = 0) (le : ∀ k, η ≤ T.size k * (deg D k - Ψ k)) : ∃ 𝓜 : Finset _, ∀ {q : Frac Y 𝒰} {𝔑 𝔐}, IsUnit q →
    (∀ m ∈ 𝓜, 0 ≤ m → deg m = deg D → ∃ β, β.1 ∈ φ.rational 𝒰 ∧ IsTerm T q D m β) →
    (∀ z ∈ S Y 𝒰 (D - corner w Ψ), Above 0 z → ∃ x, InSpan s 0 𝔑 x ∧ q * x ∈ S Y 𝒰 D ∧ Tiny (q * x - z)) →
    (∀ β ∈ 𝔐, q * (β.1 * β.2) ∈ S Y 𝒰 D ∧ Above 0 (q * (β.1 * β.2))) → Nonempty (φ.Corner (ofInt w * Levels.torus n 1)⁻¹ η s 𝔑 𝔐) := by
  classical
  obtain ⟨A, a, first⟩ := exists_first T w p nn
  obtain ⟨B, b, second⟩ := exists_second T w p nn
  refine ⟨A ∪ B, fun {q 𝔑 𝔐} u term gen int => ?_⟩
  choose α rα tα using fun m : A => term m (by simp) (a.nonneg m m.2) (a.deg_eq m m.2)
  choose β rβ tβ using fun m : B => term m (by simp) (b.nonneg m m.2) (b.deg_eq m m.2)
  obtain ⟨x, -, sx, ap⟩ := exists_scalar 𝒰 T (E := corner w (deg D) - D) (by simp) (α, β)
  have gα (m : A) := (tα m).mono.gauss d (a.height m m.2)
  have k := a.generates tα u d
  refine ⟨x * q, Finset.univ.image α, Finset.univ.image β, sx.hasVal.unit.mul u, Finset.forall_mem_image.2 fun m _ => ⟨_, (first m m.2).1,
      (tα m).isPure w (rα m) sx (prod_apart.1 ((apart_prod.1 ap).1.symm.apply m)).2.symm (a.deg_eq m m.2) (a.height m m.2), fun l => ?_⟩,
    Finset.forall_mem_image.2 fun m _ => second m m.2 ▸ (tβ m).isPure w (rβ m) sx (prod_apart.1 ((apart_prod.1 ap).2.symm.apply m)).2.symm (b.deg_eq m m.2) (b.height m m.2),
    Finset.forall_mem_image.2 fun m _ => b.generates tβ u d (tα m).mono.mem (gα m).above,
    Finset.forall_mem_image.2 fun m _ => k (tβ m).mono.mem ((tβ m).mono.gauss d (b.height m m.2)).above, fun γ m => k (int γ m).1 (int γ m).2⟩
  obtain ⟨z, mz, t⟩ := (tα m).mono.near
  obtain ⟨y, span, my, t'⟩ := gen z (S_mono mz (sub_le_sub_left (corner_le w (a.nonneg m m.2) fun k => by nlinarith [le k, a.deg_eq m m.2 ▸ (first m m.2).2 k, T.size_pos k]) _))
    (t.symm.above (gα m).above)
  exact ⟨y, span, fun p => k (mul_sub q .. ▸ sub_mem (tα m).mono.mem my) (mul_sub q .. ▸ t.trans t'.symm p)⟩

open Classical in
theorem _root_.SteinbergForms.Cover.InSpan.mul {𝔉 p} (h : InSpan s p 𝔉 t) (c : ∀ β ∈ 𝔉, β.1 ⫫ y) : InSpan s p (𝔉.image fun β => (x * β.1, y * β.2)) (x * y * t) := fun E nn le => by
  obtain ⟨b, k, rfl⟩ := h E nn le
  refine ⟨fun γ => ∑ β ∈ 𝔉 with (x * β.1, y * β.2) = γ, b β, fun γ => ⟨sum_mem fun β _ => (k β).1, above_iff.2 (sum_mem fun β _ => above_iff.1 (k β).2)⟩, ?_⟩
  rw [Finset.sum_image' (fun β => x * β.1 * (y * β.2) * b β) fun m _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (by simp +contextual), Finset.mul_sum]
  exact Finset.sum_congr rfl fun β m => by simp only [mul_assoc, left_comm _ _ (c β m)]

open Classical in
theorem exists_corner_mul {w'} {x' y'} (a : AtCorner w D (q * (x * y))) (b : AtCorner w' D (q * (x' * y'))) (u : IsUnit q) (p : 0 < s) (nn : 0 ≤ deg (D + E))
    (d : Y.gauss.height (D + E) = 0) (le : ∀ k, η ≤ T.size k * deg E k) : ∃ 𝓜 : Finset _, ∀ {Q 𝔉}, IsUnit Q → Generates s Q E 𝔉 → Q ⫫ (x * y, x' * y') →
      (∀ β ∈ 𝔉, β.1 ⫫ (y, y') ∧ Q * (β.1 * β.2) ∈ S Y 𝒰 E ∧ Above 0 (Q * (β.1 * β.2))) →
      (∀ m ∈ 𝓜, 0 ≤ m → deg m = deg (D + E) → ∃ β, β.1 ∈ φ.rational 𝒰 ∧ IsTerm T (q * Q) (D + E) m β) →
        Nonempty (φ.Corner (ofInt w * Levels.torus n 1)⁻¹ η s (𝔉.image fun β => (x * β.1, y * β.2)) (𝔉.image fun β => (x' * β.1, y' * β.2))) := by
  refine (exists_corner (𝒰 := 𝒰) (Ψ := deg D) φ w p nn d (by simpa using le)).imp fun 𝓜 k Q 𝔉 uQ gen ap int term => k (u.mul uQ) term (fun ζ m i => ?_)
    (Finset.forall_mem_image.2 fun β m => ?_)
  · obtain ⟨z, mz, g, t⟩ := a.near
    have mi : z⁻¹ * ζ ∈ S Y 𝒰 E := mul_S (inv_S mz g.unit (by simp)) m
    replace i : Above 0 (z⁻¹ * ζ) := g.above_inv.mul i
    refine ⟨_, (gen (p := 0) (x := Q⁻¹ * (z⁻¹ * ζ)) (by rwa [mul_inv_left uQ]) (by rwa [mul_inv_left uQ])).mul fun β m => (apart_prod.1 (int β m).1).1, ?_⟩
    rw [mul_assoc q, left_comm _ _ (apart_prod.1 ap).1, mul_inv_left uQ, ← mul_assoc q]
    exact ⟨mul_S a.mem mi, by simpa only [mul_inv_left g.unit] using t.right i⟩
  obtain ⟨c, m, i⟩ := int β m
  rw [(MeanField.commute (apart_prod.1 c).2).mul_mul_mul_comm, (MeanField.commute (apart_prod.1 ap).2).mul_mul_mul_comm]
  exact ⟨mul_S b.mem m, b.gauss.above.mul i⟩

variable [V.Generating] {φ w} {ρ : φ.Hodge h} (o : ρ.Onto)
include o

theorem map_pos {δ : ℝ} (p : 0 < δ) (k) : 0 < ρ.map (both δ) k := by
  obtain ⟨w, -, e⟩ := o 1 zero_le_one
  obtain ⟨c, pos, l⟩ := (eventually_all.2 fun k => ((continuous_mul_const (w k)).tendsto' 0 0 (zero_mul _)).eventually_le_const p).exists_gt
  obtain ⟨L, q, a, eq, -⟩ := exists_line ρ (both δ - c • w) (1 : 𝒜.Line)
  obtain ⟨t, m, u⟩ := (φ.data h).exists_unit' 𝒜.isLine_one a.isLine (by rw [eq, Data.width_one]; exact sub_nonneg.2 l)
  exact pos.trans_le (by simpa [e] using deg_nonneg (a.mult t m) (a.unit.mul u).ne_zero k)

theorem exists_cornered_of_atCorner (F : T.Flags) {w'} (i : ρ.Iso L D q) (d : Y.gauss.height D = 0) (r : t ∈ φ.rational 𝒰) (r' : t' ∈ φ.rational 𝒰) (unit : IsUnit t') (mu : u ∈ S Y 𝒰 0)
    (a : AtCorner w D (q * t)) (b : AtCorner w' D (q * t' * u)) : φ.Cornered h (t'⁻¹ * t) u := by
  classical
  have rf := mul_mem (φ.inv_rational r' unit) r
  replace a : AtCorner w D (q * t' * (t'⁻¹ * t)) := by rwa [mul_assoc, mul_inv_left unit]
  generalize t'⁻¹ * t = f at *
  have uq := i.unit.mul unit
  have uf := uq.mul_left_iff.1 a.gauss.unit
  refine ⟨rf, mu, uf, by simpa only [inv_mul_rev uq uf, mul_assoc f⁻¹, inv_mul_left uq] using (a.gauss.inv (q := 0)).mul (r := 0) b.gauss,
    (ofInt w * Levels.torus n 1)⁻¹, (ofInt w' * Levels.torus n 1)⁻¹, ?_⟩
  obtain ⟨η, pos, le⟩ := (eventually_all.2 fun k => eventually_le_nhds (mul_pos (T.size_pos k) (map_pos o one_pos k))).exists_gt
  refine ⟨η, pos, fun s ps => (exists_nets T ps fun k => (map_pos o one_pos k).le).imp fun _ nets δ p => ?_⟩
  have scale : ρ.map (both δ) = δ • ρ.map (both 1) := by rw [← map_smul]; congr 1; ext; simp
  replace le (k) : δ * η ≤ T.size k * ρ.map (both δ) k := by grw [le k, scale, mul_left_comm]; rfl
  obtain ⟨C, net, card⟩ := nets δ p
  obtain ⟨N, c, j, wN, dN⟩ := exists_line ρ (both δ) (L, q, t', f, u)
  have dE := Divisor.deg_poles (n := n) (ρ.map (both δ))
  have hE := Levels.height_gauss (Y := Y) (ρ.map (both δ))
  generalize poles n (ρ.map (both δ)) = E at j dE hE
  have nef : 0 ≤ deg E := dE ▸ fun k => (map_pos o p k).le
  have nn : 0 ≤ deg (D + E) := by simpa using add_nonneg (deg_nonneg a.mem a.gauss.unit.ne_zero) nef
  replace net : IsNet Y (δ * s) (deg E) C := by rwa [dE, scale]
  replace p := mul_pos p ps
  rw [← mul_one f] at a; rw [← one_mul u] at b
  obtain ⟨A, kA⟩ := exists_corner_mul φ w a b uq p nn (by simp [d, hE]) (dE ▸ le)
  obtain ⟨B, kB⟩ := exists_corner_mul φ w' b a uq p nn (by simp [d, hE]) (dE ▸ le)
  obtain ⟨M, Q, k, dM, holds⟩ := exists_holds_all o F ({D + E} ×ˢ (A ∪ B) ∪ {E} ×ˢ C) (L, q, t', f, u, N, c)
  simp only [prod_apart, apart_prod] at dM dN; casesm* _ ∧ _
  have l := j.mul k (by separate)
  obtain ⟨β, hom, term, ap⟩ : ∃ β : C → Frac Y 𝒰 × Frac Y 𝒰, (∀ m, (β m).1 ∈ φ.Hom 1 (N * M)) ∧ (∀ m : C, IsTerm T (c * Q) E m (β m)) ∧ β ⫫ (f, u) := by
    choose β hom term using fun m : C => holds (E, m) (by simp) (net.nonneg m m.2) (net.deg_eq m m.2) j (by separate)
    obtain ⟨g, fix, ap⟩ := (show (N * M, c * Q) ⫫ (f, u) by separate).exists_copy β
    rw [Prod.smul_mk, Prod.mk.injEq] at fix
    exact ⟨g • β, fun m => by simpa only [fix, smul_one, Pi.smul_apply, Prod.smul_fst] using (φ.data h).smul_hom g (hom m), fun m => fix.2 ▸ (term m).smul g, ap⟩
  have big (m) (mem : m ∈ A ∪ B) (p : 0 ≤ m) (e : deg m = deg (D + E)) : ∃ β, β.1 ∈ φ.rational 𝒰 ∧ IsTerm T (q * t' * (c * Q)) (D + E) m β := by
    obtain ⟨β, hom, k⟩ := holds (D + E, m) (Finset.mem_union_left _ (Finset.mk_mem_product (by simp) mem)) p e (i.mul j (by separate)) (by separate)
    have e : q * t' * (c * Q) * (t'⁻¹ * β.1 * β.2) = q * c * Q * (β.1 * β.2) := by rw [mul_assoc q, comm t' (c * Q)]; simp only [mul_assoc, mul_inv_left unit]
    exact ⟨(t'⁻¹ * β.1, β.2), mul_mem (φ.inv_rational r' unit) (φ.hom_rational hom), k.narrow, k.unit.imp_left (isUnit_inv unit).mul, e ▸ k.mono, e ▸ k.apart⟩
  have int (m : C) := And.intro (term m).mono.mem ((term m).mono.gauss hE (net.height m m.2)).above
  have off (m : C) := (apart_prod.1 (prod_apart.1 (ap.apply m)).1).2
  refine ⟨N * M, Finset.univ.image β, Finset.card_image_le.trans (by simpa), l.isLine, ?_, by separate, Finset.forall_mem_image.2 fun m _ => ⟨hom m, (term m).narrow, (term m).unit.1, (term m).unit.2, ap.apply m⟩,
    by simpa using net.nonempty, ?_, ?_⟩
  · rw [(φ.data h).width_mul, wN, o.injective (k.deg_eq.symm.trans ((map_zero _).trans (map_zero _).symm)), add_zero]
  · simpa only [one_mul] using kA l.unit (net.generates term l.unit hE) (by separate)
      (Finset.forall_mem_image.2 fun m _ => ⟨apart_prod.2 ⟨apart_one'.symm, off m⟩, int m⟩) fun m k => big m (by simp [k])
  · simpa only [one_mul] using kB l.unit (net.generates term l.unit hE) (by separate)
      (Finset.forall_mem_image.2 fun m _ => ⟨apart_prod.2 ⟨off m, apart_one'.symm⟩, int m⟩) fun m k => big m (by simp [k])

end Monomials
end SteinbergForms.Cover
