import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.MultiplicativeGroupForm

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology SteinbergForms.Leaf SteinbergForms.Leaf.Roots SteinbergRankThree.Half
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Matrix

theorem exists_retraction {K L : Type} [NormedField K] [ProperSpace K] [NormedField L] [IsUltrametricDist L] [Algebra K L] (n : ∀ c, ‖algebraMap K L c‖ = ‖c‖) :
    ∃ ρ : L →ₗ[K] K, ρ 1 = 1 ∧ ∀ x, ‖ρ x‖ ≤ ‖x‖ := by
  obtain ⟨W, -, h⟩ := zorn_le_nonempty₀ {W : Submodule K L | ∀ w ∈ W, ∀ c, ‖c‖ ≤ ‖algebraMap K L c + w‖} (fun s l c W m =>
    ⟨sSup s, fun w o => let ⟨_, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨W, m⟩ c.directedOn).1 o; l a w b, fun _ => le_sSup⟩) ⊥ (by simp [n])
  have (x : L) : ∃ c, x - algebraMap K L c ∈ W := by
    let r (a : K × W) := ‖x - algebraMap K L a.1 + a.2‖
    have : IsUltrametricDist K := .isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => by simpa only [← n, map_add] using IsUltrametricDist.norm_add_le_max _ _
    have sub {a b} (l : r a ≤ r b) : Metric.closedBall a.1 (r a) ⊆ Metric.closedBall b.1 (r b) := fun c m =>
      (dist_triangle_max c a.1 b.1).trans (max_le (le_trans m l) ((dist_eq_norm ..).trans_le ((h.1 _ (b.2 - a.2).2 _).trans
        (le_trans (le_of_eq (congrArg _ (by simp; ring))) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_refl (r b)) ((norm_neg _).trans_le l)))))))
    obtain ⟨c, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun a => Metric.closedBall a.1 (r a))
      (fun a b => (le_total (r a) (r b)).elim (fun l => ⟨a, subset_rfl, sub l⟩) fun l => ⟨b, sub l, subset_rfl⟩) (by simp [r])
      (fun _ => isCompact_closedBall ..) fun _ => Metric.isClosed_closedBall
    refine ⟨c, h.2 (y := W ⊔ K ∙ (x - algebraMap K L c)) (fun y o d => ?_) le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
    obtain ⟨w, i, _, s, rfl⟩ := Submodule.mem_sup.1 o
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 s
    obtain rfl | z := eq_or_ne b 0
    · simpa using h.1 w i d
    convert mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 (Set.mem_iInter.1 m (c - d / b, b⁻¹ • ⟨w, i⟩))) (norm_nonneg b) using 1
    · simp [mul_div_cancel₀, z]
    · have := (map_ne_zero (algebraMap K L)).2 z
      rw [← n b, ← norm_mul]; congr 1; simp [Algebra.smul_def]; field_simp; ring
  choose ρ m using this
  have u {x c} (o : x - algebraMap K L c ∈ W) : ρ x = c := sub_eq_zero.1 (by simpa using h.1 _ (sub_mem (m x) o) (ρ x - c))
  exact ⟨⟨⟨ρ, fun x y => u (by simpa [add_sub_add_comm] using add_mem (m x) (m y))⟩, fun c x => u (by simpa [Algebra.smul_def, mul_sub] using W.smul_mem c (m x))⟩,
    u (by simp), fun x => by simpa using h.1 _ (m x) (ρ x)⟩

variable [SteinbergRankThree.Datum] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {m : ℕ} {B : GL ι ℚ_[ℓ]} (h : ∀ i j, ‖B.1 i j‖ ≤ 1) (h' : ∀ i j, ‖B⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ m)

@[simp] theorem lin_inv (B : GL ι ℚ_[ℓ]) (x) : lin B.1 (lin B⁻¹.1 x) = x := by rw [← lin_mul, B.mul_inv, lin_one]
@[simp] theorem inv_lin (B : GL ι ℚ_[ℓ]) (x) : lin B⁻¹.1 (lin B.1 x) = x := lin_inv B⁻¹ x

include h h'

theorem exists_basis_of {t : Pt ι → κ → ℂ_[ℓ]} (a : ∀ j, (t · j) ∈ characterClosureSubring (lev ι 0)) (z : t 0 = 0) (s : ∀ f ∈ characterClosureSubring (lev ι 0), ∃ F ∈ integral κ, ∀ x, ev F (t x) = f x) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (d : J → κ →₀ ℕ), HasDual m (fun i x => ∏ j, t (lin B⁻¹.1 x) j ^ d i j) ∧
      (∀ f ∈ characterClosureSubring (lev ι 0), ∃ φ : J → characterClosureSubring (lev ι 0), ∀ x, f x = ∑ i, (∏ j, t x j ^ d i j) * (φ i).1 (lin B.1 x)) ∧
      ∀ {G : Type} [AddCommGroup G] (π : G →+ ι → ℚ_[ℓ]), (∀ g, B.1 *ᵥ π g ∈ lev ι 0) → ((lev ι 0).comap π).index ≤ card J := by
  let 𝔞 := (lev ι 0).comap B.1.vecMulLinear.toAddMonoidHom
  have up {f} (o : f ∈ characterClosureSubring (lev ι 0)) : (fun x => f (lin B⁻¹.1 x)) ∈ characterClosureSubring 𝔞 := characterClosureSubring.comp o (by simp [𝔞])
  obtain ⟨J, _, _, n, d, -, u, v⟩ := exists_basis (𝔞 := 𝔞) (m := m) (t := fun x => t (lin B⁻¹.1 x)) (fun _ => vecMul_lev (m := 0) h)
    (fun _ o => by simpa using vecMul_lev h' (AddSubgroup.mem_comap.1 o)) (fun j => up (a j)) (by simpa) fun c o =>
    (s _ (characterClosureSubring.chr (AddSubgroup.mem_comap.1 o))).imp fun _ => .imp_right fun e x => by simp [e, chr_lin]
  replace v (f) (o : f ∈ characterClosureSubring (lev ι 0)) : ∃ φ : J → characterClosureSubring (lev ι 0), ∀ x, f x = ∑ i, (∏ j, t x j ^ d i j) * (φ i).1 (lin B.1 x) :=
    (v _ (up o)).imp fun _ e x => by simpa only [inv_lin] using e (lin B.1 x)
  refine ⟨J, _, _, n, d, u, v, fun {G} _ π o => ?_⟩
  choose φ e using fun c : lev ι 0 => v _ (characterClosureSubring.chr c.2)
  let p (g : G) : Pt ι := fun j => π g j • unity
  let χ (g : G ⧸ (lev ι 0).comap π) : Multiplicative (lev ι 0) →* ℂ_[ℓ] := ⟨⟨fun c => chr c.toAdd.1 (p g.out), chr_zero _⟩, fun _ _ => chr_add ..⟩
  have i : χ.Injective := fun f g e => by
    rw [← f.out_eq', ← g.out_eq', QuotientAddGroup.eq]
    refine mem_lev.2 fun j => (unity_eq_one (K := ℂ_[ℓ])).1 ?_
    have := congr($e (.ofAdd ⟨Pi.single j 1, show ‖_‖ ≤ _ by simp [Pi.norm_single]⟩))
    simpa [χ, p, apply_add, apply_neg, inv_mul_eq_one₀] using this
  classical
  refine Cardinal.toNat_le_toNat ((linearIndependent_le_span' _ ((linearIndependent_monoidHom _ ℂ_[ℓ]).comp χ i)
    (Set.range fun i c => (φ c.toAdd i).1 0) ?_).trans (Nat.cast_le.2 (Fintype.card_range_le _))) Cardinal.natCast_lt_aleph0 |>.trans (by simp)
  rintro _ ⟨g, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ∏ j, t (p g.out) j ^ d i j, funext fun c => .trans ?_ (e c.toAdd _).symm⟩
  have : coordAt 0 (lin B.1 (p g.out)) = coordAt 0 0 := funext fun j => by
    simp only [coordAt, lin_apply, p, smul_smul, ← Finset.sum_smul]; simpa [sub_eq_zero] using! (unity_eq_one (K := ℂ_[ℓ])).2 (mem_lev.1 (o g.out) j)
  simp [characterClosureSubring.periodic (Subtype.prop _) this]

theorem Curve.exists_decomp (E : Curve) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (e : J → Pt ι → ℂ_[ℓ]), (∀ j, e j ∈ characterClosureSubring (lev ι m)) ∧ HasDual m e ∧
    ∀ 𝕜 ≥ E.coef, ∀ F ∈ integral ι ⊓ rational ι 𝕜, ∃ Φ : J → _, (∀ j, Φ j ∈ integral ι ⊓ rational ι 𝕜) ∧ (fun x => E.fn F (lin B⁻¹.1 x)) = ∑ j, e j * E.fn (Φ j) := by
  have a (j : ι) : (E.τ · j) ∈ characterClosureSubring (lev ι 0) := by simpa [Curve.fn.eq_unfold] using E.fn_mem (X_within j)
  obtain ⟨J, _, _, -, d, u, v, -⟩ := exists_basis_of h h' a E.τ_zero fun f o => (E.exists_fn o).imp fun _ => .imp_right congrFun
  refine ⟨J, ‹_›, _, fun i x => ∏ j, E.τ (lin B⁻¹.1 x) j ^ d i j, fun i => characterClosureSubring.prod fun j => pow_mem (characterClosureSubring.level (a j) h') _, u, fun 𝕜 l F o => ?_⟩
  obtain ⟨φ, e⟩ := v _ (E.fn_mem o.1)
  choose Φ i f using fun j => E.exists_fn (φ j).2
  let S (Φ : J → MvPowerSeries ι ℂ_[ℓ]) := ∑ j, monomial (d j) 1 * (E.mat B.1).pull (Φ j)
  have val {Φ} (i : ∀ j, Φ j ∈ integral ι) : S Φ ∈ bounded ι ∧ ∀ x, E.fn (S Φ) x = ∑ i, (∏ j, E.τ x j ^ d i j) * E.fn (Φ i) (lin B.1 x) := by
    simp only [S, ← MvPolynomial.coe_monomial]
    have p (j) := bdd (pull_within (E.mat_int h) (i j))
    have b (j) := mul_mem (coe_bounded (.monomial (d j) 1)) (p j)
    refine ⟨sum_mem fun j _ => b j, fun x => (ev_sum b (E.τ_lt x)).trans (Fintype.sum_congr _ _ fun j => ?_)⟩
    rw [ev_mul (coe_bounded _) (p j) (E.τ_lt x), ev_coe]
    exact congrArg₂ _ (by simp [MvPolynomial.eval_monomial]) (congrFun (E.fn_mat h (i j)) x)
  replace e : F = S Φ := ext_ev (bdd o.1) (val i).1 fun t l => by
    obtain ⟨x, rfl⟩ := E.exists_τ l; exact (e x).trans (.trans (by simp [f]) ((val i).2 x).symm)
  have := FiniteDimensional.proper ℚ_[ℓ] 𝕜.field
  have n (c : 𝕜.field) : ‖algebraMap _ ℂ_[ℓ] c‖ = ‖c‖ := PadicComplex.norm_extends ℓ c.1
  obtain ⟨ρ, one, le⟩ := exists_retraction n
  let r : ℂ_[ℓ] →+ ℂ_[ℓ] := (algebraMap 𝕜.field ℂ_[ℓ]).toAddMonoidHom.comp ρ.toAddMonoidHom
  have mul {c} (o : c ∈ inC 𝕜) (x) : r (x * c) = r x * c := by
    obtain ⟨c, o, rfl⟩ := o
    have := congrArg (algebraMap _ ℂ_[ℓ]) (ρ.map_smul ⟨c, o⟩ x)
    rw [Algebra.smul_def, smul_eq_mul, RingHom.map_mul, mul_comm _ x] at this
    exact this.trans (mul_comm ..)
  let Ψ (j) : MvPowerSeries ι ℂ_[ℓ] := fun e => r (coeff e (Φ j))
  have k (j) : Ψ j ∈ integral ι := fun e => (n _).trans_le ((le _).trans (i j e))
  suffices F = S Ψ from ⟨Ψ, fun j => ⟨k j, fun _ => ⟨_, Subtype.prop _, rfl⟩⟩, funext fun x => by simp only [this, (val k).2, lin_inv, Finset.sum_apply, Pi.mul_apply]⟩
  ext c
  have fix : r (coeff c F) = coeff c F := by simpa [r, one] using mul (o.2 c) 1
  rw [← fix, e]
  have mul (e c x) : r (x * coeff c ((E.mat B.1).mono e)) = r x * coeff c ((E.mat B.1).mono e) :=
    mul ((prod_mem fun i _ => pow_mem (E.mat_over _ l i) _ : (E.mat B.1).mono e ∈ rational ι 𝕜) c) x
  simp only [S, map_sum, coeff_monomial_mul, one_mul, apply_ite r, map_zero, Germ.coeff_pull, mul]
  rfl

end SteinbergForms.Local.LocalThetaSections
