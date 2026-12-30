import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.PointCountVolume
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Defs

noncomputable section

namespace FormsAsCovers.Blur.Long.Cube
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand.Count Filter Topology Ruled
open Grand.Volume (Exact Monos)

variable {E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I}
  {d : ℕ} {𝓢 : Counting k 𝒰} {𝓜 : Monos E 𝓢.counter} (Q : Cube 𝓜 d) {X : Fam k 𝒰} {Λ : ℝ}

def Covers (X : Fam k 𝒰) : Prop := ∀ ε > 0, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, 𝓢.meter.Cov ε (X ^ m) (Q.ruled.W ^ (C * m))

variable {Q}

theorem Covers.tame (x : Q.Covers X) : Q.ruled.Tame X := .of_exists fun ε e => by
  obtain ⟨C, h⟩ := x ε e
  obtain ⟨t, p, lt⟩ := exists_pos_mul_lt e C
  refine ⟨t, p, fine_cov_of (Q.late ?_)⟩
  filter_upwards [(tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p)).eventually h,
    ((tendsto_ceil p.le).const_mul _).eventually_lt (tendsto_ceil e.le) lt] with m h l
  rw [← mul_div_assoc] at l
  exact h.right (.of_dvd (pow_dvd_pow _ (not_lt.1 fun o => l.not_ge (div_le_div_of_nonneg_right (mod_cast o.le) (by positivity)))))

variable [Unbounded (𝒰 : Filter I)]

theorem Covers.tendsto (x : Q.Covers X) (b : Q.ruled.Big X) (l : 0 ≤ Λ) :
    Tendsto (fun m : ℕ => 𝓢.meter (X ^ m) (Λ * m ^ d) / m ^ d) atTop (𝓝 (min (w d (Q.ruled.cls X)) Λ)) := by
  have lim {Q : Cube 𝓜 d} (x : Q.ruled.Big X) {Λ} (l : 0 ≤ Λ) := x.coarse l ▸ Q.ruled.tendsto_coarse (ray X 1) l
  have le {P Q : Cube 𝓜 d} (x : P.ruled.Big X) (y : Q.ruled.Big X) : w d (P.ruled.cls X) ≤ w d (Q.ruled.cls X) := by
    obtain z | p := (w_nonneg d (P.ruled.cls X)).eq_or_lt
    · exact z ▸ w_nonneg ..
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero Q.pos.ne'
    obtain ⟨r, p, h⟩ := Varieties.Volume.exists_root d p
    have := y.ample.1.within.le_root y.ample (Varieties.Volume.under_single d p) P.late (g := min (r ^ (d + 1))) fun _ l => by
      rw [line_one y.1, h]; exact lim x l
    rw [← h, ← root_pow Q.pos.ne']
    gcongr
    simpa [pow_succ, p.ne'] using this
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒱 late => ?_
  have y : ({ Q with 𝒱, late } : Cube 𝓜 d).Covers X := x
  replace y := Big.mk y.tame b.2
  rw [(le b y).antisymm (le y b)]
  simpa only [ray_one] using lim y l

theorem tendsto_points {ξ : Q.ruled.TameFormalSums} (x : Nef ξ) (i : ℕ) {L : Multiset Q.ruled.TameFormalSums} (n : ∀ α ∈ L, Nef α) (e : i + L.card = d) :
    Tendsto (fun j : ℕ => points d (.replicate i (ξ + (j : ℝ)⁻¹ • Q.ruled.rulings) + L)) atTop (𝓝 (points d (.replicate i ξ + L))) := by
  induction i generalizing L with
  | zero => simp
  | succ i next =>
    replace next {η} (y : Nef η) := next (L := η ::ₘ L) (Multiset.forall_mem_cons.2 ⟨y, n⟩) (by simp; omega)
    have := (next x).add (tendsto_inv_atTop_nhds_zero_nat.mul (next Q.ruled.nef_rulings))
    simp only [zero_mul, add_zero, Multiset.add_cons, Multiset.replicate_succ, Multiset.cons_add] at this ⊢
    refine this.congr' ((eventually_gt_atTop 0).mono fun j p => ?_)
    have y := Q.ruled.nef_rulings.smul (t := (j : ℝ)⁻¹) (by positivity)
    have add {α β} (a : Nef α) (b : Nef β) := points_add (L := .replicate i (ξ + (j : ℝ)⁻¹ • Q.ruled.rulings) + L) a b
      (fun α m => (Multiset.mem_add.1 m).elim (Multiset.eq_of_mem_replicate · ▸ x.add y) (n α)) (by simp; omega)
    dsimp only
    generalize Multiset.replicate i _ + L = R at add ⊢
    have mul (a : ℕ) : points d ((a : ℝ) • (j : ℝ)⁻¹ • Q.ruled.rulings ::ₘ R) = a * points d ((j : ℝ)⁻¹ • Q.ruled.rulings ::ₘ R) := by
      induction a with
      | zero => simpa using add .zero .zero
      | succ a e => rw [Nat.cast_succ, add_smul, one_smul, add (y.smul a.cast_nonneg) y, e]; ring
    have z : (j : ℝ) ≠ 0 := by positivity
    replace mul := mul j
    rw [smul_inv_smul₀ z] at mul
    rw [add x y, mul, inv_mul_cancel_left₀ z]

variable (Q)

theorem exists_volumes {𝓑 : Submonoid (I → Sys Ω)} {W : Fam k 𝒰} (pad : W.1 ∈ 𝓑) (big : Q.ruled.Big W) (h : ∀ X ∈ 𝓑, ∃ Y, Q.Covers Y ∧ Y.1 = X) :
    ∃ 𝓥 : Volumes k 𝒰 𝓢.hull W 𝓑 d, ∀ L : Multiset (Fam k 𝒰), L.card = d → 𝓥.inter (L.map (↑)) = points d (L.map Q.ruled.cls) := by
  have e (X : Fam k 𝒰) : toFam k 𝒰 X = X := toFam_eq X.2
  refine ⟨⟨fun L => if L.card = d then points d (L.map fun X => Q.ruled.cls (toFam k 𝒰 X)) else 0, pad, fun L => ite_nonneg (points_nonneg ..) le_rfl,
    fun {_ _ L} x y => ?_, fun {_ _ L} x y le => ?_, fun x l => have m := x; ?_, fun x p u => ?_⟩, fun L n => by simp [n, e]⟩ <;> obtain ⟨X, c, rfl⟩ := h _ x <;> replace x := c.tame
  · obtain ⟨Y, c', rfl⟩ := h _ y
    simp only [Multiset.card_cons, Multiset.map_cons, ← Submonoid.coe_mul, e]
    split_ifs with n
    · rw [← points_add (.cls X) (.cls Y) (Multiset.forall_mem_map_iff.2 fun _ _ => .cls _) (by simpa)]
      have a := (Nef.cls (R := Q.ruled) X).add (.cls Y)
      exact (points_mono (.mul_le x c'.tame) (.cls _) a _).antisymm (points_mono (.le_mul x c'.tame) a (.cls _) _)
    · simp
  · obtain ⟨Y, c', rfl⟩ := h _ y
    simp only [Multiset.card_cons, Multiset.map_cons, e]
    split_ifs; swap; rfl
    refine points_mono (.of_ray x c'.tame fun t p => .level ?_) (.cls X) (.cls Y) _
    obtain rfl | p := p.eq_or_lt
    · simpa using .rfl
    refine (big.tame.small (l := 𝓝[>] 0) nhdsWithin_le_nhds).fine_le (eventually_mem_nhdsWithin.mono fun δ (q : 0 < δ) => .of_cov fun ε z => fine_cov_of (Q.late ?_))
    obtain ⟨η, (r : 0 < η), o, lt⟩ := (eventually_mem_nhdsWithin.and ((eventually_mul_lt 1 z).and (eventually_mul_lt t q))).exists
    filter_upwards [(tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p)).eventually (le η r),
      ((tendsto_ceil p.le).mul_const η).eventually_le_const lt, eventually_gt_atTop 0] with m h l m0
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm] at l
    refine HullFunction.Cov.right (Y := ray Y t m * W ^ ⌈η * ⌈t * m⌉₊⌉₊) (.mono (ε := η) (fun M Λ l => h M M.2 Λ l) (by linarith)) (.of_dvd ?_)
    rw [mul_comm]; exact mul_dvd_mul_right (pow_dvd_pow _ (Nat.ceil_mono l)) _
  · have b : Q.ruled.Big (X * W) := ⟨x.mul big.1, big.2.imp fun j => .imp_right (·.trans ((HullFunction.HullLe₂.of_dvd (dvd_mul_left ..)).pow j))⟩
    obtain ⟨Y, c, q⟩ := h (X * W : Fam k 𝒰) (mul_mem m pad)
    simp only [Multiset.card_replicate, ite_true, Multiset.map_replicate, ← Submonoid.coe_mul, e, ← w_eq_points b.ample]
    exact (Subtype.ext q ▸ c).tendsto b l
  · have := (tendsto_points (.cls (R := Q.ruled) X) d (L := 0) (by simp) rfl).div_const d.factorial
    simp only [Multiset.card_replicate, ite_true, Multiset.map_replicate, e, add_zero] at this ⊢
    refine ge_of_tendsto this ((eventually_gt_atTop 0).mono fun j q => ?_)
    rw [← w_eq_points ((Nef.cls X).ample (by positivity)), ← root_pow Q.pos.ne']
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun j m => mul_nonneg (p j m).1 (𝓢.meter.nonneg X (p j m).2))
      (by simpa only [hull_top, Counting.meter] using sum_le_root le_rfl Q.pos.ne' (by positivity) ⟨p, u⟩ x) _

end FormsAsCovers.Blur.Long.Cube
