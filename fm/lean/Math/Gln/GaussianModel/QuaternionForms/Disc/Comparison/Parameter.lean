import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Charts

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal

variable {k F : Type} [OpField k] [VField F] {a b : 𝒪 F} {s : ℝ} {n : ℕ}

theorem exists_parameter (z : Frame) : ∃ ξ : 𝒪 F, ξ ⫫ z ∧ Within (1 / 2) 2 (ξ : F) ∧ len (ξ : F) = 1 := by
  obtain ⟨a, w⟩ := Levels.exists_near (E := F) (s := 1 / 2) (t := 1) (by simp) (by norm_num)
  have l := len_eq_lenTo (w.rks_eq_one le_rfl)
  have p := (ENNReal.ofReal_le_ofReal_iff (by simp)).1 (l ▸ le_len w.le)
  have q := lenTo_le zero_le_one (a : F)
  generalize lenTo 1 (a : F) = r at l p q
  have : 0 < r := by linarith
  obtain ⟨e, i, n⟩ := exists_idempotent (R := Const F) (r := (2 * r - 1) / r) (div_nonneg (by linarith) this.le) ((div_le_one this).2 (by linarith))
  obtain ⟨g, h⟩ := exists_apart_copy (𝒪.ofConst F e) a
  obtain ⟨d, s⟩ := Bezout.exists_row (g • 𝒪.ofConst F e) a
  obtain ⟨c, t⟩ := img_le_img.1 (le_sup_right.trans s.le)
  have u : Within 0 1 (d : F) := within_iff_rks.2 ⟨d.v_nonneg, le_antisymm (by simp) 
    ((w.rks_eq_one le_rfl).ge.trans (Divides.rks_le (E := F) ⟨c, c.v_nonneg, 𝒪.coe_inj.2 t⟩ _))⟩
  have m := Len_img_idem_mul (a := 1) (by rw [← smul_mul', ← map_mul, i]) one_apart.symm h
  have k := Len.add_of_le le_top (le_sup_right (a := img (g • 𝒪.ofConst F e)) (b := img a))
  rw [mul_one, img_one] at m
  rw [Gauge.sup_self, m, s] at k
  replace k : len (d : F) + .ofReal (2 * r - 1) = .ofReal r := by simpa [l, n, ← ENNReal.ofReal_mul' this.le, this.ne'] using k
  obtain ⟨g, h⟩ := exists_apart_copy (a * d) z
  refine ⟨_, h, ((w.mul u).mono (by simp) (by norm_num)).smul g, ?_⟩
  rw [𝒪.coe_smul, len_smul, Levels.len_coe_mul, l, ENNReal.eq_sub_of_add_eq (by simp) k, ← ENNReal.ofReal_sub _ (by linarith),
    ← ENNReal.ofReal_add this.le (by linarith), ENNReal.ofReal_eq_one]
  ring

theorem saturated_tail (n) : Saturated (tail (R := k) n) := by
  convert (saturated_bot_pi (A := k) (ι := Fin n)).comap (.funLeft kᵐᵒᵖ k Fin.val)
  ext; simp [mem_tail, funext_iff, Fin.forall_iff]

theorem exists_head (n) : ∃ H : Submodule kᵐᵒᵖ (ℕ → k), H.FG ∧ H ⊔ tail n = ⊤ :=
  ⟨.span _ (unit '' Iio n), Submodule.fg_span (toFinite _), eq_top_iff.2 fun φ _ => Submodule.mem_sup.2 ⟨_,
    sum_mem fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 m, rfl⟩), _, sub_mem_tail φ n, add_sub_cancel ..⟩⟩

theorem finite_of_tail {N : Submodule kᵐᵒᵖ (ℕ → k)} (h : tail n ≤ N) : Module.Finite kᵐᵒᵖ ((ℕ → k) ⧸ N) := by
  obtain ⟨H, f, e⟩ := exists_head (k := k) n
  exact ⟨(N.map_mkQ_eq_top H).2 (top_unique (by grw [← e, h, sup_comm])) ▸ f.map _⟩

namespace Space

variable (U : Space F)

theorem rk_tail (h : a ⫫ U.sites) (n : ℕ) : Rk ⊤ (tail n ⊔ (U.row a).lin.range) = .ofReal (lenTo n (a : F)) := by
  obtain rfl | p := n.eq_zero_or_pos
  · simp [tail, lenTo_of_nonpos]
  rw [← U.coker h (by simpa), ← (U.row a).lin.range.span_eq, Submodule.ext (U.order_nat n) (q := tail n)]; rfl

theorem range_le (h : a ⫫ U.sites) (l : (n : ℝ) ≤ v (a : F)) : (U.row a).lin.range ≤ tail n := by
  have : Rk ⊤ (tail (R := Const F) n) = n := by
    simpa [show U.row 0 = 0 by simpa using U.row_add zero_apart zero_apart, show (0 : Row (Const F)).lin = 0 from rfl, lenTo_eq_self]
      using U.rk_tail zero_apart n
  exact left_eq_sup.1 ((saturated_tail n).eq_of_le' le_sup_left le_top (by simp [this, U.rk_tail h, lenTo_eq_self _ l]) (by simp [U.rk_tail h]))

theorem saturated (a n) : Saturated (tail n ⊔ (U.row a).lin.range) := by
  obtain ⟨H, f, e⟩ := exists_head (k := Const F) n
  rw [← Submodule.map_top, ← e, Submodule.map_sup, sup_left_comm,
    sup_eq_left.2 (show (tail n).map (U.row a).lin ≤ tail n from Submodule.map_le_iff_le_comap.2 fun _ => lower_mem (U.act a))]
  exact (saturated_tail n).sup_of_field (f.map _)

def image (a : 𝒪 F) : Submodule (Const F)ᵐᵒᵖ (ℕ → Const F) := ⨅ n, tail n ⊔ (U.row a).lin.range

theorem image_eq (h : a ⫫ U.sites) {r} (w : Within r s (a : F)) :
    ∀ᶠ n in atTop, U.image a = tail n ⊔ (U.row a).lin.range ∧ Rk ⊤ (U.image a) = len (a : F) := by
  have r {n : ℕ} (l : ⌈s⌉₊ ≤ n) := (U.rk_tail h n).trans (len_eq_lenTo (w.rks_eq_one (Nat.ceil_le.1 l))).symm
  filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n l
  refine (and_iff_left_of_imp fun e => by rw [e, r l]).2 (le_antisymm (iInf_le _ n) (le_iInf fun m => ?_))
  obtain p | p := le_total m n
  · exact sup_le_sup_right (tail_anti p) _
  · exact ((U.saturated a m).eq_of_le' (sup_le_sup_right (tail_anti p) _) le_top (by rw [r l, r (l.trans p)]) (by simp [U.rk_tail h])).ge

theorem rk_image (h : a ⫫ U.sites) {r} (w : Within r s (a : F)) : Rk ⊤ (U.image a) = len (a : F) := (U.image_eq h w).exists.choose_spec.2

theorem exists_conj {ξ : 𝒪 F} (h : ξ ⫫ U.sites) (w : Within (1 / 2) 2 (ξ : F)) (l : len (ξ : F) = 1) :
    ∃ α : (Row (Const F))ˣ, U.row ξ * α.1 = α.1 * toeplitzHom X := by
  have w' n : Within _ _ ((ξ ^ n : 𝒪 F) : F) := w.pow n
  have e n := (U.image_eq (pow_apart h) (w' n)).mono fun _ => And.left
  have r (n : ℕ) : Rk ⊤ (U.image (ξ ^ n)) = n := by
    rw [U.rk_image (pow_apart h) (w' n)]
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ, Levels.len_coe_mul, i, l]; simp
  obtain ⟨u, s⟩ : ∃ u, ∀ φ, ∃ c : (Const F)ᵐᵒᵖ, φ - c • u ∈ U.image (ξ ^ 1) := by
    obtain ⟨N, e⟩ := (e 1).exists
    obtain ⟨u, s⟩ := exists_eq_span (finite_of_tail (le_sup_left.trans e.ge)).fg_top (Saturated.quotient (e ▸ U.saturated ..)) (by simpa using (r 1).le)
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ u
    exact ⟨u, fun φ => (Submodule.mem_span_singleton.1 (s.le (x := Submodule.mkQ _ φ) trivial)).imp fun c e => (Submodule.Quotient.eq _).1 e.symm⟩
  have step n : ((Const F)ᵐᵒᵖ ∙ U.row (ξ ^ n) u) ⊔ U.image (ξ ^ (n + 1)) = U.image (ξ ^ n) := by
    obtain ⟨N, a, b, c⟩ := ((e n).and ((e (n + 1)).and (e 1))).exists
    rw [a, b, pow_succ, U.row_mul (pow_apart h) h, sup_left_comm]
    refine le_antisymm (sup_le_sup_left (sup_le (by simp) fun _ ⟨φ, e⟩ => ⟨_, e⟩) _) (sup_le le_sup_left ?_)
    rintro _ ⟨φ, rfl⟩
    obtain ⟨d, m⟩ := s φ
    rw [c, pow_one] at m
    obtain ⟨t, m, _, ⟨ψ, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    rw [← add_eq_of_eq_sub' e, add_left_comm, map_add, map_add, map_smul]
    exact Submodule.add_mem_sup (lower_mem _ m) (Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨d, rfl⟩) ⟨ψ, rfl⟩)
  have o := LinearMap.proj_surjective (R := (Const F)ᵐᵒᵖ) (φ := fun _ : Fin 1 => ℕ → Const F) 0
  obtain ⟨S, i, b, -⟩ := exists_split (m := 1) (J := fun n => (U.image (ξ ^ n)).comap (.proj 0)) (u := fun n _ => U.row (ξ ^ n) u) (e := 1)
    (eq_top_iff.2 fun x _ => (Submodule.mem_iInf _).2 fun _ => Submodule.mem_sup_right ⟨x 0, by simp [row_one]⟩)
    (fun n => Submodule.map_injective_of_injective (f := .proj 0) (fun _ _ e => funext (Fin.forall_fin_one.2 e))
      (by simpa [Submodule.map_comap_eq_of_surjective o, Submodule.map_span] using step n))
    (fun n => by simpa [Rk.comap_eq o, r, ENNReal.add_right_inj] using Rk.add_of_le le_top (le_sup_right.trans (step n).le))
    (fun n => (e n).exists.imp fun N e x t => e.ge (Submodule.mem_sup_left (t 0)))
    (fun N => (eventually_ge_atTop (2 * N)).mono fun n p x m => Fin.forall_fin_one.2 fun l q => (one_mul _).trans <| mem_tail.1 (sup_le le_rfl
      (U.range_le (pow_apart h) (le_trans (EReal.coe_le_coe (by rify at p; linarith)) (w' n).le)) ((Submodule.mem_iInf _).1 m N)) l q)
    (by simp)
  refine ⟨⟨S.β 0, S.α 0, by simp [S.orth, i], by simpa using S.sum⟩, Row.ext fun m n => ?_⟩
  have : toeplitzHom X (unit n) = (unit (n + 1) : ℕ → Const F) := ser.injective (by simp [pow_succ'])
  simp [Row.entry, this, b, U.row_pow h, pow_succ' (U.row ξ)]

structure Basis (T : SeriesSpace F) where
  α : (Row (Const F))ˣ
  ξ : 𝒪 F
  apart : ξ ⫫ U.sites
  sites : Lies (range T.frame) U.sites
  lies : Lies (range T.frame) α.1
  var : U.row ξ * α.1 = α.1 * toeplitzHom X
  act {a : 𝒪 F} : a ⫫ T.frame → U.row a * α.1 = α.1 * toeplitzHom (T.act a)

theorem exists_basis : ∃ T, Nonempty (U.Basis T) := by
  obtain ⟨ξ, h, w, l⟩ := exists_parameter (F := F) U.sites
  obtain ⟨α, var⟩ := U.exists_conj h w l
  let ρ a := ser ((α⁻¹.1 * U.row a * α.1 : Row _) (unit 0))
  have key {a} (k : a ⫫ (U.sites, ξ, α.1)) : SemiconjBy α.1 (toeplitzHom (ρ a)) (U.row a) := by
    rw [SemiconjBy, ← eq_toeplitz_of_commute_X (M := α⁻¹.1 * U.row a * α.1)]
    · simp [mul_assoc]
    have : Commute (U.row a) (U.row ξ) := by
      rw [commute_iff_eq, ← U.row_mul (by apart!) h, ← U.row_mul h (by apart!), (Apart.comm (by apart!) : Commute a ξ)]
    rw [← α.inv_mul_eq_iff_eq_mul.2 var]; simp [commute_iff_eq, mul_assoc, this.left_comm]
  have uniq {A f g} (p : SemiconjBy α.1 (toeplitzHom f) A) (q : SemiconjBy α.1 (toeplitzHom g) A) : f = g := toeplitz_injective (α.isUnit.mul_left_cancel (p.trans q.symm))
  have dvd {a b f g} (d : a ∣ b) (h : a ⫫ U.sites) (k : b ⫫ U.sites) (p : SemiconjBy α.1 (toeplitzHom f) (U.row a))
      (q : SemiconjBy α.1 (toeplitzHom g) (U.row b)) : f ∣ g := by
    obtain ⟨c, rfl, l⟩ := exists_cofactor d h k
    have : toeplitzHom g = toeplitzHom f * (α⁻¹.1 * U.row c * α.1) := α.isUnit.mul_left_cancel (by rw [q, ← mul_assoc, p, U.row_mul h l]; simp [mul_assoc])
    exact ⟨ρ c, by simpa [ρ] using congr(ser ($this (unit 0)))⟩
  have pow (n : ℕ) : SemiconjBy α.1 (toeplitzHom (X ^ n)) (U.row (ξ ^ n)) := by rw [map_pow, U.row_pow h]; exact SemiconjBy.pow_right var.symm n
  have div {a b : 𝒪 F} {r s} (p : Within r s (a : F)) (q : Within (1 / 2) 2 (b : F)) {n : ℕ} (l : 2 * s ≤ n) : a ∣ b ^ n :=
    let ⟨c, v, e⟩ := p.divides (le_trans (EReal.coe_le_coe (by linarith)) (q.pow n).le); ⟨.mk c v, 𝒪.ext e⟩
  obtain ⟨τ, -, one, e, -⟩ := Act.exists_of_partial (w := (U.sites, ξ, α.1)) ρ apart_unit
    (fun g e a k => uniq (key (e ▸ k.smul g)) (by
      simp only [Prod.smul_mk, Prod.mk.injEq] at e; simpa [SemiconjBy, e, U.row_copy (apart_prod.1 k).1] using congrArg (g • ·) (key k).eq))
    (fun a b p q => uniq (key (add_apart p q)) (by rw [map_add, U.row_add (by apart!) (by apart!)]; exact (key p).add_right (key q)))
    fun a b p q => uniq (key (mul_apart p q)) (by rw [map_mul, U.row_mul (by apart!) (by apart!)]; exact (key p).mul_right (key q))
  obtain ⟨z, L⟩ := exists_frame ((U.sites, ξ, α.1), τ)
  obtain ⟨L, L'⟩ := lies_prod.1 L
  have sites := (lies_prod.1 L).1
  have act {a} (k : a ⫫ z) : SemiconjBy α.1 (toeplitzHom (τ a)) (U.row a) := e a (L.of_frame k) (L'.of_frame k) ▸ key (L.of_frame k)
  have : τ.Unital := ⟨uniq (act one_apart) (by simp [row_one])⟩
  refine ⟨⟨z, τ, L', fun {a} k => uniq (act (by apart)) ?_, fun {a} k ⟨s, p⟩ => ?_, ?_⟩, α, ξ, h, sites, (lies_prod.1 (lies_prod.1 L).2).2, var,
    fun k => (act k).symm⟩
  · rw [U.row_const (sites.of_frame k)]
    have t φ : toeplitzHom (C a) φ = a • φ := funext fun _ => toeplitz_C
    have : α.1 ⫫ a := by have := L.of_frame k; apart!
    exact DFunLike.ext _ _ fun φ => by simpa [t] using α.1.apply_const_mul (fun _ _ => (Row.entry_apart this).comm) φ
  · have r : (U.row a).lin.range.comap α.1.lin = vecs (img (τ a)) := by
      ext φ
      refine ⟨fun ⟨ψ, e⟩ => mem_img.2 ⟨ser (α⁻¹.1 ψ), ?_⟩, fun m => ?_⟩
      · have := congr(ser (α⁻¹.1 $e))
        simp only [Row.lin_apply, ← Row.mul_apply, (act k).units_inv_symm_left.eq] at this
        simpa [serMap] using this.symm
      · obtain ⟨q, e⟩ := mem_img.1 (mem_vecs.1 m)
        exact ⟨α.1 (ser.symm q), (DFunLike.congr_fun (act k).eq.symm (ser.symm q)).trans (congrArg α.1 (ser.injective (ser_toeplitz.trans (by simp [e]))))⟩
    have o : Surjective α.1.lin := fun φ => ⟨α⁻¹.1 φ, congr($α.mul_inv φ)⟩
    obtain ⟨N, t⟩ := (α⁻¹.1.eventually ⌈2 * s⌉₊).exists
    have : U.image a = (U.row a).lin.range := le_antisymm (iInf_le_of_le N (sup_le (o.forall.2 fun φ m => r.ge (mem_img.2
      ((dvd (div p w (Nat.le_ceil _)) (sites.of_frame k) (pow_apart h) (act k) (pow _)).trans
        (mem_tail_iff_dvd.1 (by simpa [-Row.mul_apply, ← Row.mul_apply] using t _ m))))) le_rfl)) (le_iInf fun _ => le_sup_right)
    rw [← U.rk_image (sites.of_frame k) p, this, ← Rk.comap_eq o, r]; exact along_eq ..
  · obtain ⟨η, k, p, -⟩ := exists_parameter (F := F) z
    have := sites.of_frame k
    exact ⟨η, _, _, 4, k, by simp, p, map_pow τ.toRingHom η 4 ▸ dvd (div w p (by norm_num)) h (pow_apart this) var.symm (act (pow_apart k)),
      dvd (div p w (by norm_num)) this (pow_apart h) (act k) (pow 4)⟩

end Space
end QuaternionForms.DiscComparison
