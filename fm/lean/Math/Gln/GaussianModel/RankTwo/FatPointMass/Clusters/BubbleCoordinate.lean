import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction
import Gln.GaussianModel.RankTwo.Points.Rows.DiscModule

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Motives Maass Planes Points Rows Filter Polynomial Finset Lin.Sub
variable {τ : Scale} {Q : Width τ} [Q.Linear] {α κ : Type} [Finite κ] {θ ε v : ℝ} {s : Finset α} {c : α → Qbar}

section
variable {R : (τ → Qbar) → Prop} [PolyClosed R] {L : Lin} [Ranked L] (𝒜 : Acts Q R L) {p z : Qbar} {x : κ → L.M}

omit [Ranked L] in
theorem jet_affine_mem (h : Powers R p) (k : Powers R z) {Y : L.Sub Unit} (y : 𝒜.Stable Y) (m : 𝒜.jet κ (p * z) ε x ∈ Y.pow κ) :
    𝒜.jet κ z ε (𝒜.affine κ p 0 x) ∈ Y.pow κ := by
  have o := (IsOper.cut (Q.len ε)).comp (.affine h .zero)
  convert 𝒜.oper_mem (κ' := κ) o y m using 1
  rw [𝒜.oper_jet o (h.mul k), Acts.jet, 𝒜.oper_affine (.jet k _) h .zero]
  refine 𝒜.oper_ext fun i f => Polynomial.ext fun n => ?_
  have : taylor z (f.comp (C p * X)) = (taylor (p * z) f).comp (C p * X) := by simp [taylor_apply, comp_assoc, mul_add]
  simp +contextual [coeff_modByMonic_X_pow, this]

theorem scalar_mem_range (h : Powers R p) (m : x ∈ 𝒜.polys κ v) :
    (fun k => 𝒜.act (fun i => p ^ Q.len v i • 1) (fun _ => x k) ()) ∈ (𝒜.affine κ p 0).range := by
  obtain ⟨T, e⟩ : ∃ T : τ → Qbar[X] → Qbar[X], ∀ i f k, (T i f).coeff k = if k < Q.len v i then p ^ (Q.len v i - k) * f.coeff k else 0 :=
    ⟨fun i f => ∑ k ∈ range (Q.len v i), monomial k (p ^ (Q.len v i - k) * f.coeff k), by simp [coeff_monomial]⟩
  have o : IsOper R T := .of_monomials (fun i => by constructor <;> intros <;> ext <;> simp [e] <;> split_ifs <;> ring) fun n s =>
    ((Planes.IsPoly.const (h (n := fun i => Q.len v i - n i) ((Q.short_len v).mono (.of_forall fun _ => Nat.sub_le ..)))).mul
      ((IsOper.cut (Q.len v)).poly (.X_pow s))).congr (.of_forall fun i => by
        ext; simp only [e, coeff_C_mul, coeff_modByMonic_X_pow]; simp +contextual [coeff_X_pow])
  refine Lin.Map.mem_image.2 ⟨𝒜.oper κ κ T x, trivial, funext fun k => ?_⟩
  conv_rhs => rw [← 𝒜.mem_polys.1 m, 𝒜.cut_eq, Acts.rem, ← 𝒜.oper_C_mul (h (Q.short_len v)) (.cut _)]
  rw [Acts.affine, 𝒜.oper_oper (.affine h .zero) o fun i f => degree_mono fun k => by simp +contextual [e]]
  refine congrFun (𝒜.oper_ext fun i f => Polynomial.ext fun n => ?_) k
  simp only [C_0, add_zero, comp_C_mul_X_coeff, e, coeff_C_mul, coeff_modByMonic_X_pow]; split_ifs with l
  · rw [mul_right_comm, pow_sub_mul_pow _ l.le]
  · simp

theorem excess_le_coker {π : L.Map κ κ} {X V : L.Sub κ} (l : X ≤ V) (k : X ≤ π.ker) (h : ∀ V, π.image V ≤ V) (Z) : exc X Z ≤ exc V (π.image V ⊔ Z) := by
  have a := excess_sup_eq₂ V X Z; have b := excess_sup_eq₂ V (π.image V) Z
  rw [sup_of_le_left l] at a; rw [sup_of_le_left (h V), excess_image₄] at b
  linarith [excess_mono₃ (le_refl V) (sup_le (k.trans (π.preimage_mono bot_le)) (Lin.Map.image_le_iff.1 (h Z)))]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (D : Depth W) (Φ : Frame W Q)

theorem image_ball (σ : Q.scale = 1) (o : 0 ≤ θ) (hv : 0 ≤ v) : (D.scalar Φ θ).image (D.ball v) = D.ball (θ + v) := by
  have r := Q.ratio_N (Q.ratio_add (Q.ratio_len o) (Q.ratio_len hv))
  have b := D.range_scalar Φ hv
  rw [σ, mul_one] at r b
  have m := (D.acts Φ).act_mul (.scalar (Powers.nat D.p (Q.short_len θ))) (.scalar (Powers.nat D.p (Q.short_len v)))
  simp only [smul_mul_smul, ← pow_add, mul_one] at m
  rw [← b, ← Lin.Map.image_comp]
  refine (congrArg (·.range) m).symm.trans (Φ.range_modAt _ _ _ ((AllFields.SizeOn.pow _ r).mono_on le_rfl fun z n => ?_) ?_ (fun _ => by simp [D.p.2.ne_zero]) (add_nonneg o hv))
  · exact (congrArg (_ * ·) (Rows.size_prime n)).trans_le (mul_neg ..).le
  · simp only [Pi.inv_def, ← inv_pow]
    exact (AllFields.SizeOn.pow _ r).mono_on le_rfl fun z n => (congrArg ((θ + v) * ·) (size_prime_inv n)).le

theorem le_excess_ball_sup_jet_kernels (σ : Q.scale = 1) (p : ∀ j ∈ s, Powers (IntegralAtPrime W D.p) (c j)) {A : α → L.Sub Unit} (a : ∀ j, On Φ.sitesᶜ (A j)) (hv : 0 ≤ v) (o : 0 ≤ θ)
    (l : D.Θ ≤ θ + v) : exc ((D.acts Φ).polys κ v ⊓ (D.ball v).pow κ) (zeros κ (D.acts Φ) ε s c fun j => D.red (A j)) ≤
      exc ⊤ ((D.ball θ).pow κ ⊔ s.inf fun j => D.red ((Φ.jet κ ((D.p : ℕ) * c j) ε).ker ⊔ (A j).pow κ)) := by
  obtain ⟨π, e⟩ : ∃ π : ℝ → D.lin.Map κ κ, ∀ t x, π t x = fun k => D.scalar Φ t (fun _ => x k) () :=
    ⟨_, fun t x => funext fun k => ((D.acts Φ).oper_C_mul (Powers.nat D.p (Q.short_len t)) .id x k).trans (by rw [Acts.oper_id]; rfl)⟩
  have comm t (f : D.lin.Map κ κ) x : f (π t x) = π t (f x) := by
    rw [e, e]; exact Lin.Map.rel_graph.1 (by
      convert D.scalar_mem Φ (t := t) (Lin.Map.rel_graph (f := f) (x := x) |>.2 rfl) using 0
      exact iff_of_eq (congrArg (· ∈ f.graph) (by ext (_ | _) <;> rfl)))
  have range {t} (h : 0 ≤ t) : (π t).range = (D.ball t).pow κ := by
    rw [← mul_one t, ← σ, ← D.range_scalar Φ h, σ, mul_one]; ext y
    simp only [Lin.Map.mem_image, Lin.Sub.mem_pow, e]
    exact ⟨fun ⟨x, _, h⟩ k => ⟨fun _ => x k, trivial, h ▸ rfl⟩, fun h => by choose x _ h using h; exact ⟨(x · ()), trivial, funext fun k => congrFun (h k) ()⟩⟩
  have kill : (D.ball v).pow κ ≤ (π θ).ker := fun y m => by
    rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot, e]
    exact funext fun k => congrFun (Lin.Sub.mem_bot.1 (((image_ball D Φ σ o hv).trans (D.ball_eq_bot l)).le (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.1 m k, rfl⟩))) ()
  let U := (D.acts Φ).affine κ (D.p : ℕ) 0
  refine (excess_le_coker (V := U.range) (fun y m => ?_) (inf_le_of_right_le kill)
    (fun V => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (e θ x ▸ D.scalar_mem Φ m)) _).trans ?_
  · obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 ((range hv).ge m.2)
    rw [← (D.acts Φ).mem_polys.1 m.1, comm, e]; exact scalar_mem_range _ (.nat _) ((D.acts Φ).jet_mem_polys .zero ..)
  rw [excess_image₄, ← range o]
  refine excess_mono₃ le_rfl (sup_le (Lin.Map.image_le_iff.2 fun x _ => ?_) (le_trans (fun x m => ?_) (U.preimage_mono le_sup_right)))
  · simp only [Lin.Map.mem_preimage, comm]
    exact le_sup_left (a := (π θ).image U.range) (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩, rfl⟩)
  refine Lin.Map.mem_preimage.2 ((mem_zeros _).2 fun j n => jet_affine_mem _ (.nat _) (p j n) (D.stable Φ (on_redAt (a j))) ?_)
  have : (Φ.jet κ ((D.p : ℕ) * c j) ε).ker ⊔ (A j).pow κ ≤ (Φ.jet κ ((D.p : ℕ) * c j) ε).preimage ((A j).pow κ) :=
    sup_le (Lin.Map.preimage_mono _ bot_le) fun x m => Lin.Map.mem_preimage.2 (Φ.jet_mem (.adm _) _ (Φ.stable (a j)) m)
  rw [← Lax.map_pow]
  exact (Φ.reducesAt_jet _ _ _ ((Powers.nat _).mul (p j n))).mapsTo (fun x m => Lin.Map.mem_preimage.1 (this m)) x (inf_le (α := D.lin.Sub κ) n m)

end RankTwoForms.Mass.Discs
