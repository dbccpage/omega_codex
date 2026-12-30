import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.DefinableOperators

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology

variable {k R E : Type} [OpField k] [NRing R] [VField E] [Powers R]

variable (k R E) in
structure Setup where
  c : k →ᵣ R
  σ : R →+* 𝒪 E
  serves : c.Serves
  pw (s : NNReal) : Within s s (σ (pw s) : E)
  transverse : Transverse c σ

namespace Setup
variable (S : Setup k R E)

def F : Type := definable (gen S.σ)
instance : Ring S.F := inferInstanceAs (Ring (definable (gen S.σ)))
def val : S.F →+* E := (definable (gen S.σ)).subtype
def of : R →+* S.F := (gen S.σ).codRestrict (definable (gen S.σ)) apply_mem
def const : k →+* S.F := S.of.comp S.c.toRingHom

variable {S} {a b : S.F} {T T' : Set R} {g : 𝔖} {θ η : kˣ} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem ext (h : S.val a = S.val b) : a = b := Subtype.ext h
@[simp] theorem of_const (q) : S.of (S.c q) = S.const q := rfl
@[simp] theorem rank_const (q) : ‖S.val (S.const q)‖ = ‖q‖ := rank_ringHom (S.val.comp S.const) q
theorem v_of (r) : 0 ≤ v (S.val (S.of r)) := (S.σ r).v_nonneg

theorem splits (a : S.F) (s : ℝ) : ∃ b, Splits s (S.val a) (S.val b) ∧ ∃ e f, e * e = e ∧ f * f = f ∧ ‖e‖ = ‖S.val b‖ ∧ ‖f‖ = ‖S.val b‖ ∧
    b * S.const e = b ∧ S.const f * b = b ∧ S.const e * a * b = S.const e ∧ b * a * S.const f = S.const f :=
  let ⟨b, m, h, e, f, i, j, n, n', p, q, x, y⟩ := exists_splits_mem S.pw S.transverse a.2 s
  ⟨⟨b, m⟩, h, e, f, i, j, n, n', ext p, ext q, ext x, ext y⟩

def InBicommutantOfCountable (T : Set R) (a : S.F) : Prop := T.Countable ∧ ∀ y, (∀ r ∈ T, Commute (S.of r) y) → Commute a y

variable (S) in
def Swaps (g : 𝔖) (T : Set R) (θ : kˣ) : Prop := ∀ r ∈ T, S.const θ * S.of r = S.of (g • r) * S.const θ

theorem exists_on (a : S.F) : ∃ T, InBicommutantOfCountable T a :=
  (exists_over a.2).imp fun _ h => ⟨h.1, fun y k => ext (h.2 (S.val y) fun r m => (k r m).map S.val)⟩

variable (S) in
theorem exists_swaps (g : 𝔖) (n : T.Countable) (U : Set Site := ∅) (m : U.Countable := by simp) (f : ∀ s ∈ U, g s = s := by simp) :
    ∃ θ, S.Swaps g T θ ∧ Lies Uᶜ (θ : k) :=
  (exists_swap S.serves g n U m f).imp fun _ h => ⟨fun r m => by simpa using congrArg S.of (h.2 r m), h.1⟩

@[simp] theorem cancel : a * S.const θ * S.const ↑θ⁻¹ = a := by simp [mul_assoc, ← map_mul]
@[simp] theorem cancel' : a * S.const ↑θ⁻¹ * S.const θ = a := by simp [mul_assoc, ← map_mul]

theorem Swaps.inv (h : S.Swaps g T θ) {r} (m : r ∈ T) : SemiconjBy (S.const ↑θ⁻¹) (S.of (g • r)) (S.of r) :=
  SemiconjBy.units_inv_symm_left (a := θ.map S.const.toMonoidHom) (h r m)

theorem InBicommutantOfCountable.congr (o : InBicommutantOfCountable T a) (h : S.Swaps g T θ) (k : S.Swaps g T η) (e : SemiconjBy (S.const θ) a b) : SemiconjBy (S.const η) a b := by
  simpa [← map_mul] using e.mul_left (o.2 _ fun r m => .symm ((h.inv m).mul_left (k r m))).symm

theorem exists_copy (g : 𝔖) (a : S.F) : ∃ b, ∀ T θ, InBicommutantOfCountable T a → S.Swaps g T θ → SemiconjBy (S.const θ) a b := by
  obtain ⟨U, o⟩ := exists_on a
  obtain ⟨η, h, -⟩ := S.exists_swaps g o.1
  refine ⟨S.const η * a * S.const ↑η⁻¹, fun T θ p k => ?_⟩
  obtain ⟨ζ, z, -⟩ := S.exists_swaps g (o.1.union p.1)
  exact p.congr (fun r m => z r (.inr m)) k (o.congr h (fun r m => z r (.inl m)) cancel'.symm)

instance : SMul 𝔖 S.F := ⟨fun g a => (exists_copy g a).choose⟩

theorem InBicommutantOfCountable.swap (o : InBicommutantOfCountable T a) (h : S.Swaps g T θ) : SemiconjBy (S.const θ) a (g • a) := (exists_copy g a).choose_spec T θ o h

theorem InBicommutantOfCountable.eq (o : InBicommutantOfCountable T a) (h : S.Swaps g T θ) (e : SemiconjBy (S.const θ) a b) : g • a = b :=
  (θ.isUnit.map S.const).mul_right_cancel ((o.swap h).eq.symm.trans e)

theorem InBicommutantOfCountable.smul (o : InBicommutantOfCountable T a) (g : 𝔖) : InBicommutantOfCountable ((g • ·) '' T) (g • a) := by
  obtain ⟨θ, h, -⟩ := S.exists_swaps g o.1
  refine ⟨o.1.image _, fun y k => ?_⟩
  have := ((o.swap h).mul_left (o.2 _ fun r m => ((h.inv m).mul_left (k _ ⟨r, m, rfl⟩).symm).mul_left (h r m) |>.symm).symm).mul_left
    (SemiconjBy.units_inv_symm_left (a := θ.map S.const.toMonoidHom) (o.swap h))
  exact .symm (by simpa [← mul_assoc, ← map_mul, Commute] using this)

theorem exists_swap (g : 𝔖) {A : Set S.F} (n : A.Countable) (U : Set Site := ∅) (m : U.Countable := by simp) (f : ∀ s ∈ U, g s = s := by simp) :
    ∃ θ : kˣ, Lies Uᶜ (θ : k) ∧ ∀ a ∈ A, g • a = S.const θ * a * S.const ↑θ⁻¹ := by
  choose T o using exists_on (S := S)
  obtain ⟨θ, h, l⟩ := S.exists_swaps g (n.biUnion fun a _ => (o a).1) U m f
  exact ⟨θ, l, fun a m => (o a).eq (fun r k => h r (mem_biUnion m k)) cancel'.symm⟩

@[simp] theorem smul_of (g : 𝔖) (r) : g • S.of r = S.of (g • r) :=
  let ⟨_, h, _⟩ := S.exists_swaps g (countable_singleton r); InBicommutantOfCountable.eq (by simp [InBicommutantOfCountable]) h (h r rfl)

instance : MulSemiringAction 𝔖 S.F where
  one_smul a := (exists_on a).choose_spec.eq (θ := 1) (by simp [Swaps]) (by simp)
  mul_smul g h a := by
    obtain ⟨T, o⟩ := exists_on a
    obtain ⟨η, p, -⟩ := S.exists_swaps h o.1
    obtain ⟨θ, q, -⟩ := S.exists_swaps g (o.smul h).1
    exact o.eq (θ := θ * η) (fun r m => by simpa [mul_smul] using (SemiconjBy.mul_left (q _ ⟨r, m, rfl⟩) (p r m)).eq)
      (by simpa using ((o.smul h).swap q).mul_left (o.swap p))
  smul_zero g := by simpa only [smul_zero, map_zero] using smul_of (S := S) g 0
  smul_one g := by simpa only [smul_one, map_one] using smul_of (S := S) g 1
  smul_add g a b := by obtain ⟨θ, -, h⟩ := exists_swap g (to_countable {a, b, a + b}); simp [h, mul_add, add_mul]
  smul_mul g a b := by obtain ⟨θ, -, h⟩ := exists_swap g (to_countable {a, b, a * b}); simp [h, ← mul_assoc]

@[simp] theorem smul_const (g : 𝔖) (q) : g • S.const q = S.const (g • q) := by rw [← of_const, smul_of, ← map_smul]; rfl

theorem exists_seq (a : S.F) : ∃ x : ℕ → R, InBicommutantOfCountable (range x) a :=
  let ⟨_, n, h⟩ := exists_on a
  (countable_iff_exists_subset_range.1 n).imp fun x l => ⟨countable_range x, fun y k => h y fun r m => k r (l m)⟩

theorem exists_apart (p : a ⫫ z) : ∃ x : ℕ → R, InBicommutantOfCountable (range x) a ∧ x ⫫ z := by
  obtain ⟨x, o⟩ := exists_seq a
  obtain ⟨g, e, q⟩ := p.exists_copy x
  have := o.smul g
  rw [e, ← range_comp] at this
  exact ⟨g • x, this, q⟩

instance : NRing S.F where
  lies a := let ⟨x, o⟩ := exists_seq a
    (Nominal.lies x).of fun g e => o.eq (θ := 1) (by simp [Swaps, show ∀ n, g • x n = x n from congrFun e]) (by simp)
  commute p := let ⟨_, o, p⟩ := exists_apart p; let ⟨_, o', p⟩ := exists_apart p.symm
    o.2 _ <| forall_mem_range.2 fun m => .symm <| o'.2 _ <| forall_mem_range.2 fun n => ((p.apply n).symm.apply m).symm.comm.map _

theorem regular (a : S.F) : ∃ b, a * b * a = a := by
  have := (isClosed_definable (σ := gen S.σ)).completeSpace_coe
  obtain ⟨b, -, h⟩ := ekeland_variational_principle (X := (definable (gen S.σ) : Set E)) (f := fun b => ‖S.val a - S.val a * b * S.val a‖) (by fun_prop)
    (fun _ => norm_nonneg _) one_half_pos 0
  obtain ⟨b, h⟩ : ∃ b, ∀ y, ‖S.val (a - a * b * a)‖ ≤ ‖S.val (a - a * y * a)‖ + 1 / 2 * dist (S.val y) (S.val b) := ⟨b, h⟩
  refine ⟨b, (sub_eq_zero.1 (ext (eq_zero_of_rks fun s => ?_))).symm⟩
  obtain ⟨d, k, -⟩ := splits (a - a * b * a) s
  have := h (b + (1 - b * a) * d * (1 - a * b))
  rw [show a - a * (b + (1 - b * a) * d * (1 - a * b)) * a = a - a * b * a - (a - a * b * a) * d * (a - a * b * a) by noncomm_ring] at this
  generalize a - a * b * a = x at *
  simp only [map_add, map_sub, map_mul, dist_self_add_left, k.rank_rest] at this
  grw [rank_mul_le_mid, k.rank] at this
  exact le_antisymm (by linarith) (rks_nonneg ..)

theorem le_rank_mul (p : a ⫫ b) : ‖S.val a‖ * ‖S.val b‖ ≤ ‖S.val (a * b)‖ := by
  refine le_of_tendsto' ((tendsto_rks_atTop _).mul (tendsto_rks_atTop _)) fun s => ?_
  have K {γ : Type} [MulAction 𝔖 γ] {z : γ} {a : S.F} (p : a ⫫ z) :
      ∃ e x, ‖e‖ = rks s (S.val a) ∧ S.const e * a * x = S.const e ∧ (e, x) ⫫ z := by
    obtain ⟨x, h, e, _, -, -, n, -, -, -, q, -⟩ := splits a s
    obtain ⟨g, f, p⟩ := p.exists_copy (e, x)
    exact ⟨g • e, g • x, by simp [n, h.rank], by simpa [f] using congrArg (g • ·) q, p⟩
  obtain ⟨e, x, m, X, q⟩ := K p
  obtain ⟨f, y, n, Y, r⟩ := K (p.prod q).symm
  simp only [prod_apart, apart_prod] at q r
  casesm* _ ∧ _
  let φ : k →ᵣ S.F := ⟨S.const, by simp⟩
  have : S.const (e * f) = φ e * φ f * (a * b) * (x * y) := by
    rw [(by apart : φ f ⫫ a).comm.mul_mul_mul_comm, (by apart : φ f * b ⫫ x).comm.mul_mul_mul_comm, map_mul]; exact congrArg₂ _ X.symm Y.symm
  rw [← m, ← n, ← (by apart : e ⫫ f).rank_mul, ← rank_const (S := S), this, map_mul, map_mul]
  exact rank_mul_le_mid ..

theorem rank_mul (p : a ⫫ b) : ‖S.val (a * b)‖ = ‖S.val a‖ * ‖S.val b‖ := by
  obtain ⟨x, e, q⟩ := p.exists_fresh (regular a) fun g f x e => by simpa [f] using congrArg (g • ·) e
  have r : 1 - a * x ⫫ b := by apart
  have A := le_rank_mul r
  have B := rank_frobenius (S.val (1 - a * x)) (S.val b) (S.val a)
  simp only [← map_mul] at B
  rw [← p.comm.right_comm, one_sub_mul _ a, e, sub_self, zero_mul, map_zero, norm_zero, ← p.comm] at B
  replace e : S.val a * S.val x * S.val a = S.val a := congrArg S.val e
  rw [map_sub, map_one, map_mul, rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e] at A
  linarith [le_rank_mul p]

variable (S) in
@[reducible] def cField : CField S.F where
  toRing := inferInstance
  toMulSemiringAction := inferInstance
  toMetricSpace := inferInstanceAs (MetricSpace (definable (gen S.σ)))
  norm a := ‖S.val a‖
  dist_eq a b := OpField.dist_eq (S.val a) (S.val b)
  norm_one := OpField.norm_one (R := E)
  rank_mul_le_left a b := rank_mul_le_left (S.val a) (S.val b)
  rank_mul_le_right a b := rank_mul_le_right (S.val a) (S.val b)
  rank_add a b c d := rank_add (R := E) (congrArg S.val a) (congrArg S.val b) (congrArg S.val c) (congrArg S.val d)
  regular := regular
  complete := isClosed_definable.completeSpace_coe
  lies := NRing.lies
  tensor p := ⟨p.comm, rank_mul p⟩
  exists_fraction := let ⟨q, h⟩ := OpField.exists_fraction (R := k); ⟨S.const q, by simpa using h⟩
  swaps g U x n f := let ⟨θ, l, e⟩ := exists_swap g (countable_range x) U n f
    ⟨S.const θ, θ.isUnit.map _, l.of (by simp +contextual), by simp [e]⟩
  const := S.const.range
  isClosed_const := (Isometry.of_dist_eq (β := definable (gen S.σ)) (f := S.const)
    (AddMonoidHomClass.isometry_of_norm (S.val.comp S.const) rank_const).dist_eq).isClosedEmbedding.isClosed_range
  smul_const g _ := fun ⟨q, e⟩ => ⟨g • q, by simp [← e]⟩
  regular_const := fun ⟨q, e⟩ => let ⟨r, h⟩ := OpField.regular q; ⟨_, ⟨r, rfl⟩, by simp only [← e, ← map_mul, h]⟩
  fraction_const := let ⟨q, h⟩ := OpField.exists_fraction (R := k); ⟨_, ⟨q, rfl⟩, by simpa using h⟩
  swaps_const g U x n f := let ⟨θ, l, e⟩ := exists_swap g (countable_range x) U n f
    ⟨_, ⟨θ, rfl⟩, θ.isUnit.map _, l.of (by simp +contextual), by simp [e]⟩

theorem exists_unipotent (n : a * a = 0) (h : 0 ≤ v (S.val a)) : ∃ u : S.Fˣ, 0 ≤ v (S.val u) ∧ 0 ≤ v (S.val ↑u⁻¹) ∧ ↑u = 1 + a :=
  ⟨⟨1 + a, 1 - a, by simp [mul_sub, add_mul, n], by simp [mul_add, sub_mul, n]⟩, le_v_add v_one.ge h, le_v_sub v_one.ge h, rfl⟩

theorem isValuation : @IsValuation _ S.cField fun a => v (S.val a) := by
  let := S.cField
  have near (a : S.F) (s : ℝ) : ∃ b, s ≤ v (S.val b) ∧ dist a b = rks s (S.val a) :=
    let ⟨b, h, _⟩ := splits a s; ⟨a - a * b * a, h.rest, (dist_self_sub_right ..).trans h.rank_first⟩
  refine ⟨v_zero, ?_, fun _ _ => VField.isValuation.add (E := E) .., fun _ _ => v_add_v_le (E := E) .., fun a => Metric.mem_closure_iff.2 fun ε p => ?_,
    fun a s => ?_, fun {ε} p => ?_⟩
  · rintro _ ⟨q, rfl⟩ n
    refine le_antisymm (not_lt.1 fun h => n ?_) (v_of (S.c q))
    obtain ⟨r, e⟩ := OpField.regular q
    exact ext (norm_eq_zero.1 ((rks_of_regular (v_of (S := S) (S.c r)) (by simp only [of_const, ← map_mul, e]) le_rfl).symm.trans (rks_eq_zero h)))
  · obtain ⟨s, l⟩ := ((tendsto_rks_atBot (S.val a)).eventually_lt_const p).exists
    obtain ⟨b, h⟩ := near a s
    exact ⟨b, (EReal.bot_lt_coe s).trans_le h.1, h.2.trans_lt l⟩
  · obtain ⟨b, h, e, f, i, j, n, n', be, fb, X, Y⟩ := splits a s
    obtain ⟨_, ⟨w, rfl⟩, W⟩ := exists_conjugate j i (n'.trans n.symm)
    apply_fun S.const at i j W
    simp only [map_mul] at i j W
    have q : b * a * b = b := ext h.quasi
    have q' x : x * b * a * b = x * b := by rw [mul_assoc x, assoc q]
    obtain ⟨g, g₁, g₂, G⟩ := exists_unipotent (a := S.const e - a * b) (by simp [mul_sub, sub_mul, ← mul_assoc, i, X, assoc be, q'])
      (le_v_sub (v_of (S.c e)) h.left)
    obtain ⟨u, u₁, u₂, U⟩ := exists_unipotent (a := S.const f - b * a) (by simp [mul_sub, sub_mul, ← mul_assoc, j, Y, fb, q])
      (le_v_sub (v_of (S.c f)) h.right)
    replace G : S.const e * g = g * a * b := by simp [G, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, i, X, q']
    replace U : u * S.const w * S.const e = b * a * u * S.const w := by
      rw [assoc W.symm, ← mul_assoc]; congr 1; simp [U, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, j, Y, q]
    have U' x : x * u * S.const w * S.const e = x * b * a * u * S.const w := by simpa only [mul_assoc] using congrArg (x * ·) U
    have w₁ := v_mul_nonneg u₁ (v_of (S := S) (S.c w))
    have Z : rks s (S.val (g * (a - a * b * a) * (u * S.const w))) = 0 :=
      le_antisymm ((rks_mul_int_le w₁ ..).trans ((rks_int_mul_le g₁ ..).trans h.null.le)) (rks_nonneg ..)
    refine ⟨g, u * w.map S.const.toMonoidHom, g₁, g₂, w₁, v_mul_nonneg (v_of (S.c ↑w⁻¹)) u₂, _, ⟨e, rfl⟩, i, g * a * b * a * u * S.const w,
      g * (a - a * b * a) * (u * S.const w), S.const ↑w⁻¹ * ↑u⁻¹ * b * ↑g⁻¹, ?_, ?_, ?_, ?_,
      (h.inv.trans (v_le_mul_left (v_mul_nonneg (v_of (S.c ↑w⁻¹)) u₂) _)).trans (v_le_mul_right g₂ _), le_v_of_rks Z,
      Metric.mem_closure_iff.2 fun ε p => ?_⟩
    · simp [mul_sub, sub_mul, ← mul_assoc]
    · simp [← mul_assoc, G, U', q']
    · simp [mul_sub, sub_mul, ← mul_assoc, G, U', q']
    · simp only [← mul_assoc, cancel, Units.mul_inv_cancel_right, q']; simp [← G]
    · obtain ⟨r, l, o⟩ := ((((tendsto_rks_right s _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually_lt_const (Z.trans_lt p)).and
        self_mem_nhdsWithin).exists
      obtain ⟨y, h⟩ := near (g * (a - a * b * a) * (u * S.const w)) r
      exact ⟨y, (EReal.coe_lt_coe_iff.2 o).trans_le h.1, h.2.trans_lt l⟩
  · obtain ⟨x, m, W, -⟩ := exists_power S.pw (ε / 2)
    have i := Ring.mul_inverse_cancel _ W.unit
    exact ⟨⟨⟨x, m⟩, ⟨_, inv_mem m i⟩, ext i, ext (mul_eq_one_symm i)⟩, lt_of_lt_of_le (mod_cast half_pos p) W.le,
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) W.inv⟩

variable (S) in
theorem exists_point : ∃ x : Pt R, ∀ s r, x.lenTo s r = lenTo s (S.σ r : E) := by
  let : VField S.F := { toCField := S.cField, v := _, isValuation := isValuation }
  have e (s) (a : S.F) : rks s a = rks s (S.val a) := by
    obtain ⟨b, h, -⟩ := splits a s
    obtain ⟨d, k⟩ := exists_splits s a
    have l : rks s (S.val a) ≤ rks s a := le_of_forall_gt fun _ h => let ⟨b, p, q⟩ := exists_of_rks_lt h; (rks_le (b := S.val b) p _).trans_lt q
    exact k.rank.symm.trans (splits_of (b := S.val d) (congrArg S.val k.quasi) k.left k.right k.inv (l.trans k.rank.ge)).rank
  refine ⟨NHom.pt (E := S.F) ⟨S.of.codRestrict (integers S.F) v_of, fun g r => 𝒪.ext (smul_of g r).symm⟩, fun s r => ?_⟩
  simp only [NHom.lenTo_pt, lenTo, e]; rfl

end Setup

theorem IsRigid.exists_point [h : HasConst R] {t} {σ : R →ₙ+* 𝒪 E} (r : IsRigid t) (g : Good t σ) (o : 0 < ‖(σ 1 : E)‖) :
    ∃ x : Pt R, ∀ s a, t s a = s - x.lenTo s a := by
  obtain ⟨k, _, c, s⟩ := h.out
  obtain ⟨υ, G, o, T⟩ := r.exists_transverse s g o
  obtain ⟨x, e⟩ := Setup.exists_point ⟨c, { υ with map_one' := o }, s, 
    fun s => within_iff_rks.2 ((G.pure r.pure s).imp_right fun h => (rks_le_one ..).antisymm (by simpa [o] using h)), T⟩
  exact ⟨x, fun s a => by rw [e]; exact ((G.vol s a).trans (by simp [o])).symm⟩

end QuaternionForms.Rigid
