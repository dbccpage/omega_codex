import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ZerosAndPoles
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.SmallIntegers
import Gln.GaussianModel.RankTwo.Planes.Shadows.LiouvilleReductions

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Sheaf Reduction Filter Topology Real
open GaussianFoundations.Motives (Qbar)
open NumberField (InfinitePlace)
variable {τ : Scale} {Q : Width τ} {L K : Lin} [World L] [Ranked K] {W : AllFields τ L} (F : Frame W Q) {φ : Spec L K} {ι ι' : τ → Type}
  {κ κ' : Type} [Finite κ] [Finite κ'] {d d' : τ → FldInt} {c C : ℝ} {a a' : ∀ i, Matrix (ι' i) (ι i) FldInt}

variable (W) in
theorem posDiv_infty (p : 0 < c) : PosDiv (c • W.infty) := PosDiv.smul ⟨W.infty_nonneg, by simp⟩ p

theorem sizeAt_infty {y : τ → Fld} (a : Adm fun i => datum.emb (y i)) (h : ∀ᶠ i in τ.𝒰, ‖toArch (y i)‖ ≤ 2 * exp (C * τ.N i)) :
    W.SizeAt (c • W.infty) (C • W.infty) fun i => datum.emb (y i) := by
  have n0 : (0 : ℝ) < fldDeg := mod_cast fldDeg_pos
  have := AllFields.SizeOn.of_abs (W := W) (Z := Function.support (c • W.infty).1) datum.emb a (.single none (C * fldDeg)) ?_
  · rwa [Finsupp.linearCombination_single, mul_smul, ← W.infty_eq] at this
  rintro v ⟨z, m, n⟩ e l
  obtain rfl : v = none := by
    by_contra ne
    rw [W.infty_eq datum.emb] at m
    exact n (AllFields.eq_zero_of_inf ((W.wide datum.emb).div_inf ne) (right_ne_zero_of_mul (right_ne_zero_of_mul m)))
  filter_upwards [h, (Scale.Poly.const (σ := τ) 2).le_exp (sub_pos.2 ((lt_div_iff₀ n0).2 (by simpa using l : C * fldDeg < e)))] with i h two
  have := NumberField.house_nonneg (y i)
  change NumberField.house _ ^ fldDeg ≤ _
  grw [house_le, h, ← Nat.cast_ofNat, two, ← exp_add, ← exp_nat_mul]
  exact (congrArg _ (by field)).le

theorem exists_inverse (h : Moderate d) (p : 0 < c) (v) : ∃ u, (red (c • W.infty) (sc F fun i => intEmb (d i)).graph).Rel u v ∧
    ((∀ᶠ i in τ.𝒰, ∀ v : InfinitePlace Fld, exp (c * τ.N i) ≤ v (d i)) → u = 0) := by
  obtain ⟨⟨C, C0, l⟩, D, -, cell⟩ := And.intro h.le (exists_const_le (τ := τ) Adele.cellSize)
  obtain ⟨b, hb⟩ := exists_nat_ge (exp (D + (C + c)))
  have b0 : (0 : ℝ) < b := (exp_pos _).trans_le hb
  have b1 : (b : Fld) ≠ 0 := mod_cast b0.ne'
  have scale (x : Fld) (n : ℕ) : ‖toArch (b ^ n * x)‖ = b ^ n * ‖toArch x‖ := by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, RCLike.norm_nsmul ℝ]; simp
  choose z hz using fun i => exists_round (toArch (b ^ τ.N i / d i))
  let y i : Fld := z i * (b : Fld)⁻¹ ^ τ.N i
  have eq i : b ^ τ.N i * y i = z i := by simp only [y, inv_pow]; field
  have near i : ‖toArch ((d i : Fld)⁻¹ - y i)‖ ≤ exp (-(C + c) * τ.N i) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos b0 (τ.N i))
    grw [← scale, mul_sub, eq, map_sub, ← div_eq_mul_inv, hz, cell i, ← hb, ← exp_nat_mul, ← exp_add]
    exact (congrArg _ (by ring)).le
  have small i {t} (l : t ≤ c) (big : ∀ v : InfinitePlace Fld, exp (t * τ.N i) ≤ v (d i)) : ‖toArch (y i)‖ ≤ 2 * exp (-t * τ.N i) := by
    grw [← sub_sub_cancel (d i : Fld)⁻¹ (y i), map_sub, norm_sub_le, near, two_mul]
    refine add_le_add (ArchOf.norm_le_iff.2 fun v => ?_) (by gcongr; linarith)
    grw [norm_toArch_apply, map_inv₀, ← big, neg_mul, exp_neg]
  have bounded i := small i p.le (by simpa using h.one_le i)
  have a : Adm fun i => datum.emb (y i) := by
    obtain ⟨E, -, two⟩ := exists_const_le (τ := τ) 2
    simp only [y, map_mul, map_pow]
    refine (size_int W (d := z) (C := log b + E) (.of_forall fun i => ?_)).adm.mul (.pow (n := τ.N) _ ⟨1, by simp⟩)
    grw [← eq, scale, bounded, add_mul, exp_add, ← two, mul_comm (log _), exp_nat_mul, exp_log b0]; simp
  have int : W.Integral (c • W.infty) fun i => datum.emb (y i) := by simpa using sizeAt_infty (W := W) (c := c) a (.of_forall bounded)
  have van : W.Vanishes (c • W.infty) fun i => 1 - intEmb (d i) * datum.emb (y i) := by
    have := sizeAt_infty (W := W) (c := c) (C := -c) (y := fun i => 1 - d i * y i) (by simpa [intEmb] using (Adm.const 1).sub ((h.adm W).mul a)) ?_
    · exact (this.mono (neg_smul c W.infty).le).congr (by simp [intEmb])
    filter_upwards [l] with i l
    grw [← mul_inv_cancel₀ (h.ne_zero i), ← mul_sub, map_mul, norm_mul_le, near, l, ← exp_add, ← one_le_two, one_mul]
    exact (congrArg _ (by ring)).le
  have one : W.Integral (c • W.infty) fun _ => 1 := .const 1
  have int' : W.Integral (c • W.infty) fun i => intEmb (d i) * datum.emb (y i) := (one.sub (van.mono (neg_nonpos.2 (posDiv_infty W p).nonneg))).congr (by simp)
  have r := F.reduces (.block Q) (.block Q) (Entries.scalar int')
  rw [← F.mod_congr _ _ (posDiv_infty W p) (a := fun _ => 1) .one (by simpa [sub_smul] using Entries.scalar (ι := fun i => Fin (Q i)) van),
    (F.mod _).op_block, Acts.act_one] at r
  refine ⟨_, rel_of_reduces (F.reduces (.block Q) (.block Q) (Entries.scalar int)) r (sc_sc F (h.adm W) a) v, fun big => ?_⟩
  have := sizeAt_infty (W := W) (c := c) a (big.mono fun i => small i le_rfl)
  rw [F.mod_eq_zero _ _ (posDiv_infty W p) (.scalar (this.mono (neg_smul c W.infty).le))]; rfl

abbrev integerIdealSheaf (d : τ → FldInt) : L.Sheaf Unit := zeros (sc F fun i => intEmb (d i))

namespace Moderate
variable (h : Moderate d)
include h

theorem bundle_graph_intScalar : Bdl (sc F fun i => intEmb (d i)).graph := F.bdl_hasMap_op _ _ (.scalar (h.adm W))

theorem coprime_infty (p : 0 < c) : integerIdealSheaf F d ⊔ ideal (c • W.infty) = ⊤ :=
  coprime_ideal (posDiv_infty W p) (h.bundle_graph_intScalar F) (top_le_iff.1 fun v _ => mem_map_snd.2 ((exists_inverse F h p v).imp fun _ => And.left))

theorem surjective : (sc F fun i => intEmb (d i)).graph.map .snd = ⊤ := by
  refine eq_of_le_of_rk_le le_top ?_
  have : ⊤ ≤ (red ((1 : ℝ) • W.infty) (sc F fun i => intEmb (d i)).graph).map .snd := fun v _ => mem_map_snd.2 ((exists_inverse F h one_pos v).imp fun _ => And.left)
  simpa using rk_mono (this.trans (Lax.map_le ..))

theorem scalar : Scalar (integerIdealSheaf F d) :=
  ⟨Class.map _ (lies_sheaf (by rw [sc, Acts.op_block]; exact F.on_scalar (h.adm W))), by simp [zeros, h.bundle_graph_intScalar F, h.surjective F]⟩

theorem le_height (l : ∀ᶠ i in τ.𝒰, ∀ v : InfinitePlace Fld, exp (c * τ.N i) ≤ v (d i)) : c ≤ height (integerIdealSheaf F d) := by
  obtain p | p := le_or_gt c 0; · exact p.trans (height_nonneg _)
  rw [height_zeros (h.bundle_graph_intScalar F) ((Lin.Map.injective_iff_surjective _ rfl).2 fun v => by simpa using mem_map_snd.1 ((h.surjective F).ge (mem_top (x := v))))]
  simpa using le_ht_of_pole (posDiv_infty W p) (h.bundle_graph_intScalar F) fun v => let ⟨u, r, e⟩ := exists_inverse F h p v; e l ▸ r

end Moderate

structure Modular (d : τ → FldInt) (φ : Spec L K) : Prop where
  moderate : Moderate d
  multiplies : Multiplies φ
  specialisationCondition : Shadow.IsLiouvilleReduction φ
  reduces {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {κ κ' : Type} [Finite κ] [Finite κ'] (A : Space Q ι κ) (B : Space Q ι' κ') {a} :
    Small a → ∃ g : K.Map κ κ', Reduces φ (F.op A B (cast a)) g
  zero : Reduces φ (sc F fun i => intEmb (d i)) fun _ => 0

theorem IsMod.modular (m : IsMod (integerIdealSheaf F d) φ) (h : Moderate d) (p : 0 < height (integerIdealSheaf F d)) : Modular F d φ := by
  have H {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {κ κ' : Type} [Finite κ] [Finite κ'] (A : Space Q ι κ) (B : Space Q ι' κ') {a} :
      Small a → ∃ g : K.Map κ κ', Reduces φ (F.op A B (cast a)) g := fun ⟨C, c, l⟩ =>
    m.reduces p (F.mor A B (size_cast W l)) (posDiv_infty W c).nonneg (sup_comm (integerIdealSheaf F d) _ ▸ h.coprime_infty F c)
  obtain ⟨g, r⟩ := H (.block Q) (.block Q) h.scalar_small
  rw [← sc_eq] at r
  exact ⟨h, m.multiplies, ⟨_, p, liouville_of_coprime (fun _ => h.scalar F) Subsingleton.pairwise _ (fun _ => m) fun _ _ => p⟩, H, funext (m.eq_zero p (h.bundle_graph_intScalar F) r) ▸ r⟩

variable {F} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {A : Space Q ι κ} {B : Space Q ι' κ'}

theorem reduces_smul {x u g} (h : Adm x) (s : Small a) (q : Reduces φ (sc F x) u) (r : Reduces φ (F.op A B (cast a)) g) :
    Reduces φ (F.op A B fun i => x i • cast a i) fun v k => u (fun _ => g v k) () := by
  have := Fintype.ofFinite κ'
  classical
  convert (Reduces.blocks (φ := φ) (u := fun k j : κ' => fun v => if j = k then sc F x (fun _ => v) () else 0)
    (u' := fun k j v => if j = k then u (fun _ => v) () else 0) fun k j => by split_ifs; exacts [q, .zero]).comp r using 2
  · ext k; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sc, Acts.op_block]; exact F.op_smul A B h (s.adm W) ..
  · simp

theorem Modular.congr (M : Modular F d φ) (s : Small a) (s' : Small a') (e : ∀ᶠ i in τ.𝒰, ∀ u v, d i ∣ a' i u v - a i u v) {g}
    (r : Reduces φ (F.op A B (cast a)) g) : Reduces φ (F.op A B (cast a')) g := by
  obtain ⟨b, e⟩ : ∃ b : ∀ i, Matrix (ι' i) (ι i) FldInt, ∀ᶠ i in τ.𝒰, a' i + -a i = d i • b i := by
    choose! b hb using fun i u v (h : d i ∣ a' i u v - a i u v) => h
    exact ⟨b, e.mono fun i e => Matrix.ext fun u v => (sub_eq_add_neg ..).symm.trans (hb i u v (e u v))⟩
  have t := M.moderate.small_div (s'.add (a' := -a) (by simpa [Small] using s)) e
  obtain ⟨f, q⟩ := M.reduces A B t
  have := r.add (reduces_smul (M.moderate.adm W) t M.zero q)
  simp only [Pi.zero_apply, ← Pi.zero_def, add_zero, ← Lin.Map.add_apply] at this
  rwa [← F.op_add A B (s.adm W) ((t.adm W).smul (M.moderate.adm W)), ← F.op_congr A B (s'.adm W)] at this
  exact e.mono fun i e => by ext; simp [add_neg_eq_iff_eq_add.1 e, add_comm]

theorem reduces_one : Reduces φ (F.op (.block Q) (.block Q) (cast fun _ => 1)) fun x => x := by rw [cast_one, Acts.op_block, Acts.act_one]; exact .id

variable (F)

theorem idl_sup_idl_eq_top_of_isCoprime (h : Moderate d) (h' : Moderate d') (c : ∀ i, IsCoprime (d' i) (d i)) : integerIdealSheaf F d' ⊔ integerIdealSheaf F d = ⊤ := by
  obtain ⟨K, _, φ, m⟩ := exists_mod (h.scalar F)
  refine m.coprime (h.scalar F).sat (h'.bundle_graph_intScalar F) fun p => top_le_iff.1 fun v _ => mem_map_snd.2 ?_
  have M := m.modular F h p
  choose x y e using c
  obtain ⟨a, s, q⟩ := h.exists_small fun i => x i • (1 : Matrix (Fin (Q i)) (Fin (Q i)) FldInt)
  obtain ⟨f, r⟩ := M.reduces (.block Q) (.block Q) s
  refine ⟨_, rel_of_reduces r (M.congr .one (h'.scalar_small.mul (Space.block Q).poly s) (.of_forall fun i u w => ?_) reduces_one) (fun v => ?_) v⟩
  · obtain ⟨z, q⟩ := q i u w
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at q ⊢
    exact ⟨-(d' i * z) - y i * (1 : Matrix _ _ FldInt) u w, by linear_combination (1 : Matrix _ _ FldInt) u w * e i - d' i * q⟩
  · rw [sc_eq, cast_mul, F.op_op _ _ _ (h'.scalar_small.adm W) (s.adm W)]

theorem exists_family {J : Type} (S : Finset J) {d : J → τ → FldInt} (h : ∀ j, Moderate (d j)) (c : Pairwise fun j k => ∀ i, IsCoprime (d j i) (d k i))
    {ℓ : J → τ → ℝ} (big : ∀ j i (v : InfinitePlace Fld), exp (ℓ j i) ≤ v (d j i)) (l : ∀ᶠ i in τ.𝒰, C * τ.N i ≤ ∑ j ∈ S, ℓ j i) :
    ∃ (Λ : J → Lin) (_ : ∀ j, Ranked (Λ j)) (φ : ∀ j, Spec L (Λ j)) (Δ : J → ℝ), ∃ T ⊆ S, Liouville T Δ φ ∧ C ≤ ∑ j ∈ T, Δ j ∧ ∀ j ∈ T, Modular F (d j) (φ j) := by
  choose Λ r φ m using fun j => exists_mod ((h j).scalar F)
  refine ⟨Λ, r, φ, _, {j ∈ S | 0 < height (integerIdealSheaf F (d j))}, Finset.filter_subset ..,
    liouville_of_coprime (fun j => (h j).scalar F) (fun j k n => idl_sup_idl_eq_top_of_isCoprime F (h k) (h j) (c n)) _ m (by simp), ?_,
    fun j n => (m j).modular F (h j) (Finset.mem_filter.1 n).2⟩
  rw [Finset.sum_filter_of_ne fun j _ => (height_nonneg _).lt_of_ne']
  have t : Tendsto (fun ε : ℝ => ∑ j ∈ S, (height (integerIdealSheaf F (d j)) + ε)) (𝓝[>] 0) (𝓝 (∑ j ∈ S, height (integerIdealSheaf F (d j)))) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  have (j : J) : ∀ᶠ i in τ.𝒰, ¬(height (integerIdealSheaf F (d j)) + ε) * τ.N i ≤ ℓ j i :=
    Ultrafilter.eventually_not.2 fun l => by linarith [(h j).le_height F (l.mono fun i l v => (exp_le_exp.2 l).trans (big j i v))]
  obtain ⟨i, l, u⟩ := (l.and (S.eventually_all.2 fun j _ => this j)).exists
  refine le_of_mul_le_mul_right (l.trans ?_) (Nat.cast_pos.2 (τ.N_pos i))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j n => le_of_not_ge (u j n)

end RankTwoForms.Planes.Bounded
