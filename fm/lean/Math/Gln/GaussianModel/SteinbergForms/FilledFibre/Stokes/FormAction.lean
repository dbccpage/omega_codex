import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.SectionBounds

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D E : Divisor (m + 1)} {Y Y' : Set (Pt (m + 1))}
  {ε δ s t θ B C : ℝ} {I : Type}
open Potential (Slow around close)

section
variable {Z Z' : Set G} {φ ψ : L.Fun} {c : Bop K} {r r' : ℝ≥0}

def Weak (Z : Set G) (Y : Set (Pt (m + 1))) (ε : ℝ) (r : ℝ≥0) (φ : L.Fun) : Prop := ∃ e, Nearly L.sites ε e ∧ (L.left e φ).IsBoundedByPow Z Y fun _ => r

namespace Weak

theorem of_le (h : φ.IsBoundedByPow Z Y fun _ => r) (p : 0 ≤ ε) : Weak Z Y ε r φ := ⟨1, ⟨by simp, .one, by simpa⟩, by simpa⟩

theorem mono (h : Weak Z Y ε r φ) (a : ε ≤ δ) (b : r ≤ r') : Weak Z Y δ r' φ := h.imp fun _ h => ⟨h.1.mono a, h.2.weaken fun _ _ => b⟩
theorem cast (h : Weak Z Y ε r φ) (e : φ = ψ) (a : ε ≤ δ := by simp) (b : r ≤ r' := by simp [← pw_add]) : Weak Z Y δ r' ψ := e ▸ h.mono a b
theorem onto (h : Weak Z Y ε r φ) (a : Z' ⊆ Z) (b : Y' ⊆ Y) : Weak Z' Y' ε r φ := h.imp fun _ h => ⟨h.1, h.2.onto b a⟩

theorem smul (h : Weak Z Y ε r φ) (d : Deep t c) : Weak Z Y ε (pw t * r) (op c • φ) :=
  h.imp fun _ h => ⟨h.1, by rw [map_smul]; exact (h.2.smul c).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 d]⟩

theorem left (h : Weak Z Y ε r φ) (o : c.On L.sitesᶜ) (d : Deep t c) : Weak Z Y ε (pw t * r) (L.left c φ) := by
  obtain ⟨e, a, h⟩ := h
  obtain ⟨f, x, y, z, w⟩ := Limit.exists_absorb L.countable o a.off
  refine ⟨f, ⟨x, y, z.trans a.rank⟩, ?_⟩
  rw [← Module.End.mul_apply, ← left_mul x o, ← w, left_mul (x.mul o) a.off]
  exact (h.left (x.mul o)).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (y.mul d (zero_add t).ge)]

protected theorem add (h : Weak Z Y ε r φ) (k : Weak Z Y δ r ψ) : Weak Z Y (ε + δ) r (φ + ψ) := by
  obtain ⟨e, a, k⟩ := k
  obtain ⟨f, b, h⟩ := h.left a.off a.deep
  exact ⟨_, b.mul a, by simpa [left_mul b.off a.off] using (h.weaken (by simp)).add ((Stable.le ..).left k b.off (deep_zero_iff.1 b.deep))⟩

theorem of_small (h : φ.IsBoundedByPow Z Y fun _ => r) (o : c.On L.sitesᶜ) (k : Small t ε c) : Weak Z Y ε (pw t * r) (L.left c φ) := by
  obtain ⟨e, x, y, z, w⟩ := k.exists_left_off L.countable o
  replace x : (1 - e).On L.sitesᶜ := .sub (by simp) x
  refine ⟨1 - e, ⟨x, y.compl.deep, by simpa⟩, ?_⟩
  rw [← Module.End.mul_apply, ← left_mul x o]; exact (h.left (x.mul o)).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 w]

end Weak
end

@[simps] def Request.half (q : Request A W) : Request A W := { q with err := q.err / 2, pos := half_pos q.pos }

structure View (Z : AnnulusStageData L A) (l : Filter I) where
  U : I → Set G
  r : I → ℝ
  mem (i) : U i ∈ 𝓝 1
  pos (i) : 0 < r i
  tendsto : Tendsto r l (𝓝 0)

variable {Z : AnnulusStageData L A} {l : Filter I} {x y : I → Bop K} {S T S' T' : I → L.Fun} {a b : I → G × Pt (m + 1) → Bop K} {φ ψ : Pt (m + 1) → ℝ}

def Thin (l : Filter I) (x : I → Bop K) : Prop := ∀ ε > 0, ∀ᶠ i in l, Shrinks (x i) ε

theorem Thin.one : Thin l (1 : I → Bop K) := fun _ p => .of_forall fun _ => Shrinks.one.mono p.le
theorem Thin.deep (h : Thin l x) : ∀ᶠ i in l, Deep 0 (x i) := (h 1 one_pos).mono fun _ h => deep_zero_iff.2 h.norm_le

theorem Thin.mul (h : Thin l x) (k : Thin l y) : Thin l (x * y) := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with _ h k using add_halves ε ▸ h.mul k

def times (S : I → L.Fun) (x : I → Bop K) (i : I) : L.Fun := op (x i) • S i

@[simp] theorem times_one : times S 1 = S := by ext1; simp [times]
theorem times_mul : times S (x * y) = times (times S x) y := by ext1; simp [times, mul_smul]

variable (A W) in
def Sec (l : Filter I) (S : I → L.Fun) : Prop := ∃ D ∈ poles W, 0 ≤ D ∧ ∃ B, ∀ q : Request A W, ∀ᶠ i in l, Good q D B (S i)

variable (A W) in
def Obeys (l : Filter I) (S : I → L.Fun) (φ : Pt (m + 1) → ℝ) : Prop := ∀ Y, Interior A W Y → ∀ᶠ i in l, (S i).IsBoundedByPow univ Y (pw <| φ ·)

theorem Obeys.times (h : Obeys A W l S φ) (d : ∀ᶠ i in l, Deep 0 (x i)) : Obeys A W l (times S x) φ := fun Y y => by
  filter_upwards [h Y y, d] with _ h d using (Stable.le ..).smul h (deep_zero_iff.1 d)

theorem Sec.times (h : Sec A W l S) (d : ∀ᶠ i in l, Deep t (x i)) : Sec A W l (times S x) :=
  let ⟨D, p, n, B, h⟩ := h; ⟨D, p, n, B - t, fun _ => d.mp ((h _).mono fun _ => Good.scale)⟩

theorem Sec.add [Fence W] : Sec A W l S → Sec A W l T → Sec A W l (S + T)
  | ⟨_, d, p, B, h⟩, ⟨_, e, n, C, k⟩ => ⟨_, add_mem d e, add_nonneg p n, max B C, fun q => by
    filter_upwards [h q, k q] with _ h k using Good.stable.add (h.widen d (add_mem d e) (by simpa) le_sup_left) (k.widen e (add_mem d e) (by simpa) le_sup_right)⟩

theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ D.deg := Finset.sum_nonneg fun l _ => smul_nonneg (h l) (by simp)

structure AnnulusStageData.Tame (Z : AnnulusStageData L A) (l : Filter I) (a : I → G × Pt (m + 1) → Bop K) : Prop where
  off (i x) : (a i x).On L.sitesᶜ
  deep {Y : Set _} : Interior A (coords m) Y → ∃ t, ∀ᶠ i in l, ∀ x ∈ Z.O ×ˢ Y, Deep t (a i x)

def AnnulusStageData.ValuationGe₂ (Z : AnnulusStageData L A) (W : Walls m) (l : Filter I) (a : I → G × Pt (m + 1) → Bop K) (φ : G × Pt (m + 1) → ℝ) : Prop :=
  ∀ q : Request A W, ∀ᶠ i in l, ∀ x ∈ Z.O ×ˢ q.set, Small (min q.depth (φ x - q.err)) q.err (a i x)

namespace View
variable (V : View Z l) (W)

def Null (f : I → G × Pt (m + 1) → L.Fun) : Prop :=
  ∀ q : Request A W, ∀ᶠ i in l, ∀ x ∈ Z.O ×ˢ q.set, Weak (x.1 • V.U i) (blob x.2 (V.r i)) q.err (pw q.depth) (f i x)

def Carries (a : I → G × Pt (m + 1) → Bop K) (S T : I → L.Fun) : Prop := V.Null W fun i x => L.left (a i x) (S i) - T i

structure Acts (a : I → G × Pt (m + 1) → Bop K) : Prop extends Z.Tame l a where
  out {S : I → L.Fun} : Sec A W l S → ∃ x T, Thin l x ∧ Sec A W l T ∧ V.Carries W a (times S x) T

variable {V W} {f g : I → G × Pt (m + 1) → L.Fun}

theorem Null.add (h : V.Null W f) (k : V.Null W g) : V.Null W (f + g) := fun q => by
  filter_upwards [h q.half, k q.half] with _ h k x i; simpa using (h x i).add (k x i)

theorem Carries.times (h : V.Carries W a S T) (d : ∀ᶠ i in l, Deep t (x i)) : V.Carries W a (times S x) (times T x) := fun q => by
  filter_upwards [h (q.add (-t)), d] with _ h d x i; simpa [Stokes.times, smul_sub, ← pw_add] using (h x i).smul d

theorem Carries.add (h : V.Carries W a S T) (k : V.Carries W a S' T') : V.Carries W a (S + S') (T + T') := by
  unfold Carries; convert Null.add h k; simp; abel

theorem carries_const (c : I → Bop K) (S) : V.Carries W (fun i _ => c i) S fun i => L.left (c i) (S i) :=
  fun q => .of_forall fun _ _ _ => .of_le (by simpa using .zero) q.pos.le

variable [F : Fence W]

theorem Carries.mul (h : V.Carries W a T T') (k : V.Carries W b S T) (u : Z.Tame l a) (v : Z.Tame l b) : V.Carries W (a * b) S T' := fun q => by
  obtain ⟨t, d⟩ := u.deep (q.interior.mono F.subset)
  filter_upwards [h q.half, k (q.half.add (-t)), d] with j h k d x i
  simpa [← pw_add, left_mul (u.off ..) (v.off ..)] using (((k x i).left (u.off j x) (d x i)).mono le_rfl (by simp [← pw_add])).add (h x i)

namespace Acts

omit F in
theorem const {c : I → Bop K} (o : ∀ i, (c i).On L.sitesᶜ) (d : ∀ᶠ i in l, Deep t (c i)) : V.Acts W fun i _ => c i :=
  ⟨⟨fun i _ => o i, fun _ => ⟨t, d.mono fun _ d _ _ => d⟩⟩, fun {S} ⟨D, p, n, B, h⟩ => ⟨1, fun i => L.left (c i) (S i), .one, ⟨D, p, n, B - t, fun q => by
    filter_upwards [h (q.add (-t)), d] with i h d
    exact ⟨h.1.left (o i) (by simpa using deep_iff_nnnorm_le_power.1 d), (h.2.left (o i)).weaken fun _ _ => by
      grw [deep_iff_nnnorm_le_power.1 d]; simp [denominatorBound, sub_eq_add_neg, pw_add, mul_assoc]⟩⟩, by simpa using carries_const c S⟩⟩

protected theorem mul (h : V.Acts W a) (k : V.Acts W b) : V.Acts W (a * b) := by
  refine ⟨⟨fun _ _ => (h.off ..).mul (k.off ..), fun y => ⟨_, ((h.deep y).choose_spec.and (k.deep y).choose_spec).mono fun _ d x i =>
    (d.1 x i).mul (d.2 x i) le_rfl⟩⟩, fun s => ?_⟩
  obtain ⟨x, T, u, t, c⟩ := k.out s
  obtain ⟨y, T', v, t, d⟩ := h.out t
  exact ⟨_, _, u.mul v, t, times_mul (L := L) ▸ d.mul (c.times v.deep) h.1 k.1⟩

protected theorem pow (h : V.Acts W a) (k : ℕ) : V.Acts W (a ^ k) := by
  induction k with | zero => exact const (c := 1) (by simp) (.of_forall fun _ => .one) | succ k u => exact u.mul h

protected theorem add (h : V.Acts W a) (k : V.Acts W b) : V.Acts W (a + b) := by
  refine ⟨⟨fun _ _ => (h.off ..).add (k.off ..), fun y => ⟨_, ((h.deep y).choose_spec.and (k.deep y).choose_spec).mono fun _ d x i =>
    ((d.1 x i).mono inf_le_left).add ((d.2 x i).mono inf_le_right)⟩⟩, fun s => ?_⟩
  obtain ⟨x, T, u, t, c⟩ := k.out s
  obtain ⟨y, T', v, t', d⟩ := h.out (s.times u.deep)
  refine ⟨_, _, u.mul v, t'.add (t.times v.deep), ?_⟩
  unfold Carries; convert Null.add d (c.times v.deep); simp [times_mul, left_add (h.off ..) (k.off ..)]; abel

variable [m.AtLeastTwo] [Grows l]

omit F [m.AtLeastTwo] [Grows l] in
theorem tame_frac {k : I → ℕ} (t : Tendsto k l atTop) (h : ∀ᶠ i in l, a i ∈ Z.Frac B (k i)) (o : ∀ i x, (a i x).On L.sitesᶜ) : Z.Tame l a :=
  ⟨o, fun y => (Z.bounded B (y.ask 0)).imp fun _ b => by filter_upwards [t.eventually b, h] with _ b h using b _ h⟩

theorem frac {k : I → ℕ} (t : Tendsto k l atTop) (h : ∀ᶠ i in l, a i ∈ Z.Frac B (k i) ∧ (V.U i, V.r i) ≤ Z.modulus (a i) B (k i))
    (o : ∀ i x, (a i x).On L.sitesᶜ) : V.Acts W a := by
  have tame := tame_frac t (h.mono fun _ => And.left) o
  refine ⟨tame, fun {S} ⟨D, d, n, C, g⟩ => ?_⟩
  have d' := widen_mem d 1
  obtain ⟨D', E, pole, pos, acts⟩ := Z.acts B F.subset F.norm_eq (hasPoles d') fun k => by have : 0 ≤ D.deg k := deg_nonneg n k; simp; positivity
  obtain ⟨y, H⟩ := Request.diag (l := l) (P := fun (q : Request A W) i (y : Bop K × L.Fun) => Shrinks y.1 q.err ∧
      Good q D' (E - -C) y.2 ∧
      ∀ x ∈ Z.O ×ˢ q.set, Weak (x.1 • V.U i) (blob x.2 (V.r i)) q.err (pw q.depth) (L.left (a i x) (op y.1 • S i) - y.2)) fun q => by
    obtain ⟨μ, p, acts⟩ := acts (q.half.add (- -C))
    obtain ⟨s, deep⟩ := tame.deep (q.interior.mono F.subset)
    obtain ⟨Y, near, y⟩ := q.interior.around
    obtain ⟨r, ext⟩ := extend L d (deg_nonneg n) C (y.ask (q.depth - s) _ q.half.pos) p one_pos
    filter_upwards [t.eventually acts, h, g r, deep, V.tendsto.eventually (eventually_blob near)] with i acts h g deep near
    obtain ⟨Y', θ, y', acts⟩ := acts _ h.1
    obtain ⟨x, T, sx, g, le⟩ := ext _ g (.add ⟨Y', ⟨μ, p, y'⟩, θ, 1, one_pos⟩ (-C)) y'
    replace g := sub_self C ▸ g.scale (.power C)
    obtain ⟨x', T', sx', u, v, w⟩ := acts _ g.1 g.2
    refine ⟨(x * x', _), by simpa using sx.mul sx', Good.scale ⟨u, v⟩ (.power_inv C), fun z j => ?_⟩
    have one := (((Weak.of_le (Z := z.1 • V.U i) (le.onto (near _ j.2)) le_rfl).left (o i z) (deep z j)).smul (deep_zero_iff.2 sx'.norm_le).neg).mono
      q.half.pos.le (r' := pw q.depth) (by simp [← pw_add])
    convert one.add (((Weak.onto (w z j) (smul_set_mono h.2.1) fun _ k => k.trans h.2.2).smul (.power_inv C)).mono le_rfl (by simp [← pw_add])) using 1
    · simp
    · simp [smul_sub, smul_smul, ← op_mul, (commute_power C x').eq]; abel
  refine ⟨(y · |>.1), (y · |>.2), fun ε p => (H ((interior_region 0).ask 0 ε)).mono fun _ ⟨_, l, h⟩ => h.1.mono l.2.2,
    ⟨_, pole.mem, pos, _, fun q => (H q).mono fun _ ⟨_, l, h⟩ => h.2.1.mono l⟩,
    fun q => (H q).mono fun _ ⟨_, l, h⟩ x i => (h.2.2 x ⟨i.1, l.1 i.2⟩).mono l.2.2 (negPower_anti l.2.1)⟩

theorem obeys (h : V.Acts W a) (g : Z.ValuationGe₂ W l a (φ ·.2)) (s : Sec A W l S) (o : Obeys A W l S ψ) (u : Mild A W φ) (v : Mild A W ψ) :
    ∃ x T, Thin l x ∧ Sec A W l T ∧ Obeys A W l T (φ + ψ) ∧ V.Carries W a (times S x) T := by
  obtain ⟨x, T, tx, t, c⟩ := h.out s
  have ⟨D, d, n, B, good⟩ := t
  obtain ⟨y, H⟩ := Request.diag (l := l) (P := fun (q : Request A W) i (y : Bop K) => Shrinks y q.err ∧ (op y • T i).IsBoundedByPow univ q.set (pw <| (φ + ψ) ·)) fun q => by
    have := q.pos
    obtain ⟨r, b⟩ := exists_bound L Z.isOpen Z.nonempty Z.subset d (deg_nonneg n) B (φ := fun z => φ z + ψ z - q.err / 2)
      ⟨fun y => (u.slow y).map₂ (v.slow y) (continuous_add.sub continuous_const), fun γ _ o => by rw [u.inv γ o, v.inv γ o]⟩ q.half
    obtain ⟨θ, top⟩ := exists_abs_le r.interior.bounded (u.slow r.interior)
    obtain ⟨Y, near, y⟩ := r.interior.around
    have flat : Tendsto (fun p => ψ p.1 - ψ p.2) (close r.set) (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun 𝒲 l =>
      let ⟨_, a, b⟩ := v.slow r.interior 𝒲 l; by simpa using a.sub b
    have := r.pos
    filter_upwards [good r, c r.half, g (r.interior.ask θ (min (r.err / 2) (q.err / 4))), o.times tx.deep Y y, V.tendsto.eventually (eventually_blob near),
      V.tendsto.eventually (eventually_blob (flat.eventually_le_const (u := q.err / 4) (by positivity)))] with i good c g o near flat
    obtain ⟨y, sy, le⟩ := b _ good (V.U i, V.r i) (V.mem i) (V.pos i) fun z j => by
      change Weak _ _ _ _ _
      have := ((Weak.of_small (r := pw (ψ z.2 - q.err / 4)) (Z := z.1 • V.U i) ((o.onto (near _ j.2)).weaken fun y k => negPower_anti (sub_le_comm.1 (flat _ j.2 y k)))
        (h.off i z) (g z j)).mono inf_le_left (r' := max (pw r.depth) (pw (φ z.2 + ψ z.2 - q.err / 2))) (le_sup_of_le_right (by
          have := (abs_le.1 (top _ j.2)).2
          simp only [← pw_add, negPower_le_negPower, Interior.ask_depth, Interior.ask_err]; grind))).add (((c z j).smul Deep.one.neg).mono le_rfl (by simp))
      simpa using this
    refine ⟨_, by simpa using sy.mul (.power q.half.pos.le), ?_⟩
    rw [op_mul, mul_smul]; exact (le.smul _).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (.power _)]; simp [← pw_add]
  have ty : Thin l y := fun ε p => (H ((interior_region 0).ask 0 ε)).mono fun _ ⟨_, l, h⟩ => h.1.mono l.2.2
  exact ⟨_, _, tx.mul ty, t.times ty.deep, fun _ y => (H (y.ask 0)).mono fun _ ⟨_, l, h⟩ => h.2.onto l.1, times_mul (L := L) ▸ c.times ty.deep⟩

end Acts
end View
end SteinbergForms.Filling.Stokes
