import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FormAction

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {I : Type}
  {Z : AnnulusStageData L A} {l : Filter I} {S T : I → L.Fun} {a b : I → G × Pt (m + 1) → Bop K} {x : I → Bop K} {φ ψ : G × Pt (m + 1) → ℝ} {s t ε δ : ℝ}

theorem small_mul {a b : Bop K} : Small s ε a → Small t δ b → Small (s + t) (ε + δ) (a * b)
  | ⟨c, d, r⟩, k => ((Bop.small_of_rank ((Bop.rank_mul_le_left c b).trans r)).add (k.mul_left d le_rfl)).of_eq (by noncomm_ring)

theorem small_max {a : Bop K} (d : Deep s a) (h : Small t ε a) : Small (max s t) ε a := max_rec' (Small · ε a) (d.small h.nonneg) h

theorem Weak.small {U Y r} {S : L.Fun} {c : Bop K} (h : Weak U Y δ r S) (o : c.On L.sitesᶜ) (k : Small t ε c) (p : 0 < r) :
    Weak U Y (ε + δ) (pw t * r) (L.left c S) := by
  obtain ⟨b, u, d, rk⟩ := k.exists_off L.countable o
  obtain ⟨M, le⟩ := S.exists_le
  obtain ⟨s, l⟩ := exists_nat_negPower_le (c := pw t * r / (M + 1)) (by have := negPower_pos t; positivity)
  exact (((Weak.of_small (le.onto (subset_univ Y) (subset_univ U)) u (Bop.small_of_rank (θ := s) rk)).mono le_rfl (r' := pw t * r)
    (by grw [← (le_div_iff₀ (by positivity)).1 l, ← le_self_add])).add (h.left (o.sub u) d)).cast (by simp [left_sub o u])

namespace AnnulusStageData

theorem Tame.mul (h : Z.Tame l a) (k : Z.Tame l b) : Z.Tame l (a * b) :=
  ⟨fun _ _ => (h.off ..).mul (k.off ..), fun y => ⟨_, ((h.deep y).choose_spec.and (k.deep y).choose_spec).mono fun _ d x i => (d.1 x i).mul (d.2 x i) le_rfl⟩⟩

theorem Tame.one : Z.Tame l 1 := ⟨by simp, fun _ => ⟨0, .of_forall fun _ _ _ => .one⟩⟩
theorem Tame.pow (h : Z.Tame l a) (k : ℕ) : Z.Tame l (a ^ k) := by induction k with | zero => exact .one | succ k u => exact u.mul h

namespace ValuationGe₂

theorem mono_on (h : Z.ValuationGe₂ W l a φ) (k : ∀ Y, Interior A W Y → ∀ x ∈ Z.O ×ˢ Y, ψ x ≤ φ x) : Z.ValuationGe₂ W l a ψ :=
  fun q => (h q).mono fun _ h x i => (h x i).mono (by grw [k _ q.interior x i]) le_rfl

theorem mono (h : Z.ValuationGe₂ W l a φ) (k : ψ ≤ φ) : Z.ValuationGe₂ W l a ψ := h.mono_on fun _ _ x _ => k x
theorem walls {W'} (h : Z.ValuationGe₂ W l a φ) (k : W ⊆ W') : Z.ValuationGe₂ W' l a φ := fun q => h ((q.interior.mono k).ask q.depth _ q.pos)
theorem comp {J : Type} {f : J → I} {k} (h : Z.ValuationGe₂ W l a φ) (t : Tendsto f k l) : Z.ValuationGe₂ W k (a ∘ f) φ := fun q => t.eventually (h q)

theorem const {c : I → Bop K} (h : ∀ᶠ i in l, Deep t (c i)) : Z.ValuationGe₂ W l (fun i _ => c i) fun _ => t :=
  fun q => h.mono fun _ d _ _ => (d.mono (inf_le_right.trans (sub_le_self _ q.pos.le))).small q.pos.le

protected theorem one : Z.ValuationGe₂ W l 1 0 := const (c := 1) (.of_forall fun _ => .one)
protected theorem zero : Z.ValuationGe₂ W l 0 φ := fun q => .of_forall fun _ _ _ => Deep.zero.small q.pos.le
protected theorem neg (h : Z.ValuationGe₂ W l a φ) : Z.ValuationGe₂ W l (-a) φ := fun q => (h q).mono fun _ h x i => (h x i).neg
protected theorem perm (h : Z.ValuationGe₂ W l a φ) (g : Equiv.Perm Site) : Z.ValuationGe₂ W l (g • a) φ := fun q => (h q).mono fun _ h x i => (h x i).perm g

protected theorem add (h : Z.ValuationGe₂ W l a φ) (k : Z.ValuationGe₂ W l b φ) : Z.ValuationGe₂ W l (a + b) φ := fun q => by
  filter_upwards [h q.half, k q.half] with _ h k x i using ((h x i).add (k x i)).mono (by simp [q.pos.le]; grind [q.pos]) (by simp)

protected theorem mul [f : Fence W] (h : Z.ValuationGe₂ W l a φ) (k : Z.ValuationGe₂ W l b ψ) (u : Z.Tame l a) (v : Z.Tame l b) : Z.ValuationGe₂ W l (a * b) (φ + ψ) := fun q => by
  obtain ⟨s, u⟩ := u.deep (q.interior.mono f.subset)
  obtain ⟨t, v⟩ := v.deep (q.interior.mono f.subset)
  filter_upwards [h (q.half.add (-t)), k (q.half.add (-s)), u, v] with _ h k u v x i
  exact (small_mul (small_max (u x i) (h x i)) (small_max (v x i) (k x i))).mono (by dsimp [Request.add, Request.half]; grind) (by simp)

end ValuationGe₂

variable (Z) in
def Zero (l : Filter I) (a : I → G × Pt (m + 1) → Bop K) : Prop := ∀ φ, Z.ValuationGe₂ (coords m) l a φ

theorem zero_iff : Z.Zero l a ↔ ∀ q : Request A (coords m), ∀ᶠ i in l, ∀ x ∈ Z.O ×ˢ q.set, Small q.depth q.err (a i x) :=
  ⟨fun h q => by simpa using h (fun _ => q.depth + q.err) q, fun h _ q => (h q).mono fun _ h x i => (h x i).mono inf_le_left le_rfl⟩

theorem Zero.mul_right (h : Z.Zero l a) (k : Z.Tame l b) : Z.Zero l (a * b) := zero_iff.2 fun q => by
  obtain ⟨t, d⟩ := k.deep q.interior
  filter_upwards [zero_iff.1 h (q.add (-t)), d] with _ h d x i using (h x i).mul_right (d x i) (by simp)

end AnnulusStageData

namespace View
variable (V : View Z l)

def Low (S : I → L.Fun) (φ : G × Pt (m + 1) → ℝ) : Prop := ∀ q : Request A (coords m), ∀ᶠ i in l, ∀ x ∈ Z.O ×ˢ q.set,
  Weak (x.1 • V.U i) (blob x.2 (V.r i)) q.err (pw (min q.depth (φ x - q.err))) (S i)

theorem eventually_flat {Y} {φ : Pt (m + 1) → ℝ} (h : Potential.Slow Y φ) (p : 0 < ε) : ∀ᶠ i in l, ∀ z ∈ Y, ∀ y ∈ blob z (V.r i), φ z - ε ≤ φ y := by
  have : Tendsto (fun p => φ p.1 - φ p.2) (Potential.close Y) (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun 𝒲 l => let ⟨_, a, b⟩ := h 𝒲 l; by simpa using a.sub b
  exact V.tendsto.eventually (eventually_blob ((this.eventually_le_const p).mono fun _ => sub_le_comm.1))

variable {V}

theorem low_of_obeys {φ} (h : Obeys A (coords m) l S φ) (k : Mild A (coords m) φ) : V.Low S (φ ·.2) := fun q => by
  obtain ⟨Y, near, y⟩ := q.interior.around
  filter_upwards [h Y y, V.tendsto.eventually (eventually_blob near), V.eventually_flat (k.slow q.interior) q.pos] with _ h near flat x i
  exact .of_le ((h.onto (near _ i.2)).weaken fun y j => negPower_anti (inf_le_right.trans (flat _ i.2 y j))) q.pos.le

theorem Low.zero : V.Low 0 φ := fun q => .of_forall fun _ _ _ => .of_le .zero q.pos.le

theorem Low.times (h : V.Low S φ) (d : ∀ᶠ i in l, Deep 0 (x i)) : V.Low (times S x) φ := fun q => by
  filter_upwards [h q, d] with _ h d x i using ((h x i).smul d).cast rfl

theorem Low.add (h : V.Low S φ) (k : V.Low T φ) : V.Low (S + T) φ := fun q => by
  filter_upwards [h q.half, k q.half] with _ h k x i using ((h x i).add (k x i)).mono (by simp) (negPower_anti (by dsimp [Request.half]; grind [q.pos]))

theorem Carries.low (c : V.Carries (coords m) a S T) (u : Z.Tame l a) (h : Z.ValuationGe₂ (coords m) l a φ) (k : V.Low S ψ) : Sec A (coords m) l S → V.Low T (φ + ψ)
  | ⟨D, d, _, B, g⟩, q => by
    obtain ⟨s, deep⟩ := u.deep q.interior
    obtain ⟨Y, near, y⟩ := q.interior.around
    obtain ⟨C, big⟩ := exists_abs_le y.bounded (y.slow_low d)
    filter_upwards [c q.half, h (q.half.half.add (C + B)), k (q.half.half.add (-s)), deep, g (y.ask 0), V.tendsto.eventually (eventually_blob near)]
      with j c h k deep g near x i
    have := min_rec' (Weak (x.1 • V.U j) (blob x.2 (V.r j)) (q.err / 2 / 2) · (S j)) (.of_le (r := pw (-C - B))
      ((g.2.weaken fun z i => (y.divisorWeight_eq_powNeg_of_interior d i B).trans_le (by simpa using (abs_le.1 (big _ i)).1)).onto (near _ i.2)) q.half.half.pos.le) (k x i)
    exact (((this.small (u.off j x) (small_max (deep x i) (h x i)) (by simp)).mono le_rfl (r' := pw (min q.depth (φ x + ψ x - q.err))) (by
      rw [← pw_strictAnti.antitone.map_max, ← pw_add, negPower_le_negPower]; dsimp [Request.add, Request.half]; grind [q.pos])).add
        (((c x i).smul Deep.one.neg).mono le_rfl (by simp))).cast (by simp)

end View
end SteinbergForms.Filling.Stokes
